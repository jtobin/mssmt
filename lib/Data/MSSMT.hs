{-# OPTIONS_HADDOCK prune #-}
{-# LANGUAGE BangPatterns #-}

-- |
-- Module: Data.MSSMT
-- Copyright: (c) 2026 Jared Tobin
-- License: MIT
-- Maintainer: Jared Tobin <jared@jtobin.io>
--
-- A merkle-sum sparse merkle tree (MS-SMT), after the construction
-- used by Taproot Assets.
--
-- The tree has 2^256 leaves, addressed by 256-bit keys. Each leaf
-- holds a value and a sum; each branch commits to its children's
-- hashes and to the sum of their sums. Subtrees holding no leaves are
-- empty, and have fixed hashes at each depth.

module Data.MSSMT (
  -- * Keys and commitments
    Key
  , key
  , Pair(..)

  -- * Tree
  , Tree
  , empty
  , insert
  , delete
  , lookup
  , root

  -- * Proofs
  , Proof(..)
  , prove
  , verify
  ) where

import Control.Monad (foldM)
import qualified Crypto.Hash.SHA256 as SHA256
import Data.Bits (testBit)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Builder as BSB
import qualified Data.ByteString.Unsafe as BU
import qualified Data.Primitive.Array as PA
import Data.Word (Word64)
import Prelude hiding (lookup)

-- | A 256-bit key.
newtype Key = Key BS.ByteString
  deriving (Eq, Ord, Show)

-- | Parse a 32-byte key.
key :: BS.ByteString -> Maybe Key
key bs
  | BS.length bs == 32 = Just (Key bs)
  | otherwise = Nothing

-- | A node's commitment: its 32-byte hash, and its sum.
data Pair = Pair !BS.ByteString {-# UNPACK #-} !Word64
  deriving (Eq, Show)

-- | A merkle-sum sparse merkle tree.
--
--   Leaves sit at depth 256, and empty subtrees are collapsed to
--   'Empty', so a tree holding n leaves has at most 256 * n branches.
data Tree =
    Empty
  | Leaf !Pair !BS.ByteString
  | Node !Tree !Pair !Tree
  deriving (Eq, Show)

-- hashing --------------------------------------------------------------------

-- sha256(value || sum)
hash_leaf :: BS.ByteString -> Word64 -> BS.ByteString
hash_leaf v s = SHA256.hash_lazy . BSB.toLazyByteString $
  BSB.byteString v <> BSB.word64BE s

-- sha256(left || right || sum)
hash_node :: BS.ByteString -> BS.ByteString -> Word64 -> BS.ByteString
hash_node l r s = SHA256.hash_lazy . BSB.toLazyByteString $
  BSB.byteString l <> BSB.byteString r <> BSB.word64BE s

-- structure ------------------------------------------------------------------

-- leaf depth
height :: Int
height = 256

-- commitments of empty subtrees, indexed by depth
empties :: PA.Array Pair
empties = PA.arrayFromListN (height + 1) . reverse . take (height + 1) $
    iterate up (Pair (hash_leaf mempty 0) 0)
  where
    up (Pair h _) = Pair (hash_node h h 0) 0

-- commitment of a subtree at the given depth
commit :: Int -> Tree -> Pair
commit d Empty = PA.indexArray empties d
commit _ (Leaf p _) = p
commit _ (Node _ p _) = p

-- path bit at the given depth; LSB-first within each byte
bit :: Key -> Int -> Bool
bit (Key k) d = testBit (BU.unsafeIndex k (d `quot` 8)) (d `rem` 8)

-- an empty value with zero sum is the empty leaf
leaf :: BS.ByteString -> Word64 -> Tree
leaf v s
  | BS.null v && s == 0 = Empty
  | otherwise = Leaf (Pair (hash_leaf v s) s) v

-- branch at the given depth; callers rule out sum overflow
node :: Int -> Tree -> Tree -> Tree
node _ Empty Empty = Empty
node d l r =
  let !(Pair hl sl) = commit (d + 1) l
      !(Pair hr sr) = commit (d + 1) r
      !s = sl + sr
  in  Node l (Pair (hash_node hl hr s) s) r

-- children of a subtree above leaf depth
children :: Tree -> (Tree, Tree)
children (Node l _ r) = (l, r)
children Empty = (Empty, Empty)
children (Leaf _ _) = (Empty, Empty) -- unreachable above leaf depth

-- replace the subtree at the given key's leaf
update :: Key -> Tree -> Tree -> Tree
update k new = go 0 where
  go !d t
    | d == height = new
    | otherwise =
        let (l, r) = children t
        in  if   bit k d
            then node d l (go (d + 1) r)
            else node d (go (d + 1) l) r

-- tree -----------------------------------------------------------------------

-- | The empty tree.
empty :: Tree
empty = Empty

-- | Insert a value and sum at a key, replacing any existing leaf.
--
--   Returns 'Nothing' if the tree's sum would overflow.
insert :: Key -> BS.ByteString -> Word64 -> Tree -> Maybe Tree
insert k v s t
    | s > maxBound - rest = Nothing
    | otherwise = Just (update k (leaf v s) t)
  where
    Pair _ total = root t
    rest = total - maybe 0 snd (lookup k t)

-- | Delete the leaf at a key.
delete :: Key -> Tree -> Tree
delete k = update k Empty

-- | Look up the value and sum at a key.
lookup :: Key -> Tree -> Maybe (BS.ByteString, Word64)
lookup k = go 0 where
  go !d t = case t of
    Empty -> Nothing
    Leaf (Pair _ s) v -> Just (v, s)
    Node l _ r -> go (d + 1) (if bit k d then r else l)

-- | The tree's root commitment.
root :: Tree -> Pair
root = commit 0

-- proofs ---------------------------------------------------------------------

-- | A merkle proof: the commitments of a leaf's 256 siblings, ordered
--   from the leaf up to the root.
newtype Proof = Proof [Pair]
  deriving (Eq, Show)

-- | Produce a proof for the leaf at a key.
--
--   If no leaf exists at the key, this proves its exclusion.
prove :: Key -> Tree -> Proof
prove k = Proof . go 0 [] where
  go !d acc t
    | d == height = acc
    | otherwise =
        let (l, r) = children t
            (next, sib) = if bit k d then (r, l) else (l, r)
        in  go (d + 1) (commit (d + 1) sib : acc) next

-- | Verify that a value and sum sit at a key, under a root.
--
--   An empty value with zero sum verifies the key's exclusion. Proofs
--   whose branch sums overflow are rejected.
verify :: Key -> BS.ByteString -> Word64 -> Proof -> Pair -> Bool
verify k v s (Proof sibs) r
    | length sibs /= height = False
    | otherwise = foldM step (Pair (hash_leaf v s) s) levels == Just r
  where
    levels = zip [height - 1, height - 2 .. 0] sibs

    step (Pair h hs) (d, Pair g gs)
      | bit k d   = parent g gs h hs
      | otherwise = parent h hs g gs

    parent hl sl hr sr
      | sr > maxBound - sl = Nothing
      | otherwise = let !t = sl + sr in Just (Pair (hash_node hl hr t) t)
