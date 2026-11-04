{-# OPTIONS_HADDOCK hide #-}
{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

-- |
-- Module: Data.MSSMT.Internal
-- Copyright: (c) 2026 Jared Tobin
-- License: MIT
-- Maintainer: Jared Tobin <jared@jtobin.io>
--
-- MS-SMT internals.

module Data.MSSMT.Internal (
  -- * Keys, hashes, and commitments
    Key(..)
  , key
  , Hash(..)
  , parse_hash
  , serialize_hash
  , Commitment(..)

  -- * Hashing
  , native
  , hash_leaf
  , hash_node_split
  , hash_node_split_native
  , hash_node_split_pure
  , hash_node_aggregate
  , hash_node_aggregate_native
  , hash_node_aggregate_pure

  -- * Schemes
  , Scheme(..)

  -- * Tree
  , Tree(..)
  , empty
  , insert
  , insert_with
  , delete
  , delete_with
  , lookup
  , root
  , root_with

  -- * Proofs
  , Proof(..)
  , prove
  , prove_with
  , verify
  , verify_with
  ) where

import Data.Bits (testBit)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Unsafe as BU
import Data.MSSMT.Hash
import qualified Data.Primitive.PrimArray as PA
import Data.Word (Word64)
import qualified GHC.Exts as Exts
import GHC.Exts (State#)
import Prelude hiding (lookup)

-- | A 256-bit key.
newtype Key = Key BS.ByteString
  deriving (Eq, Ord, Show)

-- | Parse a 32-byte key.
key :: BS.ByteString -> Maybe Key
key bs
  | BS.length bs == 32 = Just (Key bs)
  | otherwise = Nothing

-- | A node's commitment: its hash, and its sum.
data Commitment = Commitment {-# UNPACK #-} !Hash {-# UNPACK #-} !Word64
  deriving (Eq, Show)

-- | A merkle-sum sparse merkle tree.
--
--   Leaves sit at depth 256, and empty subtrees are collapsed to
--   'Empty', so a tree holding n leaves has at most 256 * n branches.
data Tree =
    Empty
  | Leaf {-# UNPACK #-} !Commitment !BS.ByteString
  | Node !Tree {-# UNPACK #-} !Commitment !Tree
  deriving (Eq, Show)

-- structure ------------------------------------------------------------------

-- leaf depth
_HEIGHT :: Int
_HEIGHT = 256

-- hashes of empty subtrees under a scheme, four words per depth; an
-- empty subtree is the full subtree of empty leaves, hashed as any
-- other subtree
empties_with :: Scheme -> PA.PrimArray Word64
empties_with sc = PA.primArrayFromListN (4 * (_HEIGHT + 1))
  . concatMap (\(Hash a b c d) -> [a, b, c, d])
  . reverse . take (_HEIGHT + 1) $
    iterate (\h -> hash_branch sc h 0 h 0) (hash_leaf mempty 0)

empties :: PA.PrimArray Word64
empties = empties_with Split
{-# NOINLINE empties #-}

empties_aggregate :: PA.PrimArray Word64
empties_aggregate = empties_with Aggregate
{-# NOINLINE empties_aggregate #-}

-- commitment of a subtree at the given depth
commit :: Scheme -> Int -> Tree -> Commitment
commit sc d Empty = Commitment (Hash (ix 0) (ix 1) (ix 2) (ix 3)) 0 where
  es = case sc of
    Split     -> empties
    Aggregate -> empties_aggregate
  ix i = PA.indexPrimArray es (4 * d + i)
commit _ _ (Leaf p _) = p
commit _ _ (Node _ p _) = p
{-# INLINE commit #-}

-- sum of a subtree
total :: Tree -> Word64
total Empty = 0
total (Leaf (Commitment _ s) _) = s
total (Node _ (Commitment _ s) _) = s
{-# INLINE total #-}

-- path bit at the given depth; LSB-first within each byte
bit :: Key -> Int -> Bool
bit (Key k) d = testBit (BU.unsafeIndex k (d `quot` 8)) (d `rem` 8)
{-# INLINE bit #-}

-- an empty value with zero sum is the empty leaf
leaf :: BS.ByteString -> Word64 -> Tree
leaf v s
  | BS.null v && s == 0 = Empty
  | otherwise = Leaf (Commitment (hash_leaf v s) s) v

-- branch at the given depth, hashed over the given state and block
-- arrays; two empty children make an empty subtree, as hashing them
-- would. callers rule out sum overflow
node#
  :: Scheme -> Buffer -> Buffer -> Int -> Tree -> Tree
  -> State# Exts.RealWorld -> (# State# Exts.RealWorld, Tree #)
node# _ _ _ _ Empty Empty s0 = (# s0, Empty #)
node# sc st bk d l r s0 =
  let !(Commitment hl sl) = commit sc (d + 1) l
      !(Commitment hr sr) = commit sc (d + 1) r
  in  case hash_branch# sc st bk hl sl hr sr s0 of
        (# s1, h #) ->
          -- built strictly; a lazy tuple component would allocate a
          -- thunk for the node per level
          let !n = Node l (Commitment h (sl + sr)) r
          in  (# s1, n #)
{-# INLINE node# #-}

-- children of a subtree above leaf depth
children :: Tree -> (# Tree, Tree #)
children (Node l _ r) = (# l, r #)
children Empty = (# Empty, Empty #)
children (Leaf _ _) = (# Empty, Empty #) -- unreachable above leaf depth
{-# INLINE children #-}

-- replace the subtree at the given key's leaf, rehashing the path to it
-- over one pair of state and block arrays
update :: Scheme -> Key -> Tree -> Tree -> Tree
update sc k new t0 = with_scratch $ \st bk ->
  let go !d t s0
        | d == _HEIGHT = (# s0, new #)
        | otherwise = case children t of
            (# l, r #)
              | bit k d -> case go (d + 1) r s0 of
                  (# s1, r' #) -> node# sc st bk d l r' s1
              | otherwise -> case go (d + 1) l s0 of
                  (# s1, l' #) -> node# sc st bk d l' r s1
  in  go 0 t0

-- tree -----------------------------------------------------------------------

-- | The empty tree.
empty :: Tree
empty = Empty

-- | Insert a value and sum at a key, replacing any existing leaf.
--
--   Returns 'Nothing' if the tree's sum would overflow.
insert :: Key -> BS.ByteString -> Word64 -> Tree -> Maybe Tree
insert = insert_with Split

-- | 'insert', under a scheme.
insert_with
  :: Scheme -> Key -> BS.ByteString -> Word64 -> Tree -> Maybe Tree
insert_with sc k v s t
    | s > maxBound - rest = Nothing
    | otherwise = Just (update sc k (leaf v s) t)
  where
    rest = total t - maybe 0 snd (lookup k t)

-- | Delete the leaf at a key.
delete :: Key -> Tree -> Tree
delete = delete_with Split

-- | 'delete', under a scheme.
delete_with :: Scheme -> Key -> Tree -> Tree
delete_with sc k = update sc k Empty

-- | Look up the value and sum at a key.
lookup :: Key -> Tree -> Maybe (BS.ByteString, Word64)
lookup k = go 0 where
  go !d t = case t of
    Empty -> Nothing
    Leaf (Commitment _ s) v -> Just (v, s)
    Node l _ r -> go (d + 1) (if bit k d then r else l)

-- | The tree's root commitment.
root :: Tree -> Commitment
root = root_with Split

-- | 'root', under a scheme.
root_with :: Scheme -> Tree -> Commitment
root_with sc = commit sc 0

-- proofs ---------------------------------------------------------------------

-- | A merkle proof: the commitments of a leaf's 256 siblings, ordered
--   from the leaf up to the root.
newtype Proof = Proof [Commitment]
  deriving (Eq, Show)

-- | Produce a proof for the leaf at a key.
--
--   If no leaf exists at the key, this proves its exclusion.
prove :: Key -> Tree -> Proof
prove = prove_with Split

-- | 'prove', under a scheme.
prove_with :: Scheme -> Key -> Tree -> Proof
prove_with sc k = Proof . go 0 [] where
  go !d acc t
    | d == _HEIGHT = acc
    | otherwise = case children t of
        (# l, r #)
          | bit k d   -> go (d + 1) (commit sc (d + 1) l : acc) r
          | otherwise -> go (d + 1) (commit sc (d + 1) r : acc) l

-- | Verify that a value and sum sit at a key, under a root.
--
--   An empty value with zero sum verifies the key's exclusion. Proofs
--   whose branch sums overflow are rejected.
verify :: Key -> BS.ByteString -> Word64 -> Proof -> Commitment -> Bool
verify = verify_with Split

-- | 'verify', under a scheme.
verify_with
  :: Scheme -> Key -> BS.ByteString -> Word64 -> Proof -> Commitment
  -> Bool
verify_with sc k v s (Proof sibs) r = with_scratch $ \st bk ->
  let go !d !h !hs ps s0 = case ps of
        [] -> (# s0, d == -1 && Commitment h hs == r #)
        Commitment g gs : rest
          | d < 0 || gs > maxBound - hs -> (# s0, False #)
          | otherwise ->
              case if   bit k d
                   then hash_branch# sc st bk g gs h hs s0
                   else hash_branch# sc st bk h hs g gs s0 of
                (# s1, p #) -> go (d - 1) p (hs + gs) rest s1
  in  go (_HEIGHT - 1) (hash_leaf v s) s sibs
