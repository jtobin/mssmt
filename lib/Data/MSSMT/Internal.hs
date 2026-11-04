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
--   A subtree holding a single leaf is stored as that leaf, at the
--   subtree's height, and a branch is stored only where two or more
--   leaves lie beneath it.
data Tree =
    Empty
    -- a subtree holding exactly one leaf: the subtree's commitment at
    -- its height, the leaf's hash, and the leaf's key and value
  | Leaf {-# UNPACK #-} !Commitment {-# UNPACK #-} !Hash !Key !BS.ByteString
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

-- hash of the empty subtree at the given depth
empty_hash :: Scheme -> Int -> Hash
empty_hash sc d = Hash (ix 0) (ix 1) (ix 2) (ix 3) where
  es = case sc of
    Split     -> empties
    Aggregate -> empties_aggregate
  ix i = PA.indexPrimArray es (4 * d + i)
{-# INLINE empty_hash #-}

-- commitment of a subtree at the given depth
commit :: Scheme -> Int -> Tree -> Commitment
commit sc d Empty = Commitment (empty_hash sc d) 0
commit _ _ (Leaf c _ _ _) = c
commit _ _ (Node _ c _) = c
{-# INLINE commit #-}

-- sum of a subtree
total :: Tree -> Word64
total Empty = 0
total (Leaf (Commitment _ s) _ _ _) = s
total (Node _ (Commitment _ s) _) = s
{-# INLINE total #-}

-- path bit at the given depth; LSB-first within each byte
bit :: Key -> Int -> Bool
bit (Key k) d = testBit (BU.unsafeIndex k (d `quot` 8)) (d `rem` 8)
{-# INLINE bit #-}

-- the first depth, at or below the given one, at which two keys' paths
-- diverge; callers ensure the keys are distinct, and agree above it
diverge :: Key -> Key -> Int -> Int
diverge k k' = go where
  go !d
    | bit k d /= bit k' d = d
    | otherwise = go (d + 1)

-- raise a single-leaf subtree's commitment from one depth to a
-- shallower one, pairing it with an empty sibling at each level between
raise#
  :: Scheme -> Buffer -> Buffer -> Key -> Int -> Int -> Commitment
  -> State# Exts.RealWorld -> (# State# Exts.RealWorld, Commitment #)
raise# sc st bk k to from (Commitment h0 s) = go (from - 1) h0 where
  go !d !h s0
    | d < to = let !c = Commitment h s in (# s0, c #)
    | otherwise =
        let !e = empty_hash sc (d + 1)
        in  case if   bit k d
                 then hash_branch# sc st bk e 0 h s s0
                 else hash_branch# sc st bk h s e 0 s0 of
              (# s1, h' #) -> go (d - 1) h' s1

-- a single-leaf subtree at the given depth, given the leaf's hash
leaf#
  :: Scheme -> Buffer -> Buffer -> Int -> Key -> Hash -> Word64
  -> BS.ByteString
  -> State# Exts.RealWorld -> (# State# Exts.RealWorld, Tree #)
leaf# sc st bk d k lh s v s0 =
  case raise# sc st bk k d _HEIGHT (Commitment lh s) s0 of
    (# s1, c #) -> let !t = Leaf c lh k v in (# s1, t #)

-- a subtree at the given depth with the given children, hashed over the
-- given state and block arrays. a lone leaf beside an empty subtree is
-- raised to this depth in their place, and two empty children make an
-- empty subtree. callers rule out sum overflow
node#
  :: Scheme -> Buffer -> Buffer -> Int -> Tree -> Tree
  -> State# Exts.RealWorld -> (# State# Exts.RealWorld, Tree #)
node# _ _ _ _ Empty Empty s0 = (# s0, Empty #)
node# sc st bk d Empty (Leaf c lh k v) s0 = lift# sc st bk d c lh k v s0
node# sc st bk d (Leaf c lh k v) Empty s0 = lift# sc st bk d c lh k v s0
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

-- raise a single-leaf subtree one level, to the given depth
lift#
  :: Scheme -> Buffer -> Buffer -> Int -> Commitment -> Hash -> Key
  -> BS.ByteString
  -> State# Exts.RealWorld -> (# State# Exts.RealWorld, Tree #)
lift# sc st bk d c lh k v s0 = case raise# sc st bk k d (d + 1) c s0 of
  (# s1, c' #) -> let !t = Leaf c' lh k v in (# s1, t #)

-- insert a leaf, given its hash, rehashing the path to it over one pair
-- of state and block arrays
insert_leaf
  :: Scheme -> Key -> Hash -> Word64 -> BS.ByteString -> Tree -> Tree
insert_leaf sc k lh s v t0 = with_scratch $ \st bk ->
  let go !d t s0 = case t of
        Empty -> leaf# sc st bk d k lh s v s0
        Leaf (Commitment _ s') lh' k' v'
          | k' == k   -> leaf# sc st bk d k lh s v s0
          | otherwise ->
              let p = diverge k k' d
                  -- the two leaves, beneath the branch where their paths
                  -- diverge
                  new = leaf# sc st bk (p + 1) k lh s v
                  old = leaf# sc st bk (p + 1) k' lh' s' v'
                  pair s1 =
                    case new s1 of { (# s2, a #) ->
                    case old s2 of { (# s3, b #) ->
                    if   bit k p
                    then node# sc st bk p b a s3
                    else node# sc st bk p a b s3 }}
                  -- the branches from there up to this depth, each with
                  -- an empty sibling
                  up j s1
                    | j == p = pair s1
                    | otherwise = case up (j + 1) s1 of
                        (# s2, c #)
                          | bit k j   -> node# sc st bk j Empty c s2
                          | otherwise -> node# sc st bk j c Empty s2
              in  up d s0
        Node l _ r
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
    -- an empty value with zero sum is the empty leaf
    | BS.null v && s == 0 = Just (delete_with sc k t)
    | otherwise = Just (insert_leaf sc k (hash_leaf v s) s v t)
  where
    rest = total t - maybe 0 snd (lookup k t)

-- | Delete the leaf at a key.
delete :: Key -> Tree -> Tree
delete = delete_with Split

-- | 'delete', under a scheme.
delete_with :: Scheme -> Key -> Tree -> Tree
delete_with sc k t0 = case lookup k t0 of
  Nothing -> t0
  Just _  -> with_scratch $ \st bk ->
    let go !d t s0 = case t of
          -- the key is present, so a leaf on its path is its own
          Empty -> (# s0, Empty #)
          Leaf {} -> (# s0, Empty #)
          Node l _ r
            | bit k d -> case go (d + 1) r s0 of
                (# s1, r' #) -> node# sc st bk d l r' s1
            | otherwise -> case go (d + 1) l s0 of
                (# s1, l' #) -> node# sc st bk d l' r s1
    in  go 0 t0

-- | Look up the value and sum at a key.
lookup :: Key -> Tree -> Maybe (BS.ByteString, Word64)
lookup k = go 0 where
  go !d t = case t of
    Empty -> Nothing
    Leaf (Commitment _ s) _ k' v
      | k' == k   -> Just (v, s)
      | otherwise -> Nothing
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
prove_with sc k t0 = with_scratch $ \st bk ->
  let -- empty siblings at depths j through j1 - 1
      pad j j1 acc
        | j == j1 = acc
        | otherwise =
            pad (j + 1) j1 (Commitment (empty_hash sc (j + 1)) 0 : acc)
      go !d acc t s0 = case t of
        Empty -> (# s0, Proof (pad d _HEIGHT acc) #)
        Leaf (Commitment _ s') lh' k' _
          | k' == k   -> (# s0, Proof (pad d _HEIGHT acc) #)
          | otherwise ->
              -- the leaf's subtree is the sibling where the paths diverge
              let p  = diverge k k' d
                  c0 = Commitment lh' s'
              in  case raise# sc st bk k' (p + 1) _HEIGHT c0 s0 of
                    (# s1, c #) ->
                      (# s1, Proof (pad (p + 1) _HEIGHT (c : pad d p acc)) #)
        Node l _ r
          | bit k d   -> go (d + 1) (commit sc (d + 1) l : acc) r s0
          | otherwise -> go (d + 1) (commit sc (d + 1) r : acc) l s0
  in  go 0 [] t0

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
