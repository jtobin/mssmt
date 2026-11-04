{-# OPTIONS_HADDOCK prune #-}

-- |
-- Module: Data.MSSMT
-- Copyright: (c) 2026 Jared Tobin
-- License: MIT
-- Maintainer: Jared Tobin <jared@jtobin.io>
--
-- A merkle-sum sparse merkle tree (MS-SMT).
--
-- The tree has 2^256 leaves, addressed by 256-bit keys. Each leaf
-- holds a value and a sum, and commits to both via sha256(value ||
-- sum). Each branch commits to the hash and sum of each of its
-- children, via sha256(left || left sum || right || right sum), and
-- its sum is the sum of theirs. A subtree holding no leaves is the
-- full subtree of empty leaves (an empty value with zero sum), hashed
-- as any other.

module Data.MSSMT (
  -- * Keys, hashes, and commitments
    Key
  , key
  , Hash
  , parse_hash
  , serialize_hash
  , Commitment(..)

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

import Data.MSSMT.Internal
import Prelude hiding (lookup)
