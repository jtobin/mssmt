{-# OPTIONS_GHC -fno-warn-orphans #-}

module Fixtures (
    Fixtures(..)
  , fixtures
  , leaves
  , build
  ) where

import Control.DeepSeq
import Control.Monad (foldM)
import qualified Crypto.Hash.SHA256 as SHA256
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as B8
import Data.MSSMT
import Data.Word (Word64)

-- all fields are strict, so WHNF is NF
instance NFData Key where
  rnf = rwhnf

instance NFData Commitment where
  rnf = rwhnf

instance NFData Tree where
  rnf = rwhnf

instance NFData Proof where
  rnf (Proof ps) = rnf ps

-- | A tree of 1024 leaves, its root, a leaf in it, a key not in it,
--   and their proofs.
data Fixtures = Fixtures {
    f_tree   :: !Tree
  , f_root   :: !Commitment
  , f_key    :: !Key
  , f_value  :: !BS.ByteString
  , f_sum    :: !Word64
  , f_proof  :: !Proof
  , f_out    :: !Key
  , f_xproof :: !Proof
  }

instance NFData Fixtures where
  rnf (Fixtures t r k v s p o x) =
    rnf t `seq` rnf r `seq` rnf k `seq` rnf v `seq` rnf s
      `seq` rnf p `seq` rnf o `seq` rnf x

fixtures :: Fixtures
fixtures = Fixtures t (root t) k v s (prove k t) o (prove o t) where
  t = build (leaves 1024)
  (k, v, s) = leaf_of 1
  o = key_of 0

-- | n distinct leaves.
leaves :: Int -> [(Key, BS.ByteString, Word64)]
leaves n = fmap leaf_of [1 .. n]

leaf_of :: Int -> (Key, BS.ByteString, Word64)
leaf_of i =
  (key_of i, SHA256.hash (B8.pack ('v' : show i)), fromIntegral i)

key_of :: Int -> Key
key_of i = case key (SHA256.hash (B8.pack (show i))) of
  Just k -> k
  Nothing -> error "bang"

-- | Build a tree from leaves.
build :: [(Key, BS.ByteString, Word64)] -> Tree
build ls = case foldM (\t (k, v, s) -> insert k v s t) empty ls of
  Just t -> t
  Nothing -> error "bang"
