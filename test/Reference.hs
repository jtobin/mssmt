-- Reference MS-SMT hashing over bytes, straight from the definitions.

module Reference (
    hash_leaf
  , hash_node_split
  , hash_node_aggregate
  , root
  , root_aggregate
  ) where

import qualified Crypto.Hash.SHA256 as SHA256
import Data.Bits (testBit)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Builder as BSB
import qualified Data.ByteString.Lazy as BL
import Data.List (partition)
import qualified Data.Map.Strict as M
import Data.Word (Word64)

type Branch =
  BS.ByteString -> Word64 -> BS.ByteString -> Word64 -> BS.ByteString

sha256 :: BSB.Builder -> BS.ByteString
sha256 = SHA256.hash . BL.toStrict . BSB.toLazyByteString

-- sha256(value || sum)
hash_leaf :: BS.ByteString -> Word64 -> BS.ByteString
hash_leaf v s = sha256 (BSB.byteString v <> BSB.word64BE s)

-- sha256(left || left sum || right || right sum)
hash_node_split :: Branch
hash_node_split l sl r sr = sha256 $
  BSB.byteString l <> BSB.word64BE sl <> BSB.byteString r <> BSB.word64BE sr

-- sha256(left || right || sum)
hash_node_aggregate
  :: BS.ByteString -> BS.ByteString -> Word64 -> BS.ByteString
hash_node_aggregate l r s = sha256 $
  BSB.byteString l <> BSB.byteString r <> BSB.word64BE s

-- the root hash and sum of the tree holding the given leaves, keyed
-- by 32-byte keys
root :: M.Map BS.ByteString (BS.ByteString, Word64) -> (BS.ByteString, Word64)
root = root_by hash_node_split

root_aggregate
  :: M.Map BS.ByteString (BS.ByteString, Word64) -> (BS.ByteString, Word64)
root_aggregate = root_by (\l sl r sr -> hash_node_aggregate l r (sl + sr))

root_by
  :: Branch
  -> M.Map BS.ByteString (BS.ByteString, Word64)
  -> (BS.ByteString, Word64)
root_by branch = go empties 0 . M.toList where
  -- the full subtrees of empty leaves, by depth
  empties = reverse . take 257 $
    iterate (\(h, _) -> (branch h 0 h 0, 0)) (hash_leaf mempty 0, 0)

  go (e : es) d ls = case ls of
    [] -> e
    [(_, (v, s))] | d == 256 -> (hash_leaf v s, s)
    _ ->
      let (rs, ls') = partition (\(k, _) -> bit k d) ls
          (hl, sl) = go es (d + 1) ls'
          (hr, sr) = go es (d + 1) rs
      in  (branch hl sl hr sr, sl + sr)
  go [] _ _ = error "reference: below leaf depth"

-- path bit at the given depth; LSB-first within each byte
bit :: BS.ByteString -> Int -> Bool
bit k d = testBit (BS.index k (d `quot` 8)) (d `rem` 8)
