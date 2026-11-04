{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RecordWildCards #-}

-- Bytes allocated per operation, measured over distinct inputs so that
-- no result can be shared between runs. Run with +RTS -s for the
-- process's totals as well.

module Main where

import Control.DeepSeq (NFData, force)
import Control.Exception (evaluate)
import Control.Monad (forM_)
import Data.MSSMT
import Fixtures
import GHC.Stats (allocated_bytes, getRTSStats)
import Prelude hiding (lookup)
import System.Mem (performMajorGC)
import Text.Printf (printf)

-- mean bytes allocated by evaluating f on each input to normal form
per :: NFData b => (a -> b) -> [a] -> IO Double
per f xs = do
  performMajorGC
  a <- allocated_bytes <$> getRTSStats
  forM_ xs $ \x -> evaluate (force (f x))
  performMajorGC
  b <- allocated_bytes <$> getRTSStats
  pure (fromIntegral (b - a) / fromIntegral (length xs))

main :: IO ()
main = do
  Fixtures {..} <- evaluate (force fixtures)
  -- the keys in the 1024-leaf fixture tree, and as many not in it
  ins <- evaluate (force [k | (k, _, _) <- leaves 1024])
  outs <- evaluate (force [k | (k, _, _) <- drop 1024 (leaves 2048)])
  proofs <- evaluate $
    force [(k, v, s, prove k f_tree) | (k, v, s) <- leaves 1024]
  let run name m = m >>= printf "%-24s %8.0f bytes\n" (name :: String)
  run "baseline" (per (const ()) ins)
  run "insert, fresh key" (per (\k -> insert k "v" 1 f_tree) outs)
  run "insert, replace" (per (\k -> insert k "v" 1 f_tree) ins)
  run "delete, present" (per (`delete` f_tree) ins)
  run "lookup, present" (per (`lookup` f_tree) ins)
  run "prove, inclusion" (per (`prove` f_tree) ins)
  run "prove, exclusion" (per (`prove` f_tree) outs)
  run "verify, inclusion" $
    per (\(k, v, s, p) -> verify k v s p f_root) proofs
