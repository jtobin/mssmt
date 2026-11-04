{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RecordWildCards #-}

module Main where

import Control.Monad (foldM)
import Criterion.Main
import Data.MSSMT
import Fixtures
import Prelude hiding (lookup)

main :: IO ()
main = defaultMain [
    env (pure fixtures) $ \ ~f -> bgroup "mssmt" [
        bench_insert f
      , bench_delete f
      , bench_lookup f
      , bench_prove f
      , bench_verify f
      , bench_build
      , bench_insert_many f
      ]
  ]

bench_insert :: Fixtures -> Benchmark
bench_insert ~Fixtures {..} = bgroup "insert" [
    bench "empty tree" $ nf (insert f_out "v" 1) empty
  , bench "1024 leaves, fresh key" $ nf (insert f_out "v" 1) f_tree
  , bench "1024 leaves, fresh key in a leaf's slot" $
      nf (insert f_near "v" 1) f_tree
  , bench "1024 leaves, replace" $ nf (insert f_key "v" 1) f_tree
  ]

bench_delete :: Fixtures -> Benchmark
bench_delete ~Fixtures {..} = bgroup "delete" [
    bench "1024 leaves, present" $ nf (delete f_key) f_tree
  , bench "1024 leaves, absent" $ nf (delete f_out) f_tree
  ]

bench_lookup :: Fixtures -> Benchmark
bench_lookup ~Fixtures {..} = bgroup "lookup" [
    bench "1024 leaves, present" $ nf (lookup f_key) f_tree
  , bench "1024 leaves, absent" $ nf (lookup f_out) f_tree
  ]

bench_prove :: Fixtures -> Benchmark
bench_prove ~Fixtures {..} = bgroup "prove" [
    bench "1024 leaves, inclusion" $ nf (prove f_key) f_tree
  , bench "1024 leaves, exclusion" $ nf (prove f_out) f_tree
  , bench "1024 leaves, exclusion in a leaf's slot" $
      nf (prove f_near) f_tree
  ]

bench_verify :: Fixtures -> Benchmark
bench_verify ~Fixtures {..} = bgroup "verify" [
    bench "inclusion" $ nf (verify f_key f_value f_sum f_proof) f_root
  , bench "exclusion" $ nf (verify f_out mempty 0 f_xproof) f_root
  ]

bench_build :: Benchmark
bench_build = env (pure (leaves 64)) $ \ls -> bgroup "build (64 leaves)" [
    bench "one at a time" $ nf build ls
  , bench "batched" $ nf (insert_many ls) empty
  ]

bench_insert_many :: Fixtures -> Benchmark
bench_insert_many ~Fixtures {..} =
  env (pure (drop 1024 (leaves 1088))) $ \ls ->
    bgroup "insert 64 leaves into 1024" [
      bench "one at a time" $ nf (\t -> foldM ins t ls) f_tree
    , bench "batched" $ nf (insert_many ls) f_tree
    ]
  where
    ins t (k, v, s) = insert k v s t
