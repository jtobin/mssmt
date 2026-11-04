{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RecordWildCards #-}

module Main where

import Control.DeepSeq
import Data.MSSMT
import Fixtures
import Prelude hiding (lookup)
import Weigh

-- note that 'weigh' doesn't work properly in a repl
main :: IO ()
main = do
  let !f  = force fixtures
      !ls = force (leaves 64)
  mainWith $ do
    insert_ f
    delete_ f
    lookup_ f
    prove_ f
    verify_ f
    func "build (64 leaves)" build ls

insert_ :: Fixtures -> Weigh ()
insert_ Fixtures {..} = wgroup "insert" $ do
  func "empty tree" (insert f_out "v" 1) empty
  func "1024 leaves, fresh key" (insert f_out "v" 1) f_tree
  func "1024 leaves, fresh key in a leaf's slot" (insert f_near "v" 1) f_tree
  func "1024 leaves, replace" (insert f_key "v" 1) f_tree

delete_ :: Fixtures -> Weigh ()
delete_ Fixtures {..} = wgroup "delete" $ do
  func "1024 leaves, present" (delete f_key) f_tree
  func "1024 leaves, absent" (delete f_out) f_tree

lookup_ :: Fixtures -> Weigh ()
lookup_ Fixtures {..} = wgroup "lookup" $ do
  func "1024 leaves, present" (lookup f_key) f_tree
  func "1024 leaves, absent" (lookup f_out) f_tree

prove_ :: Fixtures -> Weigh ()
prove_ Fixtures {..} = wgroup "prove" $ do
  func "1024 leaves, inclusion" (prove f_key) f_tree
  func "1024 leaves, exclusion" (prove f_out) f_tree
  func "1024 leaves, exclusion in a leaf's slot" (prove f_near) f_tree

verify_ :: Fixtures -> Weigh ()
verify_ Fixtures {..} = wgroup "verify" $ do
  func "inclusion" (verify f_key f_value f_sum f_proof) f_root
  func "exclusion" (verify f_out mempty 0 f_xproof) f_root
