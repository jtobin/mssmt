{-# LANGUAGE OverloadedStrings #-}

module Main where

import Control.Monad (foldM)
import qualified Data.Aeson as A
import Data.Bits (testBit)
import qualified Data.ByteString as BS
import qualified Data.Map.Strict as M
import Data.Maybe (isJust)
import Data.MSSMT
import qualified Data.MSSMT.Aggregate as Agg
import qualified Data.MSSMT.Internal as I
import Data.Word (Word32, Word64)
import Prelude hiding (lookup)
import Test.Tasty
import Test.Tasty.HUnit
import qualified Test.Tasty.QuickCheck as Q
import qualified Reference as R
import qualified Vectors as V

main :: IO ()
main = do
  vs <- traverse load files
  defaultMain $ testGroup "mssmt" [
      units
    , hashing
    , properties
    , testGroup "taproot-assets vectors" (zipWith V.execute files vs)
    ]
  where
    files = [
        "mssmt_tree_proofs.json"
      , "mssmt_tree_deletion.json"
      , "mssmt_tree_replacement.json"
      , "mssmt_tree_error_cases.json"
      ]
    load :: FilePath -> IO V.Vectors
    load f = A.eitherDecodeFileStrict' ("etc/" <> f)
      >>= either (\e -> fail (f <> ": " <> e)) pure

-- units ----------------------------------------------------------------------

units :: TestTree
units = testGroup "units" [
    testCase "keys are 32 bytes" $ do
      assertBool "31" (not (isJust (key (BS.replicate 31 0))))
      assertBool "32" (isJust (key (BS.replicate 32 0)))
      assertBool "33" (not (isJust (key (BS.replicate 33 0))))
  , testCase "hashes are 32 bytes" $ do
      assertBool "31" (not (isJust (parse_hash (BS.replicate 31 0))))
      assertBool "33" (not (isJust (parse_hash (BS.replicate 33 0))))
  , Q.testProperty "serialize_hash . parse_hash ~ id" $
      Q.forAll (BS.pack <$> Q.vector 32) $ \bs ->
        fmap serialize_hash (parse_hash bs) Q.=== Just bs
  , testCase "an empty value with zero sum is the empty leaf" $
      case key (BS.replicate 32 0) of
        Nothing -> assertFailure "key"
        Just k -> assertEqual mempty (Just empty) (insert k mempty 0 empty)
  , testCase "the empty tree is the full tree of empty leaves" $
      let Commitment h s = root empty
      in  assertEqual mempty (R.root M.empty) (serialize_hash h, s)
  , testCase "proofs have 256 siblings" $
      case key (BS.replicate 32 0) of
        Nothing -> assertFailure "key"
        Just k -> case insert k "a" 1 empty of
          Nothing -> assertFailure "insert"
          Just t -> do
            let Proof ps = prove k t
            assertEqual "length" 256 (length ps)
            assertBool "short" $
              not (verify k "a" 1 (Proof (drop 1 ps)) (root t))
            assertBool "long" $
              not (verify k "a" 1 (Proof (ps <> take 1 ps)) (root t))
  ]

-- hashing --------------------------------------------------------------------

gen_hash :: Q.Gen Hash
gen_hash = fmap BS.pack (Q.vector 32) `Q.suchThatMap` parse_hash

-- each hash agrees with the reference; the native paths are checked
-- only where hardware SHA-256 is available
hashing :: TestTree
hashing = testGroup "hashing" $ [
      Q.testProperty "hash_leaf ~ reference" $ \v -> Q.forAll big $ \s ->
        serialize_hash (I.hash_leaf (BS.pack v) s)
          Q.=== R.hash_leaf (BS.pack v) s
    , split "hash_node_split_pure" I.hash_node_split_pure
    , aggregate "hash_node_aggregate_pure" I.hash_node_aggregate_pure
    ]
  <> [ split "hash_node_split_native" I.hash_node_split_native | I.native ]
  <> [ aggregate "hash_node_aggregate_native" I.hash_node_aggregate_native
     | I.native
     ]
  where
    split name f = Q.testProperty (name <> " ~ reference") $
      Q.forAll gen_hash $ \l -> Q.forAll big $ \sl ->
      Q.forAll gen_hash $ \r -> Q.forAll big $ \sr ->
        serialize_hash (f l sl r sr)
          Q.=== R.hash_node_split (serialize_hash l) sl (serialize_hash r) sr
    aggregate name f = Q.testProperty (name <> " ~ reference") $
      Q.forAll gen_hash $ \l -> Q.forAll gen_hash $ \r ->
      Q.forAll big $ \s ->
        serialize_hash (f l r s)
          Q.=== R.hash_node_aggregate (serialize_hash l) (serialize_hash r) s

-- properties -----------------------------------------------------------------

-- a key with the given prefix
gen_key :: BS.ByteString -> Q.Gen Key
gen_key pre =
  fmap ((pre <>) . BS.pack) (Q.vector (32 - BS.length pre))
    `Q.suchThatMap` key

-- a nonempty leaf, with a sum small enough that trees of leaves don't
-- overflow
data E = E !Key !BS.ByteString !Word64
  deriving Show

-- leaves whose keys share a random prefix, so that their paths share
-- up to 256 levels (and keys may collide)
data Es = Es !BS.ByteString [E]
  deriving Show

instance Q.Arbitrary Es where
  arbitrary = do
    pre <- BS.pack <$> (Q.chooseInt (0, 32) >>= Q.vector)
    Es pre <$> Q.listOf (E
      <$> gen_key pre
      <*> fmap BS.pack (Q.listOf1 Q.arbitrary)
      <*> fmap fromIntegral (Q.arbitrary :: Q.Gen Word32))
  shrink (Es pre es) = Es pre <$> Q.shrinkList (const []) es

build :: [E] -> Maybe Tree
build = foldM (\t (E k v s) -> insert k v s t) empty

-- later leaves replace earlier ones
model :: [E] -> M.Map Key (BS.ByteString, Word64)
model es = M.fromList [(k, (v, s)) | E k v s <- es]

-- a key from the leaves, or a fresh one under their prefix
pick :: Es -> Q.Gen Key
pick (Es pre es) = Q.oneof (gen_key pre : [Q.elements ks | not (null ks)])
  where
    ks = [k | E k _ _ <- es]

-- a sum, often near maxBound
big :: Q.Gen Word64
big = Q.oneof [
    Q.arbitrary
  , (maxBound -) . fromIntegral <$> (Q.arbitrary :: Q.Gen Word32)
  ]

-- key the model by raw bytes
raw :: M.Map Key a -> M.Map BS.ByteString a
raw = M.mapKeysMonotonic (\(I.Key bs) -> bs)

-- path bit at the given depth; LSB-first within each byte
kbit :: Key -> Int -> Bool
kbit (I.Key bs) d = testBit (BS.index bs (d `quot` 8)) (d `rem` 8)

-- every branch holds two or more leaves, and every leaf's key follows
-- its path
compact :: I.Tree -> Bool
compact = isJust . go 0 [] where
  go :: Int -> [Bool] -> I.Tree -> Maybe Int
  go _ _ I.Empty = Just 0
  go d path (I.Leaf _ _ k _)
    | reverse path == fmap (kbit k) [0 .. d - 1] = Just 1
    | otherwise = Nothing
  go d path (I.Node l _ r) = do
    a <- go (d + 1) (False : path) l
    b <- go (d + 1) (True : path) r
    if a + b >= 2 then Just (a + b) else Nothing

-- whether a key's path ends at another key's leaf
at_leaf :: Key -> I.Tree -> Bool
at_leaf k = go 0 where
  go d t = case t of
    I.Empty -> False
    I.Leaf _ _ k' _ -> k' /= k
    I.Node l _ r -> go (d + 1) (if kbit k d then r else l)

-- the internal tree underlying a split tree
build_raw :: [E] -> Maybe I.Tree
build_raw = foldM (\t (E k v s) -> I.insert_with I.Split k v s t) I.empty

with_tree :: [E] -> (Tree -> Q.Property) -> Q.Property
with_tree es f = case build es of
  Nothing -> Q.counterexample "overflow" False
  Just t -> f t

properties :: TestTree
properties = testGroup "properties" [
    Q.testProperty "lookup agrees with a map model" $ \(Es _ es) ->
      with_tree es $ \t ->
        Q.property $
          all (\(k, l) -> lookup k t == Just l) (M.toList (model es))

  , Q.testProperty "root sum is the sum of leaf sums" $ \(Es _ es) ->
      with_tree es $ \t ->
        let Commitment _ s = root t
        in  toInteger s Q.=== sum (fmap (toInteger . snd) (model es))

  , Q.testProperty "root agrees with the reference" $ \(Es _ es) ->
      with_tree es $ \t ->
        let Commitment h s = root t
        in  (serialize_hash h, s) Q.=== R.root (raw (model es))

  , Q.testProperty "aggregate root agrees with the reference" $ \(Es _ es) ->
      let ins t (E k v s) = Agg.insert k v s t
      in  case foldM ins Agg.empty es of
            Nothing -> Q.counterexample "overflow" False
            Just t ->
              let Commitment h s = Agg.root t
              in  (serialize_hash h, s) Q.=== R.root_aggregate (raw (model es))

  , Q.testProperty "trees are compact" $ \(Es _ es) ->
      Q.forAll (Q.sublistOf (M.keys (model es))) $ \ks ->
        case build_raw es of
          Nothing -> Q.counterexample "overflow" False
          Just t ->
            compact t Q..&&. compact (foldr (I.delete_with I.Split) t ks)

  , Q.testProperty "trees are independent of insertion history" $
      \(Es _ es) ->
        build es Q.=== build [E k v s | (k, (v, s)) <- M.toList (model es)]

  , Q.testProperty "delete k . insert k v s == delete k" $ \x@(Es _ es) ->
      Q.forAll (pick x) $ \k ->
        with_tree es $ \t ->
          fmap (delete k) (insert k "v" 1 t) Q.=== Just (delete k t)

  , Q.testProperty "deleting every leaf yields the empty tree" $ \(Es _ es) ->
      with_tree es $ \t ->
        foldr delete t (M.keys (model es)) Q.=== empty

  , Q.testProperty "inclusion proofs verify" $ \(Es _ es) ->
      with_tree es $ \t ->
        Q.property $ all
          (\(k, (v, s)) -> verify k v s (prove k t) (root t))
          (M.toList (model es))

  , Q.testProperty "exclusion proofs verify" $ \x@(Es _ es) ->
      Q.forAll (pick x) $ \k ->
        M.notMember k (model es) Q.==>
          with_tree es $ \t ->
            Q.classify (maybe False (at_leaf k) (build_raw es))
              "ends at another leaf" $
              verify k mempty 0 (prove k t) (root t)

  , Q.testProperty "proofs reject a wrong value or sum" $ \(Es _ es) ->
      with_tree es $ \t ->
        Q.property $ all
          (\(k, (v, s)) ->
               not (verify k (v <> "x") s (prove k t) (root t))
            && not (verify k v (s + 1) (prove k t) (root t))
            && not (verify k mempty 0 (prove k t) (root t)))
          (M.toList (model es))

  , Q.testProperty "insert fails iff the root sum would overflow" $
      \x@(Es _ es) -> Q.forAll (pick x) $ \k -> Q.forAll big $ \s ->
        with_tree es $ \t ->
          let m    = model es
              rest = sum (fmap (toInteger . snd) (M.delete k m))
              fits = rest + toInteger s <= toInteger (maxBound :: Word64)
          in  Q.classify fits "fits" $ isJust (insert k "v" s t) Q.=== fits
  ]
