{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module CheckM16B where
open import Data.Nat using (ℕ; _*_; _≤_)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (rank-lower; check-lower-strassen)
t1 : ∀ n r → RankLE₃ n r → n * n ≤ r
t1 = rank-lower
t2 : 2 * 2 ≤ 7
t2 = check-lower-strassen
