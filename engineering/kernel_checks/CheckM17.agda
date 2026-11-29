{-# OPTIONS --guardedness --rewriting --cubical -WnoUnsupportedIndexedMatch #-}
module CheckM17 where

open import Data.Nat using (ℕ; _≤_; _<_; _*_; _^_)
open import Data.Empty using (⊥)

open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3
  using (rank-laderman; rank-lower-laderman; laderman-saving; saving-laderman-20-7
       ; laderman-not-below; rank-mixed; cert-laderman; cert-laderman-strict)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankUpperGF3 using (Saving₃)

-- 主签名逐字核对（与 PROVEN 登记一致）
witness : RankLE₃ 3 23
witness = rank-laderman

lower : 3 * 3 ≤ 23
lower = rank-lower-laderman

saving-gen : ∀ (p q : ℕ) → 0 < q → 20 * q ≤ 7 * p → Saving₃ p q
saving-gen = laderman-saving

saving-inst : Saving₃ 20 7
saving-inst = saving-laderman-20-7

cert₁ : 3 ^ 17 ≤ 23 ^ 6
cert₁ = cert-laderman

cert₂ : 23 ^ 7 < 3 ^ 20
cert₂ = cert-laderman-strict

notbelow : ∀ (p q : ℕ) → 6 * p < 17 * q → 23 ^ q < 3 ^ p → ⊥
notbelow = laderman-not-below

mixed : RankLE₃ 6 161
mixed = rank-mixed
