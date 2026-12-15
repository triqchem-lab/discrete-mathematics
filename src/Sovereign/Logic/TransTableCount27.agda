{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.TransTableCount27
-- 27×27 判定表的真项计数：全表 729 格中恰 126 个 true。
-- 复用 transTable27（TransTable27）、sumℕ（TensorRankCircuitGF3）、
-- bool→ℕ（HammingMetric）。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.TransTableCount27 where

open import Data.Nat using (ℕ; _+_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Vec using (Vec; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Synthesis.NumberTheory.HammingMetric using (bool→ℕ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCircuitGF3 using (sumℕ)
open import Sovereign.Logic.TransTable27 using (transTable27)

-- 全表真项计数：按行列求和 bool→ℕ。
table-true-count : ℕ
table-true-count =
  sumℕ {27} (λ i → sumℕ {27} (λ j →
    bool→ℕ (lookup (lookup transTable27 i) j)))

-- 内核逐格归约：恰 126 个真项。
table-true-count-126 : table-true-count ≡ 126
table-true-count-126 = refl
