{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.StructureConstants27
-- ⟨3,3,3⟩ 的 27 个非零结构常数：在全 729 个指标三元组上按库内 mm 逐点判定。
-- 复用 mm (TensorRankGF3)、suppInd (TensorRankSparseGF3)、sumℕ (TensorRankCircuitGF3)。
-- 本模块只证明非零位置计数 = 27；不涉及 det P=±1。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.StructureConstants27 where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (mm; Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankSparseGF3 using (suppInd)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCircuitGF3 using (sumℕ)

-- 全 3^6 = 729 个指标三元组上的 mm 支撑计数。
mm-support : ℕ
mm-support =
  sumℕ {3} (λ x1 → sumℕ {3} (λ x2 →
  sumℕ {3} (λ y1 → sumℕ {3} (λ y2 →
  sumℕ {3} (λ z1 → sumℕ {3} (λ z2 →
    suppInd (mm 3 (x1 , x2) (y1 , y2) (z1 , z2))))))))

-- 内核逐项归约：恰 27 个非零结构常数。
mm-support-27 : mm-support ≡ 27
mm-support-27 = refl
