{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.BridgeTensor27
-- ⟨3,3,3⟩ 的三个指标三元组 (i,j,k) ∈ Fin 3³ 与 State27 的集合双射。
-- 同时把库内矩阵秩预算桥接为 27 ≤ Σ 秩（不声称 det P=±1，也不声称 27 个非零结构常数）。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.BridgeTensor27 where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≤_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; *-suc)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import Sovereign.Logic.State27
  using (State27; st27-code; st27-decode; st27-decode-code; st27-code-decode)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBudgetGF3 using (Idx)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SigmaRankGF3 using (Σℕ; matP; Σℕ-mono)
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3 using (rankF; rk; lower; col-decomp₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3PiecesOfGF3 using (Σ-rank-budget)

--------------------------------------------------------------------------------
-- 1. 三重指标 Idx 3 与 State27 的双射
--------------------------------------------------------------------------------

tensorIdx27 : Idx 3 → State27
tensorIdx27 (i , j , k) = (i , j , k)

stateToTensorIdx27 : State27 → Idx 3
stateToTensorIdx27 (i , j , k) = (i , j , k)

tensorIdx27-round : ∀ x → stateToTensorIdx27 (tensorIdx27 x) ≡ x
tensorIdx27-round (i , j , k) = refl

stateToTensorIdx27-round : ∀ x → tensorIdx27 (stateToTensorIdx27 x) ≡ x
stateToTensorIdx27-round (i , j , k) = refl

--------------------------------------------------------------------------------
-- 2. 秩预算：已证桥接，不做未证断言
--------------------------------------------------------------------------------

tensor-Σ-rank-budget : ∀ {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  27 ≤ Σℕ (λ t → rk (rankF (matP (RankLE.ra ρ) t)))
tensor-Σ-rank-budget = Σ-rank-budget

tensor-rk≤3 : ∀ A → rk (rankF A) ≤ 3
tensor-rk≤3 A = lower (rankF A) 3 (col-decomp₃ A)

tensor-Σ-rk≤3r : ∀ {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  Σℕ (λ t → rk (rankF (matP (RankLE.ra ρ) t))) ≤ 3 * r
tensor-Σ-rk≤3r {r} ρ = ≤-trans bound (≤-reflexive (const3 r))
  where
    bound : Σℕ (λ t → rk (rankF (matP (RankLE.ra ρ) t))) ≤ Σℕ {r} (λ _ → 3)
    bound = Σℕ-mono _ _ (λ t → tensor-rk≤3 (matP (RankLE.ra ρ) t))
    const3 : (n : ℕ) → Σℕ {n} (λ _ → 3) ≡ 3 * n
    const3 zero = refl
    const3 (suc n) = trans (cong (3 +_) (const3 n)) (sym (*-suc 3 n))

tensor-Σ-between-3r : ∀ {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (27 ≤ Σℕ (λ t → rk (rankF (matP (RankLE.ra ρ) t)))) ×
  (Σℕ (λ t → rk (rankF (matP (RankLE.ra ρ) t))) ≤ 3 * r)
tensor-Σ-between-3r ρ = tensor-Σ-rank-budget ρ , tensor-Σ-rk≤3r ρ
