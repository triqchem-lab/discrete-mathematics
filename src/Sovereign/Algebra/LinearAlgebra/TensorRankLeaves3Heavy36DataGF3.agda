{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy36DataGF3
-- M55 重条目分册 36 的共享数据: 基、候选、覆盖表、平面块（搬运的四个矩阵与两条矩阵等式、正交性表与叶子构造器、引理 hyp）。
-- 做法见 TensorRankLeaves3TreeGF3（M55, 轻条目）; 生成器也是同一个。这里没有叶子的定义, 也没有树:
-- 树在 TensorRankLeaves3Heavy36Part<k>GF3 的几个模块里（每片叶子的定义跟着它的子树走）,
-- 主模块 TensorRankLeaves3Heavy36GF3 把它们接起来并给出 V₃₆-bound。拆开的理由是编译的峰值内存（PROVEN §三十九）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy36DataGF3 where

open import Data.Nat using (ℕ; zero; suc; _≤_; _+_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (Σ; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3TreeGF3 using (Bc₅; X₅; Y₅; eqBc₅)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₇; V₇-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₁; V₁₁-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)


--------------------------------------------------------------------------------
-- §1 轨道 36: 002010000; 000002100; 000000010, 界 12
--------------------------------------------------------------------------------

B₃₆ : Fin 3 → Mat₃
B₃₆ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₃₆ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₃₆ (fsuc (fsuc fzero)) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))

T₃₆ : Fin 3 → Pos 3 → Out 3 → Trit
T₃₆ = ix B₃₆

-- 十三条候选限制到 V 上的泛函
ω₃₆ : Fin 13 → Fin 3 → Trit
ω₃₆ fzero = vec₃ T₂ T₀ T₀
ω₃₆ (fsuc fzero) = vec₃ T₀ T₂ T₀
ω₃₆ (fsuc (fsuc fzero)) = vec₃ T₂ T₂ T₀
ω₃₆ (fsuc (fsuc (fsuc fzero))) = vec₃ T₁ T₂ T₀
ω₃₆ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₀ T₀ T₁
ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₂ T₀ T₁
ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₁ T₀ T₁
ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₀ T₂ T₁
ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₂ T₂ T₁
ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₁ T₂ T₁
ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₀ T₁ T₁
ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₂ T₁ T₁
ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₁ T₁ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₃₆ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₃₆ i k))))
go₃₆ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₃₆ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₁ (ω₃₆ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₃₆ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₂ (ω₃₆ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₃₆ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₂ (ω₃₆ (fsuc fzero)) refl refl refl k))
go₃₆ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₁ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₃₆ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₂ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₃₆ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₁ (ω₃₆ (fsuc fzero)) refl refl refl k))
go₃₆ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₁ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₃₆ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₂ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₃₆ T₁ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₂ (ω₃₆ fzero) refl refl refl k))
go₃₆ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₁ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₃₆ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₂ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₃₆ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₂ (ω₃₆ (fsuc (fsuc fzero))) refl refl refl k))
go₃₆ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₁ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₃₆ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₂ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₃₆ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₁ (ω₃₆ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₃₆ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₁ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₃₆ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₂ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₃₆ T₂ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₁ (ω₃₆ fzero) refl refl refl k))
go₃₆ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₁ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₃₆ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₂ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₃₆ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₂ (ω₃₆ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₃₆ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₁ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₃₆ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₂ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₃₆ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₁ (ω₃₆ (fsuc (fsuc fzero))) refl refl refl k))
go₃₆ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₁ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₃₆ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₂ (ω₃₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))

cov₃₆ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₃₆ i k))))
cov₃₆ a (k , hk) = go₃₆ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200220002（无转置）
L₃₆ₚ0 : Mat₃
L₃₆ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₆ₚ0 : Mat₃
R₃₆ₚ0 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₆ₚ0 : Mat₃
L̂₃₆ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₆ₚ0 : Mat₃
R̂₃₆ₚ0 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₆ₚ0 : Fin 2 → Mat₃
C₃₆ₚ0 k = (mm₃ L₃₆ₚ0 (mm₃ (B₇ k) R₃₆ₚ0))
A₃₆ₚ0 : Fin 2 → Fin 3 → Trit
A₃₆ₚ0 fzero = vec₃ T₀ T₂ T₁
A₃₆ₚ0 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₃₆ₚ0 : ∀ k i j → sumFin (λ l → (A₃₆ₚ0 k l) ⊗ (B₃₆ l i j)) ≡ (C₃₆ₚ0 k i j)
eqA₃₆ₚ0 fzero fzero fzero = refl
eqA₃₆ₚ0 fzero fzero (fsuc fzero) = refl
eqA₃₆ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ0 fzero (fsuc fzero) fzero = refl
eqA₃₆ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ0 (fsuc fzero) fzero fzero = refl
eqA₃₆ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₆ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₆ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₃₆ₚ0 (C₃₆ₚ0 k)) R̂₃₆ₚ0) i j ≡ (B₇ k i j)
eqB₃₆ₚ0 fzero fzero fzero = refl
eqB₃₆ₚ0 fzero fzero (fsuc fzero) = refl
eqB₃₆ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ0 fzero (fsuc fzero) fzero = refl
eqB₃₆ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ0 (fsuc fzero) fzero fzero = refl
eqB₃₆ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₆ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₆ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₆ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₚ0 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₚ0 {r} ρ = V₇-bound r (transport-mat C₃₆ₚ0 L̂₃₆ₚ0 R̂₃₆ₚ0 B₇ eqB₃₆ₚ0 (to-basis C₃₆ₚ0 (leaf-coef B₃₆ A₃₆ₚ0 C₃₆ₚ0 eqA₃₆ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 1263 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₆ₚ0 : Fin 1 → Fin 13
Sel₃₆ₚ0 fzero = fzero
o₃₆ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₆ₚ0 q ≡ i)) → sumFin (λ k → (A₃₆ₚ0 c k) ⊗ (ω₃₆ i k)) ≡ T₀
o₃₆ₚ0 fzero .(Sel₃₆ₚ0 fzero) (fzero , refl) = refl
o₃₆ₚ0 (fsuc fzero) .(Sel₃₆ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₆ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₆ₚ0 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc j) p b
lf₃₆ₚ0 pos pos-inj s pick h =
  leaf′ A₃₆ₚ0 pos pos-inj (λ q → Sel₃₆ₚ0 (s q)) pick (λ c q → o₃₆ₚ0 c (Sel₃₆ₚ0 (s q)) (s q , refl)) 9 hyp₃₆ₚ0 h

--   块 1: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100001010, q_t = 100000000, s_r = 020022200（有转置）
L₃₆ₚ1 : Mat₃
L₃₆ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₃₆ₚ1 : Mat₃
R₃₆ₚ1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₃₆ₚ1 : Mat₃
L̂₃₆ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₃₆ₚ1 : Mat₃
R̂₃₆ₚ1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₃₆ₚ1 : Fin 2 → Mat₃
C₃₆ₚ1 k = (tr₃ (mm₃ L₃₆ₚ1 (mm₃ (B₇ k) R₃₆ₚ1)))
A₃₆ₚ1 : Fin 2 → Fin 3 → Trit
A₃₆ₚ1 fzero = vec₃ T₂ T₀ T₁
A₃₆ₚ1 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₃₆ₚ1 : ∀ k i j → sumFin (λ l → (A₃₆ₚ1 k l) ⊗ (B₃₆ l i j)) ≡ (C₃₆ₚ1 k i j)
eqA₃₆ₚ1 fzero fzero fzero = refl
eqA₃₆ₚ1 fzero fzero (fsuc fzero) = refl
eqA₃₆ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ1 fzero (fsuc fzero) fzero = refl
eqA₃₆ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ1 (fsuc fzero) fzero fzero = refl
eqA₃₆ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₆ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₆ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₃₆ₚ1 (tr₃ (C₃₆ₚ1 k))) R̂₃₆ₚ1) i j ≡ (B₇ k i j)
eqB₃₆ₚ1 fzero fzero fzero = refl
eqB₃₆ₚ1 fzero fzero (fsuc fzero) = refl
eqB₃₆ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ1 fzero (fsuc fzero) fzero = refl
eqB₃₆ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ1 (fsuc fzero) fzero fzero = refl
eqB₃₆ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₆ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₆ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₆ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₚ1 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₚ1 {r} ρ = V₇-bound r (transport-matᵀ C₃₆ₚ1 L̂₃₆ₚ1 R̂₃₆ₚ1 B₇ eqB₃₆ₚ1 (to-basis C₃₆ₚ1 (leaf-coef B₃₆ A₃₆ₚ1 C₃₆ₚ1 eqA₃₆ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 421 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₆ₚ1 : Fin 1 → Fin 13
Sel₃₆ₚ1 fzero = (fsuc fzero)
o₃₆ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₆ₚ1 q ≡ i)) → sumFin (λ k → (A₃₆ₚ1 c k) ⊗ (ω₃₆ i k)) ≡ T₀
o₃₆ₚ1 fzero .(Sel₃₆ₚ1 fzero) (fzero , refl) = refl
o₃₆ₚ1 (fsuc fzero) .(Sel₃₆ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₆ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₆ₚ1 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc j) p b
lf₃₆ₚ1 pos pos-inj s pick h =
  leaf′ A₃₆ₚ1 pos pos-inj (λ q → Sel₃₆ₚ1 (s q)) pick (λ c q → o₃₆ₚ1 c (Sel₃₆ₚ1 (s q)) (s q , refl)) 9 hyp₃₆ₚ1 h

--   块 2: 目标轨道 11（backtracking, 界 10）, 见证 q_l = 100210001, q_t = 000000000, s_r = 100002212（无转置）
L₃₆ₚ2 : Mat₃
L₃₆ₚ2 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₆ₚ2 : Mat₃
R₃₆ₚ2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₃₆ₚ2 : Mat₃
L̂₃₆ₚ2 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₆ₚ2 : Mat₃
R̂₃₆ₚ2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₆ₚ2 : Fin 2 → Mat₃
C₃₆ₚ2 k = (mm₃ L₃₆ₚ2 (mm₃ (B₁₁ k) R₃₆ₚ2))
A₃₆ₚ2 : Fin 2 → Fin 3 → Trit
A₃₆ₚ2 fzero = vec₃ T₂ T₁ T₁
A₃₆ₚ2 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₃₆ₚ2 : ∀ k i j → sumFin (λ l → (A₃₆ₚ2 k l) ⊗ (B₃₆ l i j)) ≡ (C₃₆ₚ2 k i j)
eqA₃₆ₚ2 fzero fzero fzero = refl
eqA₃₆ₚ2 fzero fzero (fsuc fzero) = refl
eqA₃₆ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ2 fzero (fsuc fzero) fzero = refl
eqA₃₆ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ2 (fsuc fzero) fzero fzero = refl
eqA₃₆ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₆ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₆ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₃₆ₚ2 (C₃₆ₚ2 k)) R̂₃₆ₚ2) i j ≡ (B₁₁ k i j)
eqB₃₆ₚ2 fzero fzero fzero = refl
eqB₃₆ₚ2 fzero fzero (fsuc fzero) = refl
eqB₃₆ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ2 fzero (fsuc fzero) fzero = refl
eqB₃₆ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ2 (fsuc fzero) fzero fzero = refl
eqB₃₆ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₆ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₆ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₆ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₚ2 c k) ⊗ (T₃₆ k y z))) r → 10 ≤ r
hyp₃₆ₚ2 {r} ρ = V₁₁-bound r (transport-mat C₃₆ₚ2 L̂₃₆ₚ2 R̂₃₆ₚ2 B₁₁ eqB₃₆ₚ2 (to-basis C₃₆ₚ2 (leaf-coef B₃₆ A₃₆ₚ2 C₃₆ₚ2 eqA₃₆ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 95 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₆ₚ2 : Fin 1 → Fin 13
Sel₃₆ₚ2 fzero = (fsuc (fsuc fzero))
o₃₆ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₆ₚ2 q ≡ i)) → sumFin (λ k → (A₃₆ₚ2 c k) ⊗ (ω₃₆ i k)) ≡ T₀
o₃₆ₚ2 fzero .(Sel₃₆ₚ2 fzero) (fzero , refl) = refl
o₃₆ₚ2 (fsuc fzero) .(Sel₃₆ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₆ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₆ₚ2 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc j) p b
lf₃₆ₚ2 pos pos-inj s pick h =
  leaf′ A₃₆ₚ2 pos pos-inj (λ q → Sel₃₆ₚ2 (s q)) pick (λ c q → o₃₆ₚ2 c (Sel₃₆ₚ2 (s q)) (s q , refl)) 10 hyp₃₆ₚ2 h

--   块 3: 目标轨道 11（backtracking, 界 10）, 见证 q_l = 100110001, q_t = 000000000, s_r = 200001222（无转置）
L₃₆ₚ3 : Mat₃
L₃₆ₚ3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₆ₚ3 : Mat₃
R₃₆ₚ3 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₃₆ₚ3 : Mat₃
L̂₃₆ₚ3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₆ₚ3 : Mat₃
R̂₃₆ₚ3 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₆ₚ3 : Fin 2 → Mat₃
C₃₆ₚ3 k = (mm₃ L₃₆ₚ3 (mm₃ (B₁₁ k) R₃₆ₚ3))
A₃₆ₚ3 : Fin 2 → Fin 3 → Trit
A₃₆ₚ3 fzero = vec₃ T₂ T₂ T₁
A₃₆ₚ3 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₃₆ₚ3 : ∀ k i j → sumFin (λ l → (A₃₆ₚ3 k l) ⊗ (B₃₆ l i j)) ≡ (C₃₆ₚ3 k i j)
eqA₃₆ₚ3 fzero fzero fzero = refl
eqA₃₆ₚ3 fzero fzero (fsuc fzero) = refl
eqA₃₆ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ3 fzero (fsuc fzero) fzero = refl
eqA₃₆ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ3 (fsuc fzero) fzero fzero = refl
eqA₃₆ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₆ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₆ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₃₆ₚ3 (C₃₆ₚ3 k)) R̂₃₆ₚ3) i j ≡ (B₁₁ k i j)
eqB₃₆ₚ3 fzero fzero fzero = refl
eqB₃₆ₚ3 fzero fzero (fsuc fzero) = refl
eqB₃₆ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ3 fzero (fsuc fzero) fzero = refl
eqB₃₆ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ3 (fsuc fzero) fzero fzero = refl
eqB₃₆ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₆ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₆ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₆ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₚ3 c k) ⊗ (T₃₆ k y z))) r → 10 ≤ r
hyp₃₆ₚ3 {r} ρ = V₁₁-bound r (transport-mat C₃₆ₚ3 L̂₃₆ₚ3 R̂₃₆ₚ3 B₁₁ eqB₃₆ₚ3 (to-basis C₃₆ₚ3 (leaf-coef B₃₆ A₃₆ₚ3 C₃₆ₚ3 eqA₃₆ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 61 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₆ₚ3 : Fin 1 → Fin 13
Sel₃₆ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₃₆ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₆ₚ3 q ≡ i)) → sumFin (λ k → (A₃₆ₚ3 c k) ⊗ (ω₃₆ i k)) ≡ T₀
o₃₆ₚ3 fzero .(Sel₃₆ₚ3 fzero) (fzero , refl) = refl
o₃₆ₚ3 (fsuc fzero) .(Sel₃₆ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₆ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₆ₚ3 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc j) p b
lf₃₆ₚ3 pos pos-inj s pick h =
  leaf′ A₃₆ₚ3 pos pos-inj (λ q → Sel₃₆ₚ3 (s q)) pick (λ c q → o₃₆ₚ3 c (Sel₃₆ₚ3 (s q)) (s q , refl)) 10 hyp₃₆ₚ3 h

--   块 4: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020002（无转置）
L₃₆ₚ4 : Mat₃
L₃₆ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₆ₚ4 : Mat₃
R₃₆ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₆ₚ4 : Mat₃
L̂₃₆ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₆ₚ4 : Mat₃
R̂₃₆ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₆ₚ4 : Fin 2 → Mat₃
C₃₆ₚ4 k = (mm₃ L₃₆ₚ4 (mm₃ (B₁₄ k) R₃₆ₚ4))
A₃₆ₚ4 : Fin 2 → Fin 3 → Trit
A₃₆ₚ4 fzero = vec₃ T₂ T₀ T₀
A₃₆ₚ4 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₃₆ₚ4 : ∀ k i j → sumFin (λ l → (A₃₆ₚ4 k l) ⊗ (B₃₆ l i j)) ≡ (C₃₆ₚ4 k i j)
eqA₃₆ₚ4 fzero fzero fzero = refl
eqA₃₆ₚ4 fzero fzero (fsuc fzero) = refl
eqA₃₆ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ4 fzero (fsuc fzero) fzero = refl
eqA₃₆ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ4 (fsuc fzero) fzero fzero = refl
eqA₃₆ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₆ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₆ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₃₆ₚ4 (C₃₆ₚ4 k)) R̂₃₆ₚ4) i j ≡ (B₁₄ k i j)
eqB₃₆ₚ4 fzero fzero fzero = refl
eqB₃₆ₚ4 fzero fzero (fsuc fzero) = refl
eqB₃₆ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ4 fzero (fsuc fzero) fzero = refl
eqB₃₆ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ4 (fsuc fzero) fzero fzero = refl
eqB₃₆ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₆ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₆ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₆ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₚ4 c k) ⊗ (T₃₆ k y z))) r → 10 ≤ r
hyp₃₆ₚ4 {r} ρ = V₁₄-bound r (transport-mat C₃₆ₚ4 L̂₃₆ₚ4 R̂₃₆ₚ4 B₁₄ eqB₃₆ₚ4 (to-basis C₃₆ₚ4 (leaf-coef B₃₆ A₃₆ₚ4 C₃₆ₚ4 eqA₃₆ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 104 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₆ₚ4 : Fin 1 → Fin 13
Sel₃₆ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₃₆ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₆ₚ4 q ≡ i)) → sumFin (λ k → (A₃₆ₚ4 c k) ⊗ (ω₃₆ i k)) ≡ T₀
o₃₆ₚ4 fzero .(Sel₃₆ₚ4 fzero) (fzero , refl) = refl
o₃₆ₚ4 (fsuc fzero) .(Sel₃₆ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₆ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₆ₚ4 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc j) p b
lf₃₆ₚ4 pos pos-inj s pick h =
  leaf′ A₃₆ₚ4 pos pos-inj (λ q → Sel₃₆ₚ4 (s q)) pick (λ c q → o₃₆ₚ4 c (Sel₃₆ₚ4 (s q)) (s q , refl)) 10 hyp₃₆ₚ4 h

--   块 5: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100011001, q_t = 000000000, s_r = 200020102（无转置）
L₃₆ₚ5 : Mat₃
L₃₆ₚ5 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₆ₚ5 : Mat₃
R₃₆ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₆ₚ5 : Mat₃
L̂₃₆ₚ5 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₆ₚ5 : Mat₃
R̂₃₆ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₆ₚ5 : Fin 2 → Mat₃
C₃₆ₚ5 k = (mm₃ L₃₆ₚ5 (mm₃ (B₁₄ k) R₃₆ₚ5))
A₃₆ₚ5 : Fin 2 → Fin 3 → Trit
A₃₆ₚ5 fzero = vec₃ T₂ T₀ T₂
A₃₆ₚ5 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₃₆ₚ5 : ∀ k i j → sumFin (λ l → (A₃₆ₚ5 k l) ⊗ (B₃₆ l i j)) ≡ (C₃₆ₚ5 k i j)
eqA₃₆ₚ5 fzero fzero fzero = refl
eqA₃₆ₚ5 fzero fzero (fsuc fzero) = refl
eqA₃₆ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ5 fzero (fsuc fzero) fzero = refl
eqA₃₆ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ5 (fsuc fzero) fzero fzero = refl
eqA₃₆ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₆ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₆ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₃₆ₚ5 (C₃₆ₚ5 k)) R̂₃₆ₚ5) i j ≡ (B₁₄ k i j)
eqB₃₆ₚ5 fzero fzero fzero = refl
eqB₃₆ₚ5 fzero fzero (fsuc fzero) = refl
eqB₃₆ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ5 fzero (fsuc fzero) fzero = refl
eqB₃₆ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ5 (fsuc fzero) fzero fzero = refl
eqB₃₆ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₆ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₆ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₆ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₚ5 c k) ⊗ (T₃₆ k y z))) r → 10 ≤ r
hyp₃₆ₚ5 {r} ρ = V₁₄-bound r (transport-mat C₃₆ₚ5 L̂₃₆ₚ5 R̂₃₆ₚ5 B₁₄ eqB₃₆ₚ5 (to-basis C₃₆ₚ5 (leaf-coef B₃₆ A₃₆ₚ5 C₃₆ₚ5 eqA₃₆ₚ5 ρ)))

--   这一块的叶子用到的候选编号（升序）[5], 叶子 61 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₆ₚ5 : Fin 1 → Fin 13
Sel₃₆ₚ5 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
o₃₆ₚ5 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₆ₚ5 q ≡ i)) → sumFin (λ k → (A₃₆ₚ5 c k) ⊗ (ω₃₆ i k)) ≡ T₀
o₃₆ₚ5 fzero .(Sel₃₆ₚ5 fzero) (fzero , refl) = refl
o₃₆ₚ5 (fsuc fzero) .(Sel₃₆ₚ5 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₆ₚ5 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₆ₚ5 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc j) p b
lf₃₆ₚ5 pos pos-inj s pick h =
  leaf′ A₃₆ₚ5 pos pos-inj (λ q → Sel₃₆ₚ5 (s q)) pick (λ c q → o₃₆ₚ5 c (Sel₃₆ₚ5 (s q)) (s q , refl)) 10 hyp₃₆ₚ5 h

--   块 6: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100021001, q_t = 000000000, s_r = 100010202（无转置）
L₃₆ₚ6 : Mat₃
L₃₆ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₆ₚ6 : Mat₃
R₃₆ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₆ₚ6 : Mat₃
L̂₃₆ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₆ₚ6 : Mat₃
R̂₃₆ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₆ₚ6 : Fin 2 → Mat₃
C₃₆ₚ6 k = (mm₃ L₃₆ₚ6 (mm₃ (B₁₄ k) R₃₆ₚ6))
A₃₆ₚ6 : Fin 2 → Fin 3 → Trit
A₃₆ₚ6 fzero = vec₃ T₂ T₀ T₁
A₃₆ₚ6 (fsuc fzero) = vec₃ T₀ T₁ T₀
eqA₃₆ₚ6 : ∀ k i j → sumFin (λ l → (A₃₆ₚ6 k l) ⊗ (B₃₆ l i j)) ≡ (C₃₆ₚ6 k i j)
eqA₃₆ₚ6 fzero fzero fzero = refl
eqA₃₆ₚ6 fzero fzero (fsuc fzero) = refl
eqA₃₆ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ6 fzero (fsuc fzero) fzero = refl
eqA₃₆ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ6 (fsuc fzero) fzero fzero = refl
eqA₃₆ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₆ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₆ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₃₆ₚ6 (C₃₆ₚ6 k)) R̂₃₆ₚ6) i j ≡ (B₁₄ k i j)
eqB₃₆ₚ6 fzero fzero fzero = refl
eqB₃₆ₚ6 fzero fzero (fsuc fzero) = refl
eqB₃₆ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ6 fzero (fsuc fzero) fzero = refl
eqB₃₆ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ6 (fsuc fzero) fzero fzero = refl
eqB₃₆ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₆ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₆ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₆ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₚ6 c k) ⊗ (T₃₆ k y z))) r → 10 ≤ r
hyp₃₆ₚ6 {r} ρ = V₁₄-bound r (transport-mat C₃₆ₚ6 L̂₃₆ₚ6 R̂₃₆ₚ6 B₁₄ eqB₃₆ₚ6 (to-basis C₃₆ₚ6 (leaf-coef B₃₆ A₃₆ₚ6 C₃₆ₚ6 eqA₃₆ₚ6 ρ)))

--   这一块的叶子用到的候选编号（升序）[6], 叶子 36 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₆ₚ6 : Fin 1 → Fin 13
Sel₃₆ₚ6 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
o₃₆ₚ6 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₆ₚ6 q ≡ i)) → sumFin (λ k → (A₃₆ₚ6 c k) ⊗ (ω₃₆ i k)) ≡ T₀
o₃₆ₚ6 fzero .(Sel₃₆ₚ6 fzero) (fzero , refl) = refl
o₃₆ₚ6 (fsuc fzero) .(Sel₃₆ₚ6 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₆ₚ6 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₆ₚ6 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc j) p b
lf₃₆ₚ6 pos pos-inj s pick h =
  leaf′ A₃₆ₚ6 pos pos-inj (λ q → Sel₃₆ₚ6 (s q)) pick (λ c q → o₃₆ₚ6 c (Sel₃₆ₚ6 (s q)) (s q , refl)) 10 hyp₃₆ₚ6 h

--   块 7: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200120002（无转置）
L₃₆ₚ7 : Mat₃
L₃₆ₚ7 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₆ₚ7 : Mat₃
R₃₆ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₆ₚ7 : Mat₃
L̂₃₆ₚ7 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₆ₚ7 : Mat₃
R̂₃₆ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₆ₚ7 : Fin 2 → Mat₃
C₃₆ₚ7 k = (mm₃ L₃₆ₚ7 (mm₃ (B₁₄ k) R₃₆ₚ7))
A₃₆ₚ7 : Fin 2 → Fin 3 → Trit
A₃₆ₚ7 fzero = vec₃ T₂ T₀ T₀
A₃₆ₚ7 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₃₆ₚ7 : ∀ k i j → sumFin (λ l → (A₃₆ₚ7 k l) ⊗ (B₃₆ l i j)) ≡ (C₃₆ₚ7 k i j)
eqA₃₆ₚ7 fzero fzero fzero = refl
eqA₃₆ₚ7 fzero fzero (fsuc fzero) = refl
eqA₃₆ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ7 fzero (fsuc fzero) fzero = refl
eqA₃₆ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ7 (fsuc fzero) fzero fzero = refl
eqA₃₆ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₆ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₆ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₃₆ₚ7 (C₃₆ₚ7 k)) R̂₃₆ₚ7) i j ≡ (B₁₄ k i j)
eqB₃₆ₚ7 fzero fzero fzero = refl
eqB₃₆ₚ7 fzero fzero (fsuc fzero) = refl
eqB₃₆ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ7 fzero (fsuc fzero) fzero = refl
eqB₃₆ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ7 (fsuc fzero) fzero fzero = refl
eqB₃₆ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₆ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₆ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₆ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₚ7 c k) ⊗ (T₃₆ k y z))) r → 10 ≤ r
hyp₃₆ₚ7 {r} ρ = V₁₄-bound r (transport-mat C₃₆ₚ7 L̂₃₆ₚ7 R̂₃₆ₚ7 B₁₄ eqB₃₆ₚ7 (to-basis C₃₆ₚ7 (leaf-coef B₃₆ A₃₆ₚ7 C₃₆ₚ7 eqA₃₆ₚ7 ρ)))

--   这一块的叶子用到的候选编号（升序）[7], 叶子 32 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₆ₚ7 : Fin 1 → Fin 13
Sel₃₆ₚ7 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
o₃₆ₚ7 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₆ₚ7 q ≡ i)) → sumFin (λ k → (A₃₆ₚ7 c k) ⊗ (ω₃₆ i k)) ≡ T₀
o₃₆ₚ7 fzero .(Sel₃₆ₚ7 fzero) (fzero , refl) = refl
o₃₆ₚ7 (fsuc fzero) .(Sel₃₆ₚ7 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₆ₚ7 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₆ₚ7 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc j) p b
lf₃₆ₚ7 pos pos-inj s pick h =
  leaf′ A₃₆ₚ7 pos pos-inj (λ q → Sel₃₆ₚ7 (s q)) pick (λ c q → o₃₆ₚ7 c (Sel₃₆ₚ7 (s q)) (s q , refl)) 10 hyp₃₆ₚ7 h

--   块 8: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100011001, q_t = 000000000, s_r = 200120102（无转置）
L₃₆ₚ8 : Mat₃
L₃₆ₚ8 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₆ₚ8 : Mat₃
R₃₆ₚ8 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₆ₚ8 : Mat₃
L̂₃₆ₚ8 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₆ₚ8 : Mat₃
R̂₃₆ₚ8 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₆ₚ8 : Fin 2 → Mat₃
C₃₆ₚ8 k = (mm₃ L₃₆ₚ8 (mm₃ (B₁₄ k) R₃₆ₚ8))
A₃₆ₚ8 : Fin 2 → Fin 3 → Trit
A₃₆ₚ8 fzero = vec₃ T₂ T₀ T₂
A₃₆ₚ8 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₃₆ₚ8 : ∀ k i j → sumFin (λ l → (A₃₆ₚ8 k l) ⊗ (B₃₆ l i j)) ≡ (C₃₆ₚ8 k i j)
eqA₃₆ₚ8 fzero fzero fzero = refl
eqA₃₆ₚ8 fzero fzero (fsuc fzero) = refl
eqA₃₆ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ8 fzero (fsuc fzero) fzero = refl
eqA₃₆ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ8 (fsuc fzero) fzero fzero = refl
eqA₃₆ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₆ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₆ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₃₆ₚ8 (C₃₆ₚ8 k)) R̂₃₆ₚ8) i j ≡ (B₁₄ k i j)
eqB₃₆ₚ8 fzero fzero fzero = refl
eqB₃₆ₚ8 fzero fzero (fsuc fzero) = refl
eqB₃₆ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ8 fzero (fsuc fzero) fzero = refl
eqB₃₆ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ8 (fsuc fzero) fzero fzero = refl
eqB₃₆ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₆ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₆ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₆ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₚ8 c k) ⊗ (T₃₆ k y z))) r → 10 ≤ r
hyp₃₆ₚ8 {r} ρ = V₁₄-bound r (transport-mat C₃₆ₚ8 L̂₃₆ₚ8 R̂₃₆ₚ8 B₁₄ eqB₃₆ₚ8 (to-basis C₃₆ₚ8 (leaf-coef B₃₆ A₃₆ₚ8 C₃₆ₚ8 eqA₃₆ₚ8 ρ)))

--   这一块的叶子用到的候选编号（升序）[8], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₆ₚ8 : Fin 1 → Fin 13
Sel₃₆ₚ8 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
o₃₆ₚ8 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₆ₚ8 q ≡ i)) → sumFin (λ k → (A₃₆ₚ8 c k) ⊗ (ω₃₆ i k)) ≡ T₀
o₃₆ₚ8 fzero .(Sel₃₆ₚ8 fzero) (fzero , refl) = refl
o₃₆ₚ8 (fsuc fzero) .(Sel₃₆ₚ8 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₆ₚ8 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₆ₚ8 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc j) p b
lf₃₆ₚ8 pos pos-inj s pick h =
  leaf′ A₃₆ₚ8 pos pos-inj (λ q → Sel₃₆ₚ8 (s q)) pick (λ c q → o₃₆ₚ8 c (Sel₃₆ₚ8 (s q)) (s q , refl)) 10 hyp₃₆ₚ8 h

--   块 9: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100021001, q_t = 000000000, s_r = 100210202（无转置）
L₃₆ₚ9 : Mat₃
L₃₆ₚ9 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₆ₚ9 : Mat₃
R₃₆ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₆ₚ9 : Mat₃
L̂₃₆ₚ9 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₆ₚ9 : Mat₃
R̂₃₆ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₆ₚ9 : Fin 2 → Mat₃
C₃₆ₚ9 k = (mm₃ L₃₆ₚ9 (mm₃ (B₁₄ k) R₃₆ₚ9))
A₃₆ₚ9 : Fin 2 → Fin 3 → Trit
A₃₆ₚ9 fzero = vec₃ T₂ T₀ T₁
A₃₆ₚ9 (fsuc fzero) = vec₃ T₀ T₁ T₁
eqA₃₆ₚ9 : ∀ k i j → sumFin (λ l → (A₃₆ₚ9 k l) ⊗ (B₃₆ l i j)) ≡ (C₃₆ₚ9 k i j)
eqA₃₆ₚ9 fzero fzero fzero = refl
eqA₃₆ₚ9 fzero fzero (fsuc fzero) = refl
eqA₃₆ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ9 fzero (fsuc fzero) fzero = refl
eqA₃₆ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ9 (fsuc fzero) fzero fzero = refl
eqA₃₆ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₆ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₆ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₃₆ₚ9 (C₃₆ₚ9 k)) R̂₃₆ₚ9) i j ≡ (B₁₄ k i j)
eqB₃₆ₚ9 fzero fzero fzero = refl
eqB₃₆ₚ9 fzero fzero (fsuc fzero) = refl
eqB₃₆ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ9 fzero (fsuc fzero) fzero = refl
eqB₃₆ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ9 (fsuc fzero) fzero fzero = refl
eqB₃₆ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₆ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₆ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₆ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₚ9 c k) ⊗ (T₃₆ k y z))) r → 10 ≤ r
hyp₃₆ₚ9 {r} ρ = V₁₄-bound r (transport-mat C₃₆ₚ9 L̂₃₆ₚ9 R̂₃₆ₚ9 B₁₄ eqB₃₆ₚ9 (to-basis C₃₆ₚ9 (leaf-coef B₃₆ A₃₆ₚ9 C₃₆ₚ9 eqA₃₆ₚ9 ρ)))

--   这一块的叶子用到的候选编号（升序）[9], 叶子 8 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₆ₚ9 : Fin 1 → Fin 13
Sel₃₆ₚ9 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
o₃₆ₚ9 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₆ₚ9 q ≡ i)) → sumFin (λ k → (A₃₆ₚ9 c k) ⊗ (ω₃₆ i k)) ≡ T₀
o₃₆ₚ9 fzero .(Sel₃₆ₚ9 fzero) (fzero , refl) = refl
o₃₆ₚ9 (fsuc fzero) .(Sel₃₆ₚ9 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₆ₚ9 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₆ₚ9 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc j) p b
lf₃₆ₚ9 pos pos-inj s pick h =
  leaf′ A₃₆ₚ9 pos pos-inj (λ q → Sel₃₆ₚ9 (s q)) pick (λ c q → o₃₆ₚ9 c (Sel₃₆ₚ9 (s q)) (s q , refl)) 10 hyp₃₆ₚ9 h

--   块 10: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200220002（无转置）
L₃₆ₚ10 : Mat₃
L₃₆ₚ10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₆ₚ10 : Mat₃
R₃₆ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₆ₚ10 : Mat₃
L̂₃₆ₚ10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₆ₚ10 : Mat₃
R̂₃₆ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₆ₚ10 : Fin 2 → Mat₃
C₃₆ₚ10 k = (mm₃ L₃₆ₚ10 (mm₃ (B₁₄ k) R₃₆ₚ10))
A₃₆ₚ10 : Fin 2 → Fin 3 → Trit
A₃₆ₚ10 fzero = vec₃ T₂ T₀ T₀
A₃₆ₚ10 (fsuc fzero) = vec₃ T₀ T₂ T₁
eqA₃₆ₚ10 : ∀ k i j → sumFin (λ l → (A₃₆ₚ10 k l) ⊗ (B₃₆ l i j)) ≡ (C₃₆ₚ10 k i j)
eqA₃₆ₚ10 fzero fzero fzero = refl
eqA₃₆ₚ10 fzero fzero (fsuc fzero) = refl
eqA₃₆ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ10 fzero (fsuc fzero) fzero = refl
eqA₃₆ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ10 (fsuc fzero) fzero fzero = refl
eqA₃₆ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₆ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₆ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₃₆ₚ10 (C₃₆ₚ10 k)) R̂₃₆ₚ10) i j ≡ (B₁₄ k i j)
eqB₃₆ₚ10 fzero fzero fzero = refl
eqB₃₆ₚ10 fzero fzero (fsuc fzero) = refl
eqB₃₆ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ10 fzero (fsuc fzero) fzero = refl
eqB₃₆ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ10 (fsuc fzero) fzero fzero = refl
eqB₃₆ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₆ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₆ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₆ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₚ10 c k) ⊗ (T₃₆ k y z))) r → 10 ≤ r
hyp₃₆ₚ10 {r} ρ = V₁₄-bound r (transport-mat C₃₆ₚ10 L̂₃₆ₚ10 R̂₃₆ₚ10 B₁₄ eqB₃₆ₚ10 (to-basis C₃₆ₚ10 (leaf-coef B₃₆ A₃₆ₚ10 C₃₆ₚ10 eqA₃₆ₚ10 ρ)))


--   块 11: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100011001, q_t = 000000000, s_r = 200220102（无转置）
L₃₆ₚ11 : Mat₃
L₃₆ₚ11 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₆ₚ11 : Mat₃
R₃₆ₚ11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₆ₚ11 : Mat₃
L̂₃₆ₚ11 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₆ₚ11 : Mat₃
R̂₃₆ₚ11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₆ₚ11 : Fin 2 → Mat₃
C₃₆ₚ11 k = (mm₃ L₃₆ₚ11 (mm₃ (B₁₄ k) R₃₆ₚ11))
A₃₆ₚ11 : Fin 2 → Fin 3 → Trit
A₃₆ₚ11 fzero = vec₃ T₂ T₀ T₂
A₃₆ₚ11 (fsuc fzero) = vec₃ T₀ T₂ T₁
eqA₃₆ₚ11 : ∀ k i j → sumFin (λ l → (A₃₆ₚ11 k l) ⊗ (B₃₆ l i j)) ≡ (C₃₆ₚ11 k i j)
eqA₃₆ₚ11 fzero fzero fzero = refl
eqA₃₆ₚ11 fzero fzero (fsuc fzero) = refl
eqA₃₆ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ11 fzero (fsuc fzero) fzero = refl
eqA₃₆ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ11 (fsuc fzero) fzero fzero = refl
eqA₃₆ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₆ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₆ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₃₆ₚ11 (C₃₆ₚ11 k)) R̂₃₆ₚ11) i j ≡ (B₁₄ k i j)
eqB₃₆ₚ11 fzero fzero fzero = refl
eqB₃₆ₚ11 fzero fzero (fsuc fzero) = refl
eqB₃₆ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ11 fzero (fsuc fzero) fzero = refl
eqB₃₆ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ11 (fsuc fzero) fzero fzero = refl
eqB₃₆ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₆ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₆ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₆ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₚ11 c k) ⊗ (T₃₆ k y z))) r → 10 ≤ r
hyp₃₆ₚ11 {r} ρ = V₁₄-bound r (transport-mat C₃₆ₚ11 L̂₃₆ₚ11 R̂₃₆ₚ11 B₁₄ eqB₃₆ₚ11 (to-basis C₃₆ₚ11 (leaf-coef B₃₆ A₃₆ₚ11 C₃₆ₚ11 eqA₃₆ₚ11 ρ)))


--   块 12: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100021001, q_t = 000000000, s_r = 100110202（无转置）
L₃₆ₚ12 : Mat₃
L₃₆ₚ12 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₆ₚ12 : Mat₃
R₃₆ₚ12 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₆ₚ12 : Mat₃
L̂₃₆ₚ12 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₆ₚ12 : Mat₃
R̂₃₆ₚ12 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₆ₚ12 : Fin 2 → Mat₃
C₃₆ₚ12 k = (mm₃ L₃₆ₚ12 (mm₃ (B₁₄ k) R₃₆ₚ12))
A₃₆ₚ12 : Fin 2 → Fin 3 → Trit
A₃₆ₚ12 fzero = vec₃ T₂ T₀ T₁
A₃₆ₚ12 (fsuc fzero) = vec₃ T₀ T₁ T₂
eqA₃₆ₚ12 : ∀ k i j → sumFin (λ l → (A₃₆ₚ12 k l) ⊗ (B₃₆ l i j)) ≡ (C₃₆ₚ12 k i j)
eqA₃₆ₚ12 fzero fzero fzero = refl
eqA₃₆ₚ12 fzero fzero (fsuc fzero) = refl
eqA₃₆ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ12 fzero (fsuc fzero) fzero = refl
eqA₃₆ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ12 (fsuc fzero) fzero fzero = refl
eqA₃₆ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₆ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₆ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₆ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₆ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₆ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₆ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₃₆ₚ12 (C₃₆ₚ12 k)) R̂₃₆ₚ12) i j ≡ (B₁₄ k i j)
eqB₃₆ₚ12 fzero fzero fzero = refl
eqB₃₆ₚ12 fzero fzero (fsuc fzero) = refl
eqB₃₆ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ12 fzero (fsuc fzero) fzero = refl
eqB₃₆ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ12 (fsuc fzero) fzero fzero = refl
eqB₃₆ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₆ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₆ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₆ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₆ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₆ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₆ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₆ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₚ12 c k) ⊗ (T₃₆ k y z))) r → 10 ≤ r
hyp₃₆ₚ12 {r} ρ = V₁₄-bound r (transport-mat C₃₆ₚ12 L̂₃₆ₚ12 R̂₃₆ₚ12 B₁₄ eqB₃₆ₚ12 (to-basis C₃₆ₚ12 (leaf-coef B₃₆ A₃₆ₚ12 C₃₆ₚ12 eqA₃₆ₚ12 ρ)))


