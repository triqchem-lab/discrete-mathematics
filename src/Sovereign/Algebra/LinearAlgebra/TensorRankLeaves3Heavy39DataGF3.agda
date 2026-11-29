{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy39DataGF3
-- M55 重条目分册 39 的共享数据: 基、候选、覆盖表、平面块（搬运的四个矩阵与两条矩阵等式、正交性表与叶子构造器、引理 hyp）。
-- 做法见 TensorRankLeaves3TreeGF3（M55, 轻条目）; 生成器也是同一个。这里没有叶子的定义, 也没有树:
-- 树在 TensorRankLeaves3Heavy39Part<k>GF3 的几个模块里（每片叶子的定义跟着它的子树走）,
-- 主模块 TensorRankLeaves3Heavy39GF3 把它们接起来并给出 V₃₉-bound。拆开的理由是编译的峰值内存（PROVEN §三十九）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy39DataGF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₉; V₉-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₂; V₁₂-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₃; V₁₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)


--------------------------------------------------------------------------------
-- §1 轨道 39: 002010000; 000000100; 000002010, 界 12
--------------------------------------------------------------------------------

B₃₉ : Fin 3 → Mat₃
B₃₉ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₃₉ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))
B₃₉ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

T₃₉ : Fin 3 → Pos 3 → Out 3 → Trit
T₃₉ = ix B₃₉

-- 十三条候选限制到 V 上的泛函
ω₃₉ : Fin 13 → Fin 3 → Trit
ω₃₉ fzero = vec₃ T₂ T₀ T₀
ω₃₉ (fsuc fzero) = vec₃ T₀ T₀ T₂
ω₃₉ (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₂
ω₃₉ (fsuc (fsuc (fsuc fzero))) = vec₃ T₁ T₀ T₂
ω₃₉ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₀ T₁ T₀
ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₂ T₁ T₀
ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₁ T₁ T₀
ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₀ T₁ T₂
ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₂ T₁ T₂
ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₁ T₁ T₂
ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₀ T₁ T₁
ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₂ T₁ T₁
ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₁ T₁ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₃₉ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₃₉ i k))))
go₃₉ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₃₉ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₂ (ω₃₉ (fsuc fzero)) refl refl refl k))
go₃₉ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₁ (ω₃₉ (fsuc fzero)) refl refl refl k))
go₃₉ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₁ (ω₃₉ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₃₉ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₁ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₃₉ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₁ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₃₉ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₂ (ω₃₉ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₃₉ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₂ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₃₉ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₂ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₃₉ T₁ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₂ (ω₃₉ fzero) refl refl refl k))
go₃₉ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₂ (ω₃₉ (fsuc (fsuc fzero))) refl refl refl k))
go₃₉ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₁ (ω₃₉ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₃₉ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₁ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₃₉ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₁ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₃₉ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₁ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₃₉ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₂ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₃₉ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₂ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₃₉ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₂ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₃₉ T₂ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₁ (ω₃₉ fzero) refl refl refl k))
go₃₉ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₂ (ω₃₉ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₃₉ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₁ (ω₃₉ (fsuc (fsuc fzero))) refl refl refl k))
go₃₉ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₁ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₃₉ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₁ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₃₉ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₁ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₃₉ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₂ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₃₉ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₂ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₃₉ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₂ (ω₃₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))

cov₃₉ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₃₉ i k))))
cov₃₉ a (k , hk) = go₃₉ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 020220002（无转置）
L₃₉ₚ0 : Mat₃
L₃₉ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₉ₚ0 : Mat₃
R₃₉ₚ0 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₉ₚ0 : Mat₃
L̂₃₉ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₉ₚ0 : Mat₃
R̂₃₉ₚ0 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₉ₚ0 : Fin 2 → Mat₃
C₃₉ₚ0 k = (mm₃ L₃₉ₚ0 (mm₃ (B₇ k) R₃₉ₚ0))
A₃₉ₚ0 : Fin 2 → Fin 3 → Trit
A₃₉ₚ0 fzero = vec₃ T₀ T₁ T₂
A₃₉ₚ0 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₃₉ₚ0 : ∀ k i j → sumFin (λ l → (A₃₉ₚ0 k l) ⊗ (B₃₉ l i j)) ≡ (C₃₉ₚ0 k i j)
eqA₃₉ₚ0 fzero fzero fzero = refl
eqA₃₉ₚ0 fzero fzero (fsuc fzero) = refl
eqA₃₉ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ0 fzero (fsuc fzero) fzero = refl
eqA₃₉ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ0 (fsuc fzero) fzero fzero = refl
eqA₃₉ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₉ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₉ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₃₉ₚ0 (C₃₉ₚ0 k)) R̂₃₉ₚ0) i j ≡ (B₇ k i j)
eqB₃₉ₚ0 fzero fzero fzero = refl
eqB₃₉ₚ0 fzero fzero (fsuc fzero) = refl
eqB₃₉ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ0 fzero (fsuc fzero) fzero = refl
eqB₃₉ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ0 (fsuc fzero) fzero fzero = refl
eqB₃₉ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₉ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₉ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₉ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₚ0 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₚ0 {r} ρ = V₇-bound r (transport-mat C₃₉ₚ0 L̂₃₉ₚ0 R̂₃₉ₚ0 B₇ eqB₃₉ₚ0 (to-basis C₃₉ₚ0 (leaf-coef B₃₉ A₃₉ₚ0 C₃₉ₚ0 eqA₃₉ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 948 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₉ₚ0 : Fin 1 → Fin 13
Sel₃₉ₚ0 fzero = fzero
o₃₉ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₉ₚ0 q ≡ i)) → sumFin (λ k → (A₃₉ₚ0 c k) ⊗ (ω₃₉ i k)) ≡ T₀
o₃₉ₚ0 fzero .(Sel₃₉ₚ0 fzero) (fzero , refl) = refl
o₃₉ₚ0 (fsuc fzero) .(Sel₃₉ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₉ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₉ₚ0 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc j) p b
lf₃₉ₚ0 pos pos-inj s pick h =
  leaf′ A₃₉ₚ0 pos pos-inj (λ q → Sel₃₉ₚ0 (s q)) pick (λ c q → o₃₉ₚ0 c (Sel₃₉ₚ0 (s q)) (s q , refl)) 9 hyp₃₉ₚ0 h

--   块 1: 目标轨道 12（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020002（无转置）
L₃₉ₚ1 : Mat₃
L₃₉ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₉ₚ1 : Mat₃
R₃₉ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₉ₚ1 : Mat₃
L̂₃₉ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₉ₚ1 : Mat₃
R̂₃₉ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₉ₚ1 : Fin 2 → Mat₃
C₃₉ₚ1 k = (mm₃ L₃₉ₚ1 (mm₃ (B₁₂ k) R₃₉ₚ1))
A₃₉ₚ1 : Fin 2 → Fin 3 → Trit
A₃₉ₚ1 fzero = vec₃ T₂ T₀ T₀
A₃₉ₚ1 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₃₉ₚ1 : ∀ k i j → sumFin (λ l → (A₃₉ₚ1 k l) ⊗ (B₃₉ l i j)) ≡ (C₃₉ₚ1 k i j)
eqA₃₉ₚ1 fzero fzero fzero = refl
eqA₃₉ₚ1 fzero fzero (fsuc fzero) = refl
eqA₃₉ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ1 fzero (fsuc fzero) fzero = refl
eqA₃₉ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ1 (fsuc fzero) fzero fzero = refl
eqA₃₉ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₉ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₉ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₃₉ₚ1 (C₃₉ₚ1 k)) R̂₃₉ₚ1) i j ≡ (B₁₂ k i j)
eqB₃₉ₚ1 fzero fzero fzero = refl
eqB₃₉ₚ1 fzero fzero (fsuc fzero) = refl
eqB₃₉ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ1 fzero (fsuc fzero) fzero = refl
eqB₃₉ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ1 (fsuc fzero) fzero fzero = refl
eqB₃₉ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₉ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₉ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₉ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₚ1 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₚ1 {r} ρ = V₁₂-bound r (transport-mat C₃₉ₚ1 L̂₃₉ₚ1 R̂₃₉ₚ1 B₁₂ eqB₃₉ₚ1 (to-basis C₃₉ₚ1 (leaf-coef B₃₉ A₃₉ₚ1 C₃₉ₚ1 eqA₃₉ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 59 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₉ₚ1 : Fin 1 → Fin 13
Sel₃₉ₚ1 fzero = (fsuc fzero)
o₃₉ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₉ₚ1 q ≡ i)) → sumFin (λ k → (A₃₉ₚ1 c k) ⊗ (ω₃₉ i k)) ≡ T₀
o₃₉ₚ1 fzero .(Sel₃₉ₚ1 fzero) (fzero , refl) = refl
o₃₉ₚ1 (fsuc fzero) .(Sel₃₉ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₉ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₉ₚ1 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc j) p b
lf₃₉ₚ1 pos pos-inj s pick h =
  leaf′ A₃₉ₚ1 pos pos-inj (λ q → Sel₃₉ₚ1 (s q)) pick (λ c q → o₃₉ₚ1 c (Sel₃₉ₚ1 (s q)) (s q , refl)) 9 hyp₃₉ₚ1 h

--   块 2: 目标轨道 12（flatten, 界 9）, 见证 q_l = 201210001, q_t = 000000000, s_r = 200001012（无转置）
L₃₉ₚ2 : Mat₃
L₃₉ₚ2 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₉ₚ2 : Mat₃
R₃₉ₚ2 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₃₉ₚ2 : Mat₃
L̂₃₉ₚ2 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₉ₚ2 : Mat₃
R̂₃₉ₚ2 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₉ₚ2 : Fin 2 → Mat₃
C₃₉ₚ2 k = (mm₃ L₃₉ₚ2 (mm₃ (B₁₂ k) R₃₉ₚ2))
A₃₉ₚ2 : Fin 2 → Fin 3 → Trit
A₃₉ₚ2 fzero = vec₃ T₁ T₀ T₂
A₃₉ₚ2 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₃₉ₚ2 : ∀ k i j → sumFin (λ l → (A₃₉ₚ2 k l) ⊗ (B₃₉ l i j)) ≡ (C₃₉ₚ2 k i j)
eqA₃₉ₚ2 fzero fzero fzero = refl
eqA₃₉ₚ2 fzero fzero (fsuc fzero) = refl
eqA₃₉ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ2 fzero (fsuc fzero) fzero = refl
eqA₃₉ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ2 (fsuc fzero) fzero fzero = refl
eqA₃₉ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₉ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₉ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₃₉ₚ2 (C₃₉ₚ2 k)) R̂₃₉ₚ2) i j ≡ (B₁₂ k i j)
eqB₃₉ₚ2 fzero fzero fzero = refl
eqB₃₉ₚ2 fzero fzero (fsuc fzero) = refl
eqB₃₉ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ2 fzero (fsuc fzero) fzero = refl
eqB₃₉ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ2 (fsuc fzero) fzero fzero = refl
eqB₃₉ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₉ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₉ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₉ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₚ2 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₚ2 {r} ρ = V₁₂-bound r (transport-mat C₃₉ₚ2 L̂₃₉ₚ2 R̂₃₉ₚ2 B₁₂ eqB₃₉ₚ2 (to-basis C₃₉ₚ2 (leaf-coef B₃₉ A₃₉ₚ2 C₃₉ₚ2 eqA₃₉ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 25 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₉ₚ2 : Fin 1 → Fin 13
Sel₃₉ₚ2 fzero = (fsuc (fsuc fzero))
o₃₉ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₉ₚ2 q ≡ i)) → sumFin (λ k → (A₃₉ₚ2 c k) ⊗ (ω₃₉ i k)) ≡ T₀
o₃₉ₚ2 fzero .(Sel₃₉ₚ2 fzero) (fzero , refl) = refl
o₃₉ₚ2 (fsuc fzero) .(Sel₃₉ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₉ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₉ₚ2 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc j) p b
lf₃₉ₚ2 pos pos-inj s pick h =
  leaf′ A₃₉ₚ2 pos pos-inj (λ q → Sel₃₉ₚ2 (s q)) pick (λ c q → o₃₉ₚ2 c (Sel₃₉ₚ2 (s q)) (s q , refl)) 9 hyp₃₉ₚ2 h

--   块 3: 目标轨道 12（flatten, 界 9）, 见证 q_l = 201110001, q_t = 000000000, s_r = 200002022（无转置）
L₃₉ₚ3 : Mat₃
L₃₉ₚ3 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₉ₚ3 : Mat₃
R₃₉ₚ3 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₃₉ₚ3 : Mat₃
L̂₃₉ₚ3 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₉ₚ3 : Mat₃
R̂₃₉ₚ3 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₉ₚ3 : Fin 2 → Mat₃
C₃₉ₚ3 k = (mm₃ L₃₉ₚ3 (mm₃ (B₁₂ k) R₃₉ₚ3))
A₃₉ₚ3 : Fin 2 → Fin 3 → Trit
A₃₉ₚ3 fzero = vec₃ T₁ T₀ T₁
A₃₉ₚ3 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₃₉ₚ3 : ∀ k i j → sumFin (λ l → (A₃₉ₚ3 k l) ⊗ (B₃₉ l i j)) ≡ (C₃₉ₚ3 k i j)
eqA₃₉ₚ3 fzero fzero fzero = refl
eqA₃₉ₚ3 fzero fzero (fsuc fzero) = refl
eqA₃₉ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ3 fzero (fsuc fzero) fzero = refl
eqA₃₉ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ3 (fsuc fzero) fzero fzero = refl
eqA₃₉ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₉ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₉ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₃₉ₚ3 (C₃₉ₚ3 k)) R̂₃₉ₚ3) i j ≡ (B₁₂ k i j)
eqB₃₉ₚ3 fzero fzero fzero = refl
eqB₃₉ₚ3 fzero fzero (fsuc fzero) = refl
eqB₃₉ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ3 fzero (fsuc fzero) fzero = refl
eqB₃₉ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ3 (fsuc fzero) fzero fzero = refl
eqB₃₉ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₉ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₉ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₉ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₚ3 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₚ3 {r} ρ = V₁₂-bound r (transport-mat C₃₉ₚ3 L̂₃₉ₚ3 R̂₃₉ₚ3 B₁₂ eqB₃₉ₚ3 (to-basis C₃₉ₚ3 (leaf-coef B₃₉ A₃₉ₚ3 C₃₉ₚ3 eqA₃₉ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 11 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₉ₚ3 : Fin 1 → Fin 13
Sel₃₉ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₃₉ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₉ₚ3 q ≡ i)) → sumFin (λ k → (A₃₉ₚ3 c k) ⊗ (ω₃₉ i k)) ≡ T₀
o₃₉ₚ3 fzero .(Sel₃₉ₚ3 fzero) (fzero , refl) = refl
o₃₉ₚ3 (fsuc fzero) .(Sel₃₉ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₉ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₉ₚ3 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc j) p b
lf₃₉ₚ3 pos pos-inj s pick h =
  leaf′ A₃₉ₚ3 pos pos-inj (λ q → Sel₃₉ₚ3 (s q)) pick (λ c q → o₃₉ₚ3 c (Sel₃₉ₚ3 (s q)) (s q , refl)) 9 hyp₃₉ₚ3 h

--   块 4: 目标轨道 9（flatten, 界 9）, 见证 q_l = 100010001, q_t = 100000000, s_r = 200020002（有转置）
L₃₉ₚ4 : Mat₃
L₃₉ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₉ₚ4 : Mat₃
R₃₉ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₉ₚ4 : Mat₃
L̂₃₉ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₉ₚ4 : Mat₃
R̂₃₉ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₉ₚ4 : Fin 2 → Mat₃
C₃₉ₚ4 k = (tr₃ (mm₃ L₃₉ₚ4 (mm₃ (B₉ k) R₃₉ₚ4)))
A₃₉ₚ4 : Fin 2 → Fin 3 → Trit
A₃₉ₚ4 fzero = vec₃ T₁ T₀ T₀
A₃₉ₚ4 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₃₉ₚ4 : ∀ k i j → sumFin (λ l → (A₃₉ₚ4 k l) ⊗ (B₃₉ l i j)) ≡ (C₃₉ₚ4 k i j)
eqA₃₉ₚ4 fzero fzero fzero = refl
eqA₃₉ₚ4 fzero fzero (fsuc fzero) = refl
eqA₃₉ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ4 fzero (fsuc fzero) fzero = refl
eqA₃₉ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ4 (fsuc fzero) fzero fzero = refl
eqA₃₉ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₉ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₉ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₃₉ₚ4 (tr₃ (C₃₉ₚ4 k))) R̂₃₉ₚ4) i j ≡ (B₉ k i j)
eqB₃₉ₚ4 fzero fzero fzero = refl
eqB₃₉ₚ4 fzero fzero (fsuc fzero) = refl
eqB₃₉ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ4 fzero (fsuc fzero) fzero = refl
eqB₃₉ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ4 (fsuc fzero) fzero fzero = refl
eqB₃₉ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₉ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₉ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₉ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₚ4 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₚ4 {r} ρ = V₉-bound r (transport-matᵀ C₃₉ₚ4 L̂₃₉ₚ4 R̂₃₉ₚ4 B₉ eqB₃₉ₚ4 (to-basis C₃₉ₚ4 (leaf-coef B₃₉ A₃₉ₚ4 C₃₉ₚ4 eqA₃₉ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 64 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₉ₚ4 : Fin 1 → Fin 13
Sel₃₉ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₃₉ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₉ₚ4 q ≡ i)) → sumFin (λ k → (A₃₉ₚ4 c k) ⊗ (ω₃₉ i k)) ≡ T₀
o₃₉ₚ4 fzero .(Sel₃₉ₚ4 fzero) (fzero , refl) = refl
o₃₉ₚ4 (fsuc fzero) .(Sel₃₉ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₉ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₉ₚ4 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc j) p b
lf₃₉ₚ4 pos pos-inj s pick h =
  leaf′ A₃₉ₚ4 pos pos-inj (λ q → Sel₃₉ₚ4 (s q)) pick (λ c q → o₃₉ₚ4 c (Sel₃₉ₚ4 (s q)) (s q , refl)) 9 hyp₃₉ₚ4 h

--   块 5: 目标轨道 13（backtracking, 界 11）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020002（无转置）
L₃₉ₚ5 : Mat₃
L₃₉ₚ5 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₉ₚ5 : Mat₃
R₃₉ₚ5 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₉ₚ5 : Mat₃
L̂₃₉ₚ5 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₉ₚ5 : Mat₃
R̂₃₉ₚ5 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₉ₚ5 : Fin 2 → Mat₃
C₃₉ₚ5 k = (mm₃ L₃₉ₚ5 (mm₃ (B₁₃ k) R₃₉ₚ5))
A₃₉ₚ5 : Fin 2 → Fin 3 → Trit
A₃₉ₚ5 fzero = vec₃ T₂ T₂ T₀
A₃₉ₚ5 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₃₉ₚ5 : ∀ k i j → sumFin (λ l → (A₃₉ₚ5 k l) ⊗ (B₃₉ l i j)) ≡ (C₃₉ₚ5 k i j)
eqA₃₉ₚ5 fzero fzero fzero = refl
eqA₃₉ₚ5 fzero fzero (fsuc fzero) = refl
eqA₃₉ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ5 fzero (fsuc fzero) fzero = refl
eqA₃₉ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ5 (fsuc fzero) fzero fzero = refl
eqA₃₉ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₉ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₉ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₃₉ₚ5 (C₃₉ₚ5 k)) R̂₃₉ₚ5) i j ≡ (B₁₃ k i j)
eqB₃₉ₚ5 fzero fzero fzero = refl
eqB₃₉ₚ5 fzero fzero (fsuc fzero) = refl
eqB₃₉ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ5 fzero (fsuc fzero) fzero = refl
eqB₃₉ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ5 (fsuc fzero) fzero fzero = refl
eqB₃₉ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₉ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₉ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₉ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₚ5 c k) ⊗ (T₃₉ k y z))) r → 11 ≤ r
hyp₃₉ₚ5 {r} ρ = V₁₃-bound r (transport-mat C₃₉ₚ5 L̂₃₉ₚ5 R̂₃₉ₚ5 B₁₃ eqB₃₉ₚ5 (to-basis C₃₉ₚ5 (leaf-coef B₃₉ A₃₉ₚ5 C₃₉ₚ5 eqA₃₉ₚ5 ρ)))

--   这一块的叶子用到的候选编号（升序）[5], 叶子 64 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₉ₚ5 : Fin 1 → Fin 13
Sel₃₉ₚ5 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
o₃₉ₚ5 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₉ₚ5 q ≡ i)) → sumFin (λ k → (A₃₉ₚ5 c k) ⊗ (ω₃₉ i k)) ≡ T₀
o₃₉ₚ5 fzero .(Sel₃₉ₚ5 fzero) (fzero , refl) = refl
o₃₉ₚ5 (fsuc fzero) .(Sel₃₉ₚ5 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₉ₚ5 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₉ₚ5 (s q)) → 12 ≤ m + 11 → BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc j) p b
lf₃₉ₚ5 pos pos-inj s pick h =
  leaf′ A₃₉ₚ5 pos pos-inj (λ q → Sel₃₉ₚ5 (s q)) pick (λ c q → o₃₉ₚ5 c (Sel₃₉ₚ5 (s q)) (s q , refl)) 11 hyp₃₉ₚ5 h

--   块 6: 目标轨道 13（backtracking, 界 11）, 见证 q_l = 100010001, q_t = 000000000, s_r = 100020002（无转置）
L₃₉ₚ6 : Mat₃
L₃₉ₚ6 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₉ₚ6 : Mat₃
R₃₉ₚ6 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₉ₚ6 : Mat₃
L̂₃₉ₚ6 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₉ₚ6 : Mat₃
R̂₃₉ₚ6 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₉ₚ6 : Fin 2 → Mat₃
C₃₉ₚ6 k = (mm₃ L₃₉ₚ6 (mm₃ (B₁₃ k) R₃₉ₚ6))
A₃₉ₚ6 : Fin 2 → Fin 3 → Trit
A₃₉ₚ6 fzero = vec₃ T₂ T₁ T₀
A₃₉ₚ6 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₃₉ₚ6 : ∀ k i j → sumFin (λ l → (A₃₉ₚ6 k l) ⊗ (B₃₉ l i j)) ≡ (C₃₉ₚ6 k i j)
eqA₃₉ₚ6 fzero fzero fzero = refl
eqA₃₉ₚ6 fzero fzero (fsuc fzero) = refl
eqA₃₉ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ6 fzero (fsuc fzero) fzero = refl
eqA₃₉ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ6 (fsuc fzero) fzero fzero = refl
eqA₃₉ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₉ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₉ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₃₉ₚ6 (C₃₉ₚ6 k)) R̂₃₉ₚ6) i j ≡ (B₁₃ k i j)
eqB₃₉ₚ6 fzero fzero fzero = refl
eqB₃₉ₚ6 fzero fzero (fsuc fzero) = refl
eqB₃₉ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ6 fzero (fsuc fzero) fzero = refl
eqB₃₉ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ6 (fsuc fzero) fzero fzero = refl
eqB₃₉ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₉ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₉ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₉ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₚ6 c k) ⊗ (T₃₉ k y z))) r → 11 ≤ r
hyp₃₉ₚ6 {r} ρ = V₁₃-bound r (transport-mat C₃₉ₚ6 L̂₃₉ₚ6 R̂₃₉ₚ6 B₁₃ eqB₃₉ₚ6 (to-basis C₃₉ₚ6 (leaf-coef B₃₉ A₃₉ₚ6 C₃₉ₚ6 eqA₃₉ₚ6 ρ)))

--   这一块的叶子用到的候选编号（升序）[6], 叶子 64 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₉ₚ6 : Fin 1 → Fin 13
Sel₃₉ₚ6 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
o₃₉ₚ6 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₉ₚ6 q ≡ i)) → sumFin (λ k → (A₃₉ₚ6 c k) ⊗ (ω₃₉ i k)) ≡ T₀
o₃₉ₚ6 fzero .(Sel₃₉ₚ6 fzero) (fzero , refl) = refl
o₃₉ₚ6 (fsuc fzero) .(Sel₃₉ₚ6 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₉ₚ6 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₉ₚ6 (s q)) → 12 ≤ m + 11 → BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc j) p b
lf₃₉ₚ6 pos pos-inj s pick h =
  leaf′ A₃₉ₚ6 pos pos-inj (λ q → Sel₃₉ₚ6 (s q)) pick (λ c q → o₃₉ₚ6 c (Sel₃₉ₚ6 (s q)) (s q , refl)) 11 hyp₃₉ₚ6 h

--   块 7: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200120002（无转置）
L₃₉ₚ7 : Mat₃
L₃₉ₚ7 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₉ₚ7 : Mat₃
R₃₉ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₉ₚ7 : Mat₃
L̂₃₉ₚ7 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₉ₚ7 : Mat₃
R̂₃₉ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₉ₚ7 : Fin 2 → Mat₃
C₃₉ₚ7 k = (mm₃ L₃₉ₚ7 (mm₃ (B₁₄ k) R₃₉ₚ7))
A₃₉ₚ7 : Fin 2 → Fin 3 → Trit
A₃₉ₚ7 fzero = vec₃ T₂ T₀ T₀
A₃₉ₚ7 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₃₉ₚ7 : ∀ k i j → sumFin (λ l → (A₃₉ₚ7 k l) ⊗ (B₃₉ l i j)) ≡ (C₃₉ₚ7 k i j)
eqA₃₉ₚ7 fzero fzero fzero = refl
eqA₃₉ₚ7 fzero fzero (fsuc fzero) = refl
eqA₃₉ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ7 fzero (fsuc fzero) fzero = refl
eqA₃₉ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ7 (fsuc fzero) fzero fzero = refl
eqA₃₉ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₉ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₉ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₃₉ₚ7 (C₃₉ₚ7 k)) R̂₃₉ₚ7) i j ≡ (B₁₄ k i j)
eqB₃₉ₚ7 fzero fzero fzero = refl
eqB₃₉ₚ7 fzero fzero (fsuc fzero) = refl
eqB₃₉ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ7 fzero (fsuc fzero) fzero = refl
eqB₃₉ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ7 (fsuc fzero) fzero fzero = refl
eqB₃₉ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₉ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₉ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₉ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₚ7 c k) ⊗ (T₃₉ k y z))) r → 10 ≤ r
hyp₃₉ₚ7 {r} ρ = V₁₄-bound r (transport-mat C₃₉ₚ7 L̂₃₉ₚ7 R̂₃₉ₚ7 B₁₄ eqB₃₉ₚ7 (to-basis C₃₉ₚ7 (leaf-coef B₃₉ A₃₉ₚ7 C₃₉ₚ7 eqA₃₉ₚ7 ρ)))

--   这一块的叶子用到的候选编号（升序）[7], 叶子 32 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₉ₚ7 : Fin 1 → Fin 13
Sel₃₉ₚ7 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
o₃₉ₚ7 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₉ₚ7 q ≡ i)) → sumFin (λ k → (A₃₉ₚ7 c k) ⊗ (ω₃₉ i k)) ≡ T₀
o₃₉ₚ7 fzero .(Sel₃₉ₚ7 fzero) (fzero , refl) = refl
o₃₉ₚ7 (fsuc fzero) .(Sel₃₉ₚ7 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₉ₚ7 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₉ₚ7 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc j) p b
lf₃₉ₚ7 pos pos-inj s pick h =
  leaf′ A₃₉ₚ7 pos pos-inj (λ q → Sel₃₉ₚ7 (s q)) pick (λ c q → o₃₉ₚ7 c (Sel₃₉ₚ7 (s q)) (s q , refl)) 10 hyp₃₉ₚ7 h

--   块 8: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 210021001, q_t = 000000000, s_r = 100120202（无转置）
L₃₉ₚ8 : Mat₃
L₃₉ₚ8 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₉ₚ8 : Mat₃
R₃₉ₚ8 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₉ₚ8 : Mat₃
L̂₃₉ₚ8 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₉ₚ8 : Mat₃
R̂₃₉ₚ8 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₉ₚ8 : Fin 2 → Mat₃
C₃₉ₚ8 k = (mm₃ L₃₉ₚ8 (mm₃ (B₁₄ k) R₃₉ₚ8))
A₃₉ₚ8 : Fin 2 → Fin 3 → Trit
A₃₉ₚ8 fzero = vec₃ T₁ T₀ T₂
A₃₉ₚ8 (fsuc fzero) = vec₃ T₀ T₁ T₁
eqA₃₉ₚ8 : ∀ k i j → sumFin (λ l → (A₃₉ₚ8 k l) ⊗ (B₃₉ l i j)) ≡ (C₃₉ₚ8 k i j)
eqA₃₉ₚ8 fzero fzero fzero = refl
eqA₃₉ₚ8 fzero fzero (fsuc fzero) = refl
eqA₃₉ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ8 fzero (fsuc fzero) fzero = refl
eqA₃₉ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ8 (fsuc fzero) fzero fzero = refl
eqA₃₉ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₉ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₉ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₃₉ₚ8 (C₃₉ₚ8 k)) R̂₃₉ₚ8) i j ≡ (B₁₄ k i j)
eqB₃₉ₚ8 fzero fzero fzero = refl
eqB₃₉ₚ8 fzero fzero (fsuc fzero) = refl
eqB₃₉ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ8 fzero (fsuc fzero) fzero = refl
eqB₃₉ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ8 (fsuc fzero) fzero fzero = refl
eqB₃₉ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₉ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₉ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₉ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₚ8 c k) ⊗ (T₃₉ k y z))) r → 10 ≤ r
hyp₃₉ₚ8 {r} ρ = V₁₄-bound r (transport-mat C₃₉ₚ8 L̂₃₉ₚ8 R̂₃₉ₚ8 B₁₄ eqB₃₉ₚ8 (to-basis C₃₉ₚ8 (leaf-coef B₃₉ A₃₉ₚ8 C₃₉ₚ8 eqA₃₉ₚ8 ρ)))

--   这一块的叶子用到的候选编号（升序）[8], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₉ₚ8 : Fin 1 → Fin 13
Sel₃₉ₚ8 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
o₃₉ₚ8 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₉ₚ8 q ≡ i)) → sumFin (λ k → (A₃₉ₚ8 c k) ⊗ (ω₃₉ i k)) ≡ T₀
o₃₉ₚ8 fzero .(Sel₃₉ₚ8 fzero) (fzero , refl) = refl
o₃₉ₚ8 (fsuc fzero) .(Sel₃₉ₚ8 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₉ₚ8 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₉ₚ8 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc j) p b
lf₃₉ₚ8 pos pos-inj s pick h =
  leaf′ A₃₉ₚ8 pos pos-inj (λ q → Sel₃₉ₚ8 (s q)) pick (λ c q → o₃₉ₚ8 c (Sel₃₉ₚ8 (s q)) (s q , refl)) 10 hyp₃₉ₚ8 h

--   块 9: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 110011001, q_t = 000000000, s_r = 200120102（无转置）
L₃₉ₚ9 : Mat₃
L₃₉ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₉ₚ9 : Mat₃
R₃₉ₚ9 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₉ₚ9 : Mat₃
L̂₃₉ₚ9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₉ₚ9 : Mat₃
R̂₃₉ₚ9 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₉ₚ9 : Fin 2 → Mat₃
C₃₉ₚ9 k = (mm₃ L₃₉ₚ9 (mm₃ (B₁₄ k) R₃₉ₚ9))
A₃₉ₚ9 : Fin 2 → Fin 3 → Trit
A₃₉ₚ9 fzero = vec₃ T₂ T₀ T₂
A₃₉ₚ9 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₃₉ₚ9 : ∀ k i j → sumFin (λ l → (A₃₉ₚ9 k l) ⊗ (B₃₉ l i j)) ≡ (C₃₉ₚ9 k i j)
eqA₃₉ₚ9 fzero fzero fzero = refl
eqA₃₉ₚ9 fzero fzero (fsuc fzero) = refl
eqA₃₉ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ9 fzero (fsuc fzero) fzero = refl
eqA₃₉ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ9 (fsuc fzero) fzero fzero = refl
eqA₃₉ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₉ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₉ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₃₉ₚ9 (C₃₉ₚ9 k)) R̂₃₉ₚ9) i j ≡ (B₁₄ k i j)
eqB₃₉ₚ9 fzero fzero fzero = refl
eqB₃₉ₚ9 fzero fzero (fsuc fzero) = refl
eqB₃₉ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ9 fzero (fsuc fzero) fzero = refl
eqB₃₉ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ9 (fsuc fzero) fzero fzero = refl
eqB₃₉ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₉ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₉ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₉ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₚ9 c k) ⊗ (T₃₉ k y z))) r → 10 ≤ r
hyp₃₉ₚ9 {r} ρ = V₁₄-bound r (transport-mat C₃₉ₚ9 L̂₃₉ₚ9 R̂₃₉ₚ9 B₁₄ eqB₃₉ₚ9 (to-basis C₃₉ₚ9 (leaf-coef B₃₉ A₃₉ₚ9 C₃₉ₚ9 eqA₃₉ₚ9 ρ)))

--   这一块的叶子用到的候选编号（升序）[9], 叶子 8 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₉ₚ9 : Fin 1 → Fin 13
Sel₃₉ₚ9 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
o₃₉ₚ9 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₉ₚ9 q ≡ i)) → sumFin (λ k → (A₃₉ₚ9 c k) ⊗ (ω₃₉ i k)) ≡ T₀
o₃₉ₚ9 fzero .(Sel₃₉ₚ9 fzero) (fzero , refl) = refl
o₃₉ₚ9 (fsuc fzero) .(Sel₃₉ₚ9 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₉ₚ9 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₉ₚ9 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc j) p b
lf₃₉ₚ9 pos pos-inj s pick h =
  leaf′ A₃₉ₚ9 pos pos-inj (λ q → Sel₃₉ₚ9 (s q)) pick (λ c q → o₃₉ₚ9 c (Sel₃₉ₚ9 (s q)) (s q , refl)) 10 hyp₃₉ₚ9 h

--   块 10: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100010001, q_t = 000000000, s_r = 100220002（无转置）
L₃₉ₚ10 : Mat₃
L₃₉ₚ10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₉ₚ10 : Mat₃
R₃₉ₚ10 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₉ₚ10 : Mat₃
L̂₃₉ₚ10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₉ₚ10 : Mat₃
R̂₃₉ₚ10 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₉ₚ10 : Fin 2 → Mat₃
C₃₉ₚ10 k = (mm₃ L₃₉ₚ10 (mm₃ (B₁₄ k) R₃₉ₚ10))
A₃₉ₚ10 : Fin 2 → Fin 3 → Trit
A₃₉ₚ10 fzero = vec₃ T₂ T₀ T₀
A₃₉ₚ10 (fsuc fzero) = vec₃ T₀ T₁ T₂
eqA₃₉ₚ10 : ∀ k i j → sumFin (λ l → (A₃₉ₚ10 k l) ⊗ (B₃₉ l i j)) ≡ (C₃₉ₚ10 k i j)
eqA₃₉ₚ10 fzero fzero fzero = refl
eqA₃₉ₚ10 fzero fzero (fsuc fzero) = refl
eqA₃₉ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ10 fzero (fsuc fzero) fzero = refl
eqA₃₉ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ10 (fsuc fzero) fzero fzero = refl
eqA₃₉ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₉ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₉ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₃₉ₚ10 (C₃₉ₚ10 k)) R̂₃₉ₚ10) i j ≡ (B₁₄ k i j)
eqB₃₉ₚ10 fzero fzero fzero = refl
eqB₃₉ₚ10 fzero fzero (fsuc fzero) = refl
eqB₃₉ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ10 fzero (fsuc fzero) fzero = refl
eqB₃₉ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ10 (fsuc fzero) fzero fzero = refl
eqB₃₉ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₉ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₉ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₉ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₚ10 c k) ⊗ (T₃₉ k y z))) r → 10 ≤ r
hyp₃₉ₚ10 {r} ρ = V₁₄-bound r (transport-mat C₃₉ₚ10 L̂₃₉ₚ10 R̂₃₉ₚ10 B₁₄ eqB₃₉ₚ10 (to-basis C₃₉ₚ10 (leaf-coef B₃₉ A₃₉ₚ10 C₃₉ₚ10 eqA₃₉ₚ10 ρ)))


--   块 11: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 110011001, q_t = 000000000, s_r = 100220202（无转置）
L₃₉ₚ11 : Mat₃
L₃₉ₚ11 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₉ₚ11 : Mat₃
R₃₉ₚ11 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₉ₚ11 : Mat₃
L̂₃₉ₚ11 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₉ₚ11 : Mat₃
R̂₃₉ₚ11 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₉ₚ11 : Fin 2 → Mat₃
C₃₉ₚ11 k = (mm₃ L₃₉ₚ11 (mm₃ (B₁₄ k) R₃₉ₚ11))
A₃₉ₚ11 : Fin 2 → Fin 3 → Trit
A₃₉ₚ11 fzero = vec₃ T₂ T₀ T₂
A₃₉ₚ11 (fsuc fzero) = vec₃ T₀ T₁ T₂
eqA₃₉ₚ11 : ∀ k i j → sumFin (λ l → (A₃₉ₚ11 k l) ⊗ (B₃₉ l i j)) ≡ (C₃₉ₚ11 k i j)
eqA₃₉ₚ11 fzero fzero fzero = refl
eqA₃₉ₚ11 fzero fzero (fsuc fzero) = refl
eqA₃₉ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ11 fzero (fsuc fzero) fzero = refl
eqA₃₉ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ11 (fsuc fzero) fzero fzero = refl
eqA₃₉ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₉ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₉ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₃₉ₚ11 (C₃₉ₚ11 k)) R̂₃₉ₚ11) i j ≡ (B₁₄ k i j)
eqB₃₉ₚ11 fzero fzero fzero = refl
eqB₃₉ₚ11 fzero fzero (fsuc fzero) = refl
eqB₃₉ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ11 fzero (fsuc fzero) fzero = refl
eqB₃₉ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ11 (fsuc fzero) fzero fzero = refl
eqB₃₉ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₉ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₉ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₉ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₚ11 c k) ⊗ (T₃₉ k y z))) r → 10 ≤ r
hyp₃₉ₚ11 {r} ρ = V₁₄-bound r (transport-mat C₃₉ₚ11 L̂₃₉ₚ11 R̂₃₉ₚ11 B₁₄ eqB₃₉ₚ11 (to-basis C₃₉ₚ11 (leaf-coef B₃₉ A₃₉ₚ11 C₃₉ₚ11 eqA₃₉ₚ11 ρ)))


--   块 12: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 210021001, q_t = 000000000, s_r = 200220102（无转置）
L₃₉ₚ12 : Mat₃
L₃₉ₚ12 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₉ₚ12 : Mat₃
R₃₉ₚ12 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₉ₚ12 : Mat₃
L̂₃₉ₚ12 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₉ₚ12 : Mat₃
R̂₃₉ₚ12 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₉ₚ12 : Fin 2 → Mat₃
C₃₉ₚ12 k = (mm₃ L₃₉ₚ12 (mm₃ (B₁₄ k) R₃₉ₚ12))
A₃₉ₚ12 : Fin 2 → Fin 3 → Trit
A₃₉ₚ12 fzero = vec₃ T₁ T₀ T₂
A₃₉ₚ12 (fsuc fzero) = vec₃ T₀ T₂ T₁
eqA₃₉ₚ12 : ∀ k i j → sumFin (λ l → (A₃₉ₚ12 k l) ⊗ (B₃₉ l i j)) ≡ (C₃₉ₚ12 k i j)
eqA₃₉ₚ12 fzero fzero fzero = refl
eqA₃₉ₚ12 fzero fzero (fsuc fzero) = refl
eqA₃₉ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ12 fzero (fsuc fzero) fzero = refl
eqA₃₉ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ12 (fsuc fzero) fzero fzero = refl
eqA₃₉ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₉ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₉ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₉ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₃₉ₚ12 (C₃₉ₚ12 k)) R̂₃₉ₚ12) i j ≡ (B₁₄ k i j)
eqB₃₉ₚ12 fzero fzero fzero = refl
eqB₃₉ₚ12 fzero fzero (fsuc fzero) = refl
eqB₃₉ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ12 fzero (fsuc fzero) fzero = refl
eqB₃₉ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ12 (fsuc fzero) fzero fzero = refl
eqB₃₉ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₉ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₉ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₉ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₉ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₚ12 c k) ⊗ (T₃₉ k y z))) r → 10 ≤ r
hyp₃₉ₚ12 {r} ρ = V₁₄-bound r (transport-mat C₃₉ₚ12 L̂₃₉ₚ12 R̂₃₉ₚ12 B₁₄ eqB₃₉ₚ12 (to-basis C₃₉ₚ12 (leaf-coef B₃₉ A₃₉ₚ12 C₃₉ₚ12 eqA₃₉ₚ12 ρ)))


