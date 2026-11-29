{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35DataGF3
-- M55 重条目分册 35 的共享数据: 基、候选、覆盖表、平面块（搬运的四个矩阵与两条矩阵等式、正交性表与叶子构造器、引理 hyp）。
-- 做法见 TensorRankLeaves3TreeGF3（M55, 轻条目）; 生成器也是同一个。这里没有叶子的定义, 也没有树:
-- 树在 TensorRankLeaves3Heavy35Part<k>GF3 的几个模块里（每片叶子的定义跟着它的子树走）,
-- 主模块 TensorRankLeaves3Heavy35GF3 把它们接起来并给出 V₃₅-bound。拆开的理由是编译的峰值内存（PROVEN §三十九）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35DataGF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (B₅; V₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₇; V₇-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₁; V₁₁-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)


--------------------------------------------------------------------------------
-- §1 轨道 35: 002010000; 000002100; 000000001, 界 12
--------------------------------------------------------------------------------

B₃₅ : Fin 3 → Mat₃
B₃₅ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₃₅ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₃₅ (fsuc (fsuc fzero)) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))

T₃₅ : Fin 3 → Pos 3 → Out 3 → Trit
T₃₅ = ix B₃₅

-- 十三条候选限制到 V 上的泛函
ω₃₅ : Fin 13 → Fin 3 → Trit
ω₃₅ fzero = vec₃ T₂ T₀ T₀
ω₃₅ (fsuc fzero) = vec₃ T₀ T₂ T₀
ω₃₅ (fsuc (fsuc fzero)) = vec₃ T₂ T₂ T₀
ω₃₅ (fsuc (fsuc (fsuc fzero))) = vec₃ T₁ T₂ T₀
ω₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₀ T₀ T₁
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₂ T₀ T₁
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₁ T₀ T₁
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₀ T₂ T₁
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₂ T₂ T₁
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₁ T₂ T₁
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₀ T₁ T₁
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₂ T₁ T₁
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₁ T₁ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₃₅ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₃₅ i k))))
go₃₅ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₃₅ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₁ (ω₃₅ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₃₅ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₂ (ω₃₅ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₃₅ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₂ (ω₃₅ (fsuc fzero)) refl refl refl k))
go₃₅ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₁ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₃₅ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₂ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₃₅ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₁ (ω₃₅ (fsuc fzero)) refl refl refl k))
go₃₅ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₁ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₃₅ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₂ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₃₅ T₁ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₂ (ω₃₅ fzero) refl refl refl k))
go₃₅ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₁ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₃₅ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₂ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₃₅ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₂ (ω₃₅ (fsuc (fsuc fzero))) refl refl refl k))
go₃₅ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₁ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₃₅ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₂ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₃₅ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₁ (ω₃₅ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₃₅ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₁ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₃₅ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₂ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₃₅ T₂ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₁ (ω₃₅ fzero) refl refl refl k))
go₃₅ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₁ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₃₅ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₂ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₃₅ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₂ (ω₃₅ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₃₅ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₁ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₃₅ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₂ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₃₅ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₁ (ω₃₅ (fsuc (fsuc fzero))) refl refl refl k))
go₃₅ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₁ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₃₅ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₂ (ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))

cov₃₅ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₃₅ i k))))
cov₃₅ a (k , hk) = go₃₅ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 5（forced, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 020220222（无转置）
L₃₅ₚ0 : Mat₃
L₃₅ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅ₚ0 : Mat₃
R₃₅ₚ0 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅ₚ0 : Mat₃
L̂₃₅ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅ₚ0 : Mat₃
R̂₃₅ₚ0 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅ₚ0 : Fin 2 → Mat₃
C₃₅ₚ0 k = (mm₃ L₃₅ₚ0 (mm₃ (Bc₅ k) R₃₅ₚ0))
A₃₅ₚ0 : Fin 2 → Fin 3 → Trit
A₃₅ₚ0 fzero = vec₃ T₀ T₂ T₁
A₃₅ₚ0 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₃₅ₚ0 : ∀ k i j → sumFin (λ l → (A₃₅ₚ0 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅ₚ0 k i j)
eqA₃₅ₚ0 fzero fzero fzero = refl
eqA₃₅ₚ0 fzero fzero (fsuc fzero) = refl
eqA₃₅ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ0 fzero (fsuc fzero) fzero = refl
eqA₃₅ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ0 (fsuc fzero) fzero fzero = refl
eqA₃₅ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₃₅ₚ0 (C₃₅ₚ0 k)) R̂₃₅ₚ0) i j ≡ (Bc₅ k i j)
eqB₃₅ₚ0 fzero fzero fzero = refl
eqB₃₅ₚ0 fzero fzero (fsuc fzero) = refl
eqB₃₅ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ0 fzero (fsuc fzero) fzero = refl
eqB₃₅ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ0 (fsuc fzero) fzero fzero = refl
eqB₃₅ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₚ0 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₚ0 {r} ρ = V₅-bound r (transport-mat Bc₅ X₅ Y₅ B₅ eqBc₅ (to-basis Bc₅ (transport-mat C₃₅ₚ0 L̂₃₅ₚ0 R̂₃₅ₚ0 Bc₅ eqB₃₅ₚ0 (to-basis C₃₅ₚ0 (leaf-coef B₃₅ A₃₅ₚ0 C₃₅ₚ0 eqA₃₅ₚ0 ρ)))))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 1263 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₅ₚ0 : Fin 1 → Fin 13
Sel₃₅ₚ0 fzero = fzero
o₃₅ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₅ₚ0 q ≡ i)) → sumFin (λ k → (A₃₅ₚ0 c k) ⊗ (ω₃₅ i k)) ≡ T₀
o₃₅ₚ0 fzero .(Sel₃₅ₚ0 fzero) (fzero , refl) = refl
o₃₅ₚ0 (fsuc fzero) .(Sel₃₅ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₅ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₅ₚ0 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b
lf₃₅ₚ0 pos pos-inj s pick h =
  leaf′ A₃₅ₚ0 pos pos-inj (λ q → Sel₃₅ₚ0 (s q)) pick (λ c q → o₃₅ₚ0 c (Sel₃₅ₚ0 (s q)) (s q , refl)) 9 hyp₃₅ₚ0 h

--   块 1: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100010001, q_t = 100000000, s_r = 200202020（有转置）
L₃₅ₚ1 : Mat₃
L₃₅ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅ₚ1 : Mat₃
R₃₅ₚ1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₃₅ₚ1 : Mat₃
L̂₃₅ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅ₚ1 : Mat₃
R̂₃₅ₚ1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₃₅ₚ1 : Fin 2 → Mat₃
C₃₅ₚ1 k = (tr₃ (mm₃ L₃₅ₚ1 (mm₃ (B₇ k) R₃₅ₚ1)))
A₃₅ₚ1 : Fin 2 → Fin 3 → Trit
A₃₅ₚ1 fzero = vec₃ T₁ T₀ T₁
A₃₅ₚ1 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₃₅ₚ1 : ∀ k i j → sumFin (λ l → (A₃₅ₚ1 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅ₚ1 k i j)
eqA₃₅ₚ1 fzero fzero fzero = refl
eqA₃₅ₚ1 fzero fzero (fsuc fzero) = refl
eqA₃₅ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ1 fzero (fsuc fzero) fzero = refl
eqA₃₅ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ1 (fsuc fzero) fzero fzero = refl
eqA₃₅ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₃₅ₚ1 (tr₃ (C₃₅ₚ1 k))) R̂₃₅ₚ1) i j ≡ (B₇ k i j)
eqB₃₅ₚ1 fzero fzero fzero = refl
eqB₃₅ₚ1 fzero fzero (fsuc fzero) = refl
eqB₃₅ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ1 fzero (fsuc fzero) fzero = refl
eqB₃₅ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ1 (fsuc fzero) fzero fzero = refl
eqB₃₅ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₚ1 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₚ1 {r} ρ = V₇-bound r (transport-matᵀ C₃₅ₚ1 L̂₃₅ₚ1 R̂₃₅ₚ1 B₇ eqB₃₅ₚ1 (to-basis C₃₅ₚ1 (leaf-coef B₃₅ A₃₅ₚ1 C₃₅ₚ1 eqA₃₅ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 421 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₅ₚ1 : Fin 1 → Fin 13
Sel₃₅ₚ1 fzero = (fsuc fzero)
o₃₅ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₅ₚ1 q ≡ i)) → sumFin (λ k → (A₃₅ₚ1 c k) ⊗ (ω₃₅ i k)) ≡ T₀
o₃₅ₚ1 fzero .(Sel₃₅ₚ1 fzero) (fzero , refl) = refl
o₃₅ₚ1 (fsuc fzero) .(Sel₃₅ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₅ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₅ₚ1 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b
lf₃₅ₚ1 pos pos-inj s pick h =
  leaf′ A₃₅ₚ1 pos pos-inj (λ q → Sel₃₅ₚ1 (s q)) pick (λ c q → o₃₅ₚ1 c (Sel₃₅ₚ1 (s q)) (s q , refl)) 9 hyp₃₅ₚ1 h

--   块 2: 目标轨道 11（backtracking, 界 10）, 见证 q_l = 100010001, q_t = 000000000, s_r = 100020212（无转置）
L₃₅ₚ2 : Mat₃
L₃₅ₚ2 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅ₚ2 : Mat₃
R₃₅ₚ2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅ₚ2 : Mat₃
L̂₃₅ₚ2 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅ₚ2 : Mat₃
R̂₃₅ₚ2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅ₚ2 : Fin 2 → Mat₃
C₃₅ₚ2 k = (mm₃ L₃₅ₚ2 (mm₃ (B₁₁ k) R₃₅ₚ2))
A₃₅ₚ2 : Fin 2 → Fin 3 → Trit
A₃₅ₚ2 fzero = vec₃ T₂ T₁ T₂
A₃₅ₚ2 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₃₅ₚ2 : ∀ k i j → sumFin (λ l → (A₃₅ₚ2 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅ₚ2 k i j)
eqA₃₅ₚ2 fzero fzero fzero = refl
eqA₃₅ₚ2 fzero fzero (fsuc fzero) = refl
eqA₃₅ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ2 fzero (fsuc fzero) fzero = refl
eqA₃₅ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ2 (fsuc fzero) fzero fzero = refl
eqA₃₅ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₃₅ₚ2 (C₃₅ₚ2 k)) R̂₃₅ₚ2) i j ≡ (B₁₁ k i j)
eqB₃₅ₚ2 fzero fzero fzero = refl
eqB₃₅ₚ2 fzero fzero (fsuc fzero) = refl
eqB₃₅ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ2 fzero (fsuc fzero) fzero = refl
eqB₃₅ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ2 (fsuc fzero) fzero fzero = refl
eqB₃₅ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₚ2 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅ₚ2 {r} ρ = V₁₁-bound r (transport-mat C₃₅ₚ2 L̂₃₅ₚ2 R̂₃₅ₚ2 B₁₁ eqB₃₅ₚ2 (to-basis C₃₅ₚ2 (leaf-coef B₃₅ A₃₅ₚ2 C₃₅ₚ2 eqA₃₅ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 95 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₅ₚ2 : Fin 1 → Fin 13
Sel₃₅ₚ2 fzero = (fsuc (fsuc fzero))
o₃₅ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₅ₚ2 q ≡ i)) → sumFin (λ k → (A₃₅ₚ2 c k) ⊗ (ω₃₅ i k)) ≡ T₀
o₃₅ₚ2 fzero .(Sel₃₅ₚ2 fzero) (fzero , refl) = refl
o₃₅ₚ2 (fsuc fzero) .(Sel₃₅ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₅ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₅ₚ2 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b
lf₃₅ₚ2 pos pos-inj s pick h =
  leaf′ A₃₅ₚ2 pos pos-inj (λ q → Sel₃₅ₚ2 (s q)) pick (λ c q → o₃₅ₚ2 c (Sel₃₅ₚ2 (s q)) (s q , refl)) 10 hyp₃₅ₚ2 h

--   块 3: 目标轨道 11（backtracking, 界 10）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020222（无转置）
L₃₅ₚ3 : Mat₃
L₃₅ₚ3 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅ₚ3 : Mat₃
R₃₅ₚ3 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅ₚ3 : Mat₃
L̂₃₅ₚ3 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅ₚ3 : Mat₃
R̂₃₅ₚ3 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅ₚ3 : Fin 2 → Mat₃
C₃₅ₚ3 k = (mm₃ L₃₅ₚ3 (mm₃ (B₁₁ k) R₃₅ₚ3))
A₃₅ₚ3 : Fin 2 → Fin 3 → Trit
A₃₅ₚ3 fzero = vec₃ T₂ T₂ T₁
A₃₅ₚ3 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₃₅ₚ3 : ∀ k i j → sumFin (λ l → (A₃₅ₚ3 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅ₚ3 k i j)
eqA₃₅ₚ3 fzero fzero fzero = refl
eqA₃₅ₚ3 fzero fzero (fsuc fzero) = refl
eqA₃₅ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ3 fzero (fsuc fzero) fzero = refl
eqA₃₅ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ3 (fsuc fzero) fzero fzero = refl
eqA₃₅ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₃₅ₚ3 (C₃₅ₚ3 k)) R̂₃₅ₚ3) i j ≡ (B₁₁ k i j)
eqB₃₅ₚ3 fzero fzero fzero = refl
eqB₃₅ₚ3 fzero fzero (fsuc fzero) = refl
eqB₃₅ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ3 fzero (fsuc fzero) fzero = refl
eqB₃₅ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ3 (fsuc fzero) fzero fzero = refl
eqB₃₅ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₚ3 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅ₚ3 {r} ρ = V₁₁-bound r (transport-mat C₃₅ₚ3 L̂₃₅ₚ3 R̂₃₅ₚ3 B₁₁ eqB₃₅ₚ3 (to-basis C₃₅ₚ3 (leaf-coef B₃₅ A₃₅ₚ3 C₃₅ₚ3 eqA₃₅ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 61 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₅ₚ3 : Fin 1 → Fin 13
Sel₃₅ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₃₅ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₅ₚ3 q ≡ i)) → sumFin (λ k → (A₃₅ₚ3 c k) ⊗ (ω₃₅ i k)) ≡ T₀
o₃₅ₚ3 fzero .(Sel₃₅ₚ3 fzero) (fzero , refl) = refl
o₃₅ₚ3 (fsuc fzero) .(Sel₃₅ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₅ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₅ₚ3 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b
lf₃₅ₚ3 pos pos-inj s pick h =
  leaf′ A₃₅ₚ3 pos pos-inj (λ q → Sel₃₅ₚ3 (s q)) pick (λ c q → o₃₅ₚ3 c (Sel₃₅ₚ3 (s q)) (s q , refl)) 10 hyp₃₅ₚ3 h

--   块 4: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020002（无转置）
L₃₅ₚ4 : Mat₃
L₃₅ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅ₚ4 : Mat₃
R₃₅ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅ₚ4 : Mat₃
L̂₃₅ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅ₚ4 : Mat₃
R̂₃₅ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅ₚ4 : Fin 2 → Mat₃
C₃₅ₚ4 k = (mm₃ L₃₅ₚ4 (mm₃ (B₁₄ k) R₃₅ₚ4))
A₃₅ₚ4 : Fin 2 → Fin 3 → Trit
A₃₅ₚ4 fzero = vec₃ T₂ T₀ T₀
A₃₅ₚ4 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₃₅ₚ4 : ∀ k i j → sumFin (λ l → (A₃₅ₚ4 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅ₚ4 k i j)
eqA₃₅ₚ4 fzero fzero fzero = refl
eqA₃₅ₚ4 fzero fzero (fsuc fzero) = refl
eqA₃₅ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ4 fzero (fsuc fzero) fzero = refl
eqA₃₅ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ4 (fsuc fzero) fzero fzero = refl
eqA₃₅ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₃₅ₚ4 (C₃₅ₚ4 k)) R̂₃₅ₚ4) i j ≡ (B₁₄ k i j)
eqB₃₅ₚ4 fzero fzero fzero = refl
eqB₃₅ₚ4 fzero fzero (fsuc fzero) = refl
eqB₃₅ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ4 fzero (fsuc fzero) fzero = refl
eqB₃₅ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ4 (fsuc fzero) fzero fzero = refl
eqB₃₅ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₚ4 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅ₚ4 {r} ρ = V₁₄-bound r (transport-mat C₃₅ₚ4 L̂₃₅ₚ4 R̂₃₅ₚ4 B₁₄ eqB₃₅ₚ4 (to-basis C₃₅ₚ4 (leaf-coef B₃₅ A₃₅ₚ4 C₃₅ₚ4 eqA₃₅ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 104 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₅ₚ4 : Fin 1 → Fin 13
Sel₃₅ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₃₅ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₅ₚ4 q ≡ i)) → sumFin (λ k → (A₃₅ₚ4 c k) ⊗ (ω₃₅ i k)) ≡ T₀
o₃₅ₚ4 fzero .(Sel₃₅ₚ4 fzero) (fzero , refl) = refl
o₃₅ₚ4 (fsuc fzero) .(Sel₃₅ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₅ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₅ₚ4 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b
lf₃₅ₚ4 pos pos-inj s pick h =
  leaf′ A₃₅ₚ4 pos pos-inj (λ q → Sel₃₅ₚ4 (s q)) pick (λ c q → o₃₅ₚ4 c (Sel₃₅ₚ4 (s q)) (s q , refl)) 10 hyp₃₅ₚ4 h

--   块 5: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 201010001, q_t = 000000000, s_r = 200010002（无转置）
L₃₅ₚ5 : Mat₃
L₃₅ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅ₚ5 : Mat₃
R₃₅ₚ5 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅ₚ5 : Mat₃
L̂₃₅ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅ₚ5 : Mat₃
R̂₃₅ₚ5 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅ₚ5 : Fin 2 → Mat₃
C₃₅ₚ5 k = (mm₃ L₃₅ₚ5 (mm₃ (B₁₄ k) R₃₅ₚ5))
A₃₅ₚ5 : Fin 2 → Fin 3 → Trit
A₃₅ₚ5 fzero = vec₃ T₁ T₀ T₁
A₃₅ₚ5 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₃₅ₚ5 : ∀ k i j → sumFin (λ l → (A₃₅ₚ5 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅ₚ5 k i j)
eqA₃₅ₚ5 fzero fzero fzero = refl
eqA₃₅ₚ5 fzero fzero (fsuc fzero) = refl
eqA₃₅ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ5 fzero (fsuc fzero) fzero = refl
eqA₃₅ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ5 (fsuc fzero) fzero fzero = refl
eqA₃₅ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₃₅ₚ5 (C₃₅ₚ5 k)) R̂₃₅ₚ5) i j ≡ (B₁₄ k i j)
eqB₃₅ₚ5 fzero fzero fzero = refl
eqB₃₅ₚ5 fzero fzero (fsuc fzero) = refl
eqB₃₅ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ5 fzero (fsuc fzero) fzero = refl
eqB₃₅ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ5 (fsuc fzero) fzero fzero = refl
eqB₃₅ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₚ5 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅ₚ5 {r} ρ = V₁₄-bound r (transport-mat C₃₅ₚ5 L̂₃₅ₚ5 R̂₃₅ₚ5 B₁₄ eqB₃₅ₚ5 (to-basis C₃₅ₚ5 (leaf-coef B₃₅ A₃₅ₚ5 C₃₅ₚ5 eqA₃₅ₚ5 ρ)))

--   这一块的叶子用到的候选编号（升序）[5], 叶子 61 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₅ₚ5 : Fin 1 → Fin 13
Sel₃₅ₚ5 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
o₃₅ₚ5 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₅ₚ5 q ≡ i)) → sumFin (λ k → (A₃₅ₚ5 c k) ⊗ (ω₃₅ i k)) ≡ T₀
o₃₅ₚ5 fzero .(Sel₃₅ₚ5 fzero) (fzero , refl) = refl
o₃₅ₚ5 (fsuc fzero) .(Sel₃₅ₚ5 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₅ₚ5 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₅ₚ5 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b
lf₃₅ₚ5 pos pos-inj s pick h =
  leaf′ A₃₅ₚ5 pos pos-inj (λ q → Sel₃₅ₚ5 (s q)) pick (λ c q → o₃₅ₚ5 c (Sel₃₅ₚ5 (s q)) (s q , refl)) 10 hyp₃₅ₚ5 h

--   块 6: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 101010001, q_t = 000000000, s_r = 200020002（无转置）
L₃₅ₚ6 : Mat₃
L₃₅ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅ₚ6 : Mat₃
R₃₅ₚ6 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅ₚ6 : Mat₃
L̂₃₅ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅ₚ6 : Mat₃
R̂₃₅ₚ6 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅ₚ6 : Fin 2 → Mat₃
C₃₅ₚ6 k = (mm₃ L₃₅ₚ6 (mm₃ (B₁₄ k) R₃₅ₚ6))
A₃₅ₚ6 : Fin 2 → Fin 3 → Trit
A₃₅ₚ6 fzero = vec₃ T₂ T₀ T₁
A₃₅ₚ6 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₃₅ₚ6 : ∀ k i j → sumFin (λ l → (A₃₅ₚ6 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅ₚ6 k i j)
eqA₃₅ₚ6 fzero fzero fzero = refl
eqA₃₅ₚ6 fzero fzero (fsuc fzero) = refl
eqA₃₅ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ6 fzero (fsuc fzero) fzero = refl
eqA₃₅ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ6 (fsuc fzero) fzero fzero = refl
eqA₃₅ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₃₅ₚ6 (C₃₅ₚ6 k)) R̂₃₅ₚ6) i j ≡ (B₁₄ k i j)
eqB₃₅ₚ6 fzero fzero fzero = refl
eqB₃₅ₚ6 fzero fzero (fsuc fzero) = refl
eqB₃₅ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ6 fzero (fsuc fzero) fzero = refl
eqB₃₅ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ6 (fsuc fzero) fzero fzero = refl
eqB₃₅ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₚ6 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅ₚ6 {r} ρ = V₁₄-bound r (transport-mat C₃₅ₚ6 L̂₃₅ₚ6 R̂₃₅ₚ6 B₁₄ eqB₃₅ₚ6 (to-basis C₃₅ₚ6 (leaf-coef B₃₅ A₃₅ₚ6 C₃₅ₚ6 eqA₃₅ₚ6 ρ)))

--   这一块的叶子用到的候选编号（升序）[6], 叶子 36 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₅ₚ6 : Fin 1 → Fin 13
Sel₃₅ₚ6 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
o₃₅ₚ6 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₅ₚ6 q ≡ i)) → sumFin (λ k → (A₃₅ₚ6 c k) ⊗ (ω₃₅ i k)) ≡ T₀
o₃₅ₚ6 fzero .(Sel₃₅ₚ6 fzero) (fzero , refl) = refl
o₃₅ₚ6 (fsuc fzero) .(Sel₃₅ₚ6 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₅ₚ6 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₅ₚ6 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b
lf₃₅ₚ6 pos pos-inj s pick h =
  leaf′ A₃₅ₚ6 pos pos-inj (λ q → Sel₃₅ₚ6 (s q)) pick (λ c q → o₃₅ₚ6 c (Sel₃₅ₚ6 (s q)) (s q , refl)) 10 hyp₃₅ₚ6 h

--   块 7: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020102（无转置）
L₃₅ₚ7 : Mat₃
L₃₅ₚ7 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅ₚ7 : Mat₃
R₃₅ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅ₚ7 : Mat₃
L̂₃₅ₚ7 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅ₚ7 : Mat₃
R̂₃₅ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅ₚ7 : Fin 2 → Mat₃
C₃₅ₚ7 k = (mm₃ L₃₅ₚ7 (mm₃ (B₁₄ k) R₃₅ₚ7))
A₃₅ₚ7 : Fin 2 → Fin 3 → Trit
A₃₅ₚ7 fzero = vec₃ T₂ T₀ T₀
A₃₅ₚ7 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₃₅ₚ7 : ∀ k i j → sumFin (λ l → (A₃₅ₚ7 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅ₚ7 k i j)
eqA₃₅ₚ7 fzero fzero fzero = refl
eqA₃₅ₚ7 fzero fzero (fsuc fzero) = refl
eqA₃₅ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ7 fzero (fsuc fzero) fzero = refl
eqA₃₅ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ7 (fsuc fzero) fzero fzero = refl
eqA₃₅ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₃₅ₚ7 (C₃₅ₚ7 k)) R̂₃₅ₚ7) i j ≡ (B₁₄ k i j)
eqB₃₅ₚ7 fzero fzero fzero = refl
eqB₃₅ₚ7 fzero fzero (fsuc fzero) = refl
eqB₃₅ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ7 fzero (fsuc fzero) fzero = refl
eqB₃₅ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ7 (fsuc fzero) fzero fzero = refl
eqB₃₅ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₚ7 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅ₚ7 {r} ρ = V₁₄-bound r (transport-mat C₃₅ₚ7 L̂₃₅ₚ7 R̂₃₅ₚ7 B₁₄ eqB₃₅ₚ7 (to-basis C₃₅ₚ7 (leaf-coef B₃₅ A₃₅ₚ7 C₃₅ₚ7 eqA₃₅ₚ7 ρ)))

--   这一块的叶子用到的候选编号（升序）[7], 叶子 32 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₅ₚ7 : Fin 1 → Fin 13
Sel₃₅ₚ7 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
o₃₅ₚ7 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₅ₚ7 q ≡ i)) → sumFin (λ k → (A₃₅ₚ7 c k) ⊗ (ω₃₅ i k)) ≡ T₀
o₃₅ₚ7 fzero .(Sel₃₅ₚ7 fzero) (fzero , refl) = refl
o₃₅ₚ7 (fsuc fzero) .(Sel₃₅ₚ7 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₅ₚ7 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₅ₚ7 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b
lf₃₅ₚ7 pos pos-inj s pick h =
  leaf′ A₃₅ₚ7 pos pos-inj (λ q → Sel₃₅ₚ7 (s q)) pick (λ c q → o₃₅ₚ7 c (Sel₃₅ₚ7 (s q)) (s q , refl)) 10 hyp₃₅ₚ7 h

--   块 8: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 201010001, q_t = 000000000, s_r = 200010102（无转置）
L₃₅ₚ8 : Mat₃
L₃₅ₚ8 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅ₚ8 : Mat₃
R₃₅ₚ8 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅ₚ8 : Mat₃
L̂₃₅ₚ8 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅ₚ8 : Mat₃
R̂₃₅ₚ8 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅ₚ8 : Fin 2 → Mat₃
C₃₅ₚ8 k = (mm₃ L₃₅ₚ8 (mm₃ (B₁₄ k) R₃₅ₚ8))
A₃₅ₚ8 : Fin 2 → Fin 3 → Trit
A₃₅ₚ8 fzero = vec₃ T₁ T₀ T₁
A₃₅ₚ8 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₃₅ₚ8 : ∀ k i j → sumFin (λ l → (A₃₅ₚ8 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅ₚ8 k i j)
eqA₃₅ₚ8 fzero fzero fzero = refl
eqA₃₅ₚ8 fzero fzero (fsuc fzero) = refl
eqA₃₅ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ8 fzero (fsuc fzero) fzero = refl
eqA₃₅ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ8 (fsuc fzero) fzero fzero = refl
eqA₃₅ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₃₅ₚ8 (C₃₅ₚ8 k)) R̂₃₅ₚ8) i j ≡ (B₁₄ k i j)
eqB₃₅ₚ8 fzero fzero fzero = refl
eqB₃₅ₚ8 fzero fzero (fsuc fzero) = refl
eqB₃₅ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ8 fzero (fsuc fzero) fzero = refl
eqB₃₅ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ8 (fsuc fzero) fzero fzero = refl
eqB₃₅ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₚ8 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅ₚ8 {r} ρ = V₁₄-bound r (transport-mat C₃₅ₚ8 L̂₃₅ₚ8 R̂₃₅ₚ8 B₁₄ eqB₃₅ₚ8 (to-basis C₃₅ₚ8 (leaf-coef B₃₅ A₃₅ₚ8 C₃₅ₚ8 eqA₃₅ₚ8 ρ)))

--   这一块的叶子用到的候选编号（升序）[8], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₅ₚ8 : Fin 1 → Fin 13
Sel₃₅ₚ8 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
o₃₅ₚ8 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₅ₚ8 q ≡ i)) → sumFin (λ k → (A₃₅ₚ8 c k) ⊗ (ω₃₅ i k)) ≡ T₀
o₃₅ₚ8 fzero .(Sel₃₅ₚ8 fzero) (fzero , refl) = refl
o₃₅ₚ8 (fsuc fzero) .(Sel₃₅ₚ8 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₅ₚ8 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₅ₚ8 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b
lf₃₅ₚ8 pos pos-inj s pick h =
  leaf′ A₃₅ₚ8 pos pos-inj (λ q → Sel₃₅ₚ8 (s q)) pick (λ c q → o₃₅ₚ8 c (Sel₃₅ₚ8 (s q)) (s q , refl)) 10 hyp₃₅ₚ8 h

--   块 9: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 101010001, q_t = 000000000, s_r = 200020102（无转置）
L₃₅ₚ9 : Mat₃
L₃₅ₚ9 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅ₚ9 : Mat₃
R₃₅ₚ9 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅ₚ9 : Mat₃
L̂₃₅ₚ9 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅ₚ9 : Mat₃
R̂₃₅ₚ9 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅ₚ9 : Fin 2 → Mat₃
C₃₅ₚ9 k = (mm₃ L₃₅ₚ9 (mm₃ (B₁₄ k) R₃₅ₚ9))
A₃₅ₚ9 : Fin 2 → Fin 3 → Trit
A₃₅ₚ9 fzero = vec₃ T₂ T₀ T₁
A₃₅ₚ9 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₃₅ₚ9 : ∀ k i j → sumFin (λ l → (A₃₅ₚ9 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅ₚ9 k i j)
eqA₃₅ₚ9 fzero fzero fzero = refl
eqA₃₅ₚ9 fzero fzero (fsuc fzero) = refl
eqA₃₅ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ9 fzero (fsuc fzero) fzero = refl
eqA₃₅ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ9 (fsuc fzero) fzero fzero = refl
eqA₃₅ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₃₅ₚ9 (C₃₅ₚ9 k)) R̂₃₅ₚ9) i j ≡ (B₁₄ k i j)
eqB₃₅ₚ9 fzero fzero fzero = refl
eqB₃₅ₚ9 fzero fzero (fsuc fzero) = refl
eqB₃₅ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ9 fzero (fsuc fzero) fzero = refl
eqB₃₅ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ9 (fsuc fzero) fzero fzero = refl
eqB₃₅ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₚ9 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅ₚ9 {r} ρ = V₁₄-bound r (transport-mat C₃₅ₚ9 L̂₃₅ₚ9 R̂₃₅ₚ9 B₁₄ eqB₃₅ₚ9 (to-basis C₃₅ₚ9 (leaf-coef B₃₅ A₃₅ₚ9 C₃₅ₚ9 eqA₃₅ₚ9 ρ)))

--   这一块的叶子用到的候选编号（升序）[9], 叶子 8 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₅ₚ9 : Fin 1 → Fin 13
Sel₃₅ₚ9 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
o₃₅ₚ9 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₅ₚ9 q ≡ i)) → sumFin (λ k → (A₃₅ₚ9 c k) ⊗ (ω₃₅ i k)) ≡ T₀
o₃₅ₚ9 fzero .(Sel₃₅ₚ9 fzero) (fzero , refl) = refl
o₃₅ₚ9 (fsuc fzero) .(Sel₃₅ₚ9 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₅ₚ9 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₅ₚ9 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc j) p b
lf₃₅ₚ9 pos pos-inj s pick h =
  leaf′ A₃₅ₚ9 pos pos-inj (λ q → Sel₃₅ₚ9 (s q)) pick (λ c q → o₃₅ₚ9 c (Sel₃₅ₚ9 (s q)) (s q , refl)) 10 hyp₃₅ₚ9 h

--   块 10: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020202（无转置）
L₃₅ₚ10 : Mat₃
L₃₅ₚ10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅ₚ10 : Mat₃
R₃₅ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅ₚ10 : Mat₃
L̂₃₅ₚ10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅ₚ10 : Mat₃
R̂₃₅ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅ₚ10 : Fin 2 → Mat₃
C₃₅ₚ10 k = (mm₃ L₃₅ₚ10 (mm₃ (B₁₄ k) R₃₅ₚ10))
A₃₅ₚ10 : Fin 2 → Fin 3 → Trit
A₃₅ₚ10 fzero = vec₃ T₂ T₀ T₀
A₃₅ₚ10 (fsuc fzero) = vec₃ T₀ T₂ T₁
eqA₃₅ₚ10 : ∀ k i j → sumFin (λ l → (A₃₅ₚ10 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅ₚ10 k i j)
eqA₃₅ₚ10 fzero fzero fzero = refl
eqA₃₅ₚ10 fzero fzero (fsuc fzero) = refl
eqA₃₅ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ10 fzero (fsuc fzero) fzero = refl
eqA₃₅ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ10 (fsuc fzero) fzero fzero = refl
eqA₃₅ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₃₅ₚ10 (C₃₅ₚ10 k)) R̂₃₅ₚ10) i j ≡ (B₁₄ k i j)
eqB₃₅ₚ10 fzero fzero fzero = refl
eqB₃₅ₚ10 fzero fzero (fsuc fzero) = refl
eqB₃₅ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ10 fzero (fsuc fzero) fzero = refl
eqB₃₅ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ10 (fsuc fzero) fzero fzero = refl
eqB₃₅ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₚ10 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅ₚ10 {r} ρ = V₁₄-bound r (transport-mat C₃₅ₚ10 L̂₃₅ₚ10 R̂₃₅ₚ10 B₁₄ eqB₃₅ₚ10 (to-basis C₃₅ₚ10 (leaf-coef B₃₅ A₃₅ₚ10 C₃₅ₚ10 eqA₃₅ₚ10 ρ)))


--   块 11: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 201010001, q_t = 000000000, s_r = 200010202（无转置）
L₃₅ₚ11 : Mat₃
L₃₅ₚ11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅ₚ11 : Mat₃
R₃₅ₚ11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅ₚ11 : Mat₃
L̂₃₅ₚ11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅ₚ11 : Mat₃
R̂₃₅ₚ11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅ₚ11 : Fin 2 → Mat₃
C₃₅ₚ11 k = (mm₃ L₃₅ₚ11 (mm₃ (B₁₄ k) R₃₅ₚ11))
A₃₅ₚ11 : Fin 2 → Fin 3 → Trit
A₃₅ₚ11 fzero = vec₃ T₁ T₀ T₁
A₃₅ₚ11 (fsuc fzero) = vec₃ T₀ T₂ T₁
eqA₃₅ₚ11 : ∀ k i j → sumFin (λ l → (A₃₅ₚ11 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅ₚ11 k i j)
eqA₃₅ₚ11 fzero fzero fzero = refl
eqA₃₅ₚ11 fzero fzero (fsuc fzero) = refl
eqA₃₅ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ11 fzero (fsuc fzero) fzero = refl
eqA₃₅ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ11 (fsuc fzero) fzero fzero = refl
eqA₃₅ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₃₅ₚ11 (C₃₅ₚ11 k)) R̂₃₅ₚ11) i j ≡ (B₁₄ k i j)
eqB₃₅ₚ11 fzero fzero fzero = refl
eqB₃₅ₚ11 fzero fzero (fsuc fzero) = refl
eqB₃₅ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ11 fzero (fsuc fzero) fzero = refl
eqB₃₅ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ11 (fsuc fzero) fzero fzero = refl
eqB₃₅ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₚ11 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅ₚ11 {r} ρ = V₁₄-bound r (transport-mat C₃₅ₚ11 L̂₃₅ₚ11 R̂₃₅ₚ11 B₁₄ eqB₃₅ₚ11 (to-basis C₃₅ₚ11 (leaf-coef B₃₅ A₃₅ₚ11 C₃₅ₚ11 eqA₃₅ₚ11 ρ)))


--   块 12: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 101010001, q_t = 000000000, s_r = 200020202（无转置）
L₃₅ₚ12 : Mat₃
L₃₅ₚ12 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅ₚ12 : Mat₃
R₃₅ₚ12 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅ₚ12 : Mat₃
L̂₃₅ₚ12 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅ₚ12 : Mat₃
R̂₃₅ₚ12 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅ₚ12 : Fin 2 → Mat₃
C₃₅ₚ12 k = (mm₃ L₃₅ₚ12 (mm₃ (B₁₄ k) R₃₅ₚ12))
A₃₅ₚ12 : Fin 2 → Fin 3 → Trit
A₃₅ₚ12 fzero = vec₃ T₂ T₀ T₁
A₃₅ₚ12 (fsuc fzero) = vec₃ T₀ T₂ T₁
eqA₃₅ₚ12 : ∀ k i j → sumFin (λ l → (A₃₅ₚ12 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅ₚ12 k i j)
eqA₃₅ₚ12 fzero fzero fzero = refl
eqA₃₅ₚ12 fzero fzero (fsuc fzero) = refl
eqA₃₅ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ12 fzero (fsuc fzero) fzero = refl
eqA₃₅ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ12 (fsuc fzero) fzero fzero = refl
eqA₃₅ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₃₅ₚ12 (C₃₅ₚ12 k)) R̂₃₅ₚ12) i j ≡ (B₁₄ k i j)
eqB₃₅ₚ12 fzero fzero fzero = refl
eqB₃₅ₚ12 fzero fzero (fsuc fzero) = refl
eqB₃₅ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ12 fzero (fsuc fzero) fzero = refl
eqB₃₅ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ12 (fsuc fzero) fzero fzero = refl
eqB₃₅ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₚ12 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅ₚ12 {r} ρ = V₁₄-bound r (transport-mat C₃₅ₚ12 L̂₃₅ₚ12 R̂₃₅ₚ12 B₁₄ eqB₃₅ₚ12 (to-basis C₃₅ₚ12 (leaf-coef B₃₅ A₃₅ₚ12 C₃₅ₚ12 eqA₃₅ₚ12 ρ)))


