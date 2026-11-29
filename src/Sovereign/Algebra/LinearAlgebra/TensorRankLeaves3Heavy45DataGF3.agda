{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy45DataGF3
-- M55 重条目分册 45 的共享数据: 基、候选、覆盖表、平面块（搬运的四个矩阵与两条矩阵等式、正交性表与叶子构造器、引理 hyp）。
-- 做法见 TensorRankLeaves3TreeGF3（M55, 轻条目）; 生成器也是同一个。这里没有叶子的定义, 也没有树:
-- 树在 TensorRankLeaves3Heavy45Part<k>GF3 的几个模块里（每片叶子的定义跟着它的子树走）,
-- 主模块 TensorRankLeaves3Heavy45GF3 把它们接起来并给出 V₄₅-bound。拆开的理由是编译的峰值内存（PROVEN §三十九）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy45DataGF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₀; V₁₀-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₂; V₁₂-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₃; V₁₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)


--------------------------------------------------------------------------------
-- §1 轨道 45: 000010000; 002000100; 000002010, 界 12
--------------------------------------------------------------------------------

B₄₅ : Fin 3 → Mat₃
B₄₅ fzero i j = (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))
B₄₅ (fsuc fzero) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₄₅ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

T₄₅ : Fin 3 → Pos 3 → Out 3 → Trit
T₄₅ = ix B₄₅

-- 十三条候选限制到 V 上的泛函
ω₄₅ : Fin 13 → Fin 3 → Trit
ω₄₅ fzero = vec₃ T₀ T₂ T₀
ω₄₅ (fsuc fzero) = vec₃ T₁ T₀ T₀
ω₄₅ (fsuc (fsuc fzero)) = vec₃ T₁ T₂ T₀
ω₄₅ (fsuc (fsuc (fsuc fzero))) = vec₃ T₁ T₁ T₀
ω₄₅ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₀ T₀ T₂
ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₀ T₂ T₂
ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₀ T₁ T₂
ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₁ T₀ T₂
ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₁ T₂ T₂
ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₁ T₁ T₂
ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₂ T₀ T₂
ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₂ T₂ T₂
ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₂ T₁ T₂

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₄₅ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₄₅ i k))))
go₄₅ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₄₅ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₂ (ω₄₅ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₄₅ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₁ (ω₄₅ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₄₅ T₀ T₁ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₂ (ω₄₅ fzero) refl refl refl k))
go₄₅ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₂ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₄₅ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₁ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₄₅ T₀ T₂ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₁ (ω₄₅ fzero) refl refl refl k))
go₄₅ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₂ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₄₅ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₁ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₄₅ T₁ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₁ (ω₄₅ (fsuc fzero)) refl refl refl k))
go₄₅ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₂ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₄₅ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₁ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₄₅ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₁ (ω₄₅ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₄₅ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₂ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₄₅ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₁ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₄₅ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₁ (ω₄₅ (fsuc (fsuc fzero))) refl refl refl k))
go₄₅ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₂ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₄₅ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₁ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₄₅ T₂ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₂ (ω₄₅ (fsuc fzero)) refl refl refl k))
go₄₅ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₂ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₄₅ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₁ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₄₅ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₂ (ω₄₅ (fsuc (fsuc fzero))) refl refl refl k))
go₄₅ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₂ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₄₅ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₁ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₄₅ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₂ (ω₄₅ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₄₅ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₂ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₄₅ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₁ (ω₄₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))

cov₄₅ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₄₅ i k))))
cov₄₅ a (k , hk) = go₄₅ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 5（forced, 界 9）, 见证 q_l = 100001010, q_t = 000000000, s_r = 200202222（无转置）
L₄₅ₚ0 : Mat₃
L₄₅ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₅ₚ0 : Mat₃
R₄₅ₚ0 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₅ₚ0 : Mat₃
L̂₄₅ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₅ₚ0 : Mat₃
R̂₄₅ₚ0 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₅ₚ0 : Fin 2 → Mat₃
C₄₅ₚ0 k = (mm₃ L₄₅ₚ0 (mm₃ (Bc₅ k) R₄₅ₚ0))
A₄₅ₚ0 : Fin 2 → Fin 3 → Trit
A₄₅ₚ0 fzero = vec₃ T₁ T₀ T₁
A₄₅ₚ0 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₅ₚ0 : ∀ k i j → sumFin (λ l → (A₄₅ₚ0 k l) ⊗ (B₄₅ l i j)) ≡ (C₄₅ₚ0 k i j)
eqA₄₅ₚ0 fzero fzero fzero = refl
eqA₄₅ₚ0 fzero fzero (fsuc fzero) = refl
eqA₄₅ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ0 fzero (fsuc fzero) fzero = refl
eqA₄₅ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ0 (fsuc fzero) fzero fzero = refl
eqA₄₅ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₅ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₄₅ₚ0 (C₄₅ₚ0 k)) R̂₄₅ₚ0) i j ≡ (Bc₅ k i j)
eqB₄₅ₚ0 fzero fzero fzero = refl
eqB₄₅ₚ0 fzero fzero (fsuc fzero) = refl
eqB₄₅ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ0 fzero (fsuc fzero) fzero = refl
eqB₄₅ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ0 (fsuc fzero) fzero fzero = refl
eqB₄₅ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₅ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₅ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₚ0 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₚ0 {r} ρ = V₅-bound r (transport-mat Bc₅ X₅ Y₅ B₅ eqBc₅ (to-basis Bc₅ (transport-mat C₄₅ₚ0 L̂₄₅ₚ0 R̂₄₅ₚ0 Bc₅ eqB₄₅ₚ0 (to-basis C₄₅ₚ0 (leaf-coef B₄₅ A₄₅ₚ0 C₄₅ₚ0 eqA₄₅ₚ0 ρ)))))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 948 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₅ₚ0 : Fin 1 → Fin 13
Sel₄₅ₚ0 fzero = fzero
o₄₅ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₅ₚ0 q ≡ i)) → sumFin (λ k → (A₄₅ₚ0 c k) ⊗ (ω₄₅ i k)) ≡ T₀
o₄₅ₚ0 fzero .(Sel₄₅ₚ0 fzero) (fzero , refl) = refl
o₄₅ₚ0 (fsuc fzero) .(Sel₄₅ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₅ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₅ₚ0 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc j) p b
lf₄₅ₚ0 pos pos-inj s pick h =
  leaf′ A₄₅ₚ0 pos pos-inj (λ q → Sel₄₅ₚ0 (s q)) pick (λ c q → o₄₅ₚ0 c (Sel₄₅ₚ0 (s q)) (s q , refl)) 9 hyp₄₅ₚ0 h

--   块 1: 目标轨道 10（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020002（无转置）
L₄₅ₚ1 : Mat₃
L₄₅ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₅ₚ1 : Mat₃
R₄₅ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₅ₚ1 : Mat₃
L̂₄₅ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₅ₚ1 : Mat₃
R̂₄₅ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₅ₚ1 : Fin 2 → Mat₃
C₄₅ₚ1 k = (mm₃ L₄₅ₚ1 (mm₃ (B₁₀ k) R₄₅ₚ1))
A₄₅ₚ1 : Fin 2 → Fin 3 → Trit
A₄₅ₚ1 fzero = vec₃ T₀ T₂ T₀
A₄₅ₚ1 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₄₅ₚ1 : ∀ k i j → sumFin (λ l → (A₄₅ₚ1 k l) ⊗ (B₄₅ l i j)) ≡ (C₄₅ₚ1 k i j)
eqA₄₅ₚ1 fzero fzero fzero = refl
eqA₄₅ₚ1 fzero fzero (fsuc fzero) = refl
eqA₄₅ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ1 fzero (fsuc fzero) fzero = refl
eqA₄₅ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ1 (fsuc fzero) fzero fzero = refl
eqA₄₅ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₅ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₄₅ₚ1 (C₄₅ₚ1 k)) R̂₄₅ₚ1) i j ≡ (B₁₀ k i j)
eqB₄₅ₚ1 fzero fzero fzero = refl
eqB₄₅ₚ1 fzero fzero (fsuc fzero) = refl
eqB₄₅ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ1 fzero (fsuc fzero) fzero = refl
eqB₄₅ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ1 (fsuc fzero) fzero fzero = refl
eqB₄₅ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₅ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₅ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₚ1 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₚ1 {r} ρ = V₁₀-bound r (transport-mat C₄₅ₚ1 L̂₄₅ₚ1 R̂₄₅ₚ1 B₁₀ eqB₄₅ₚ1 (to-basis C₄₅ₚ1 (leaf-coef B₄₅ A₄₅ₚ1 C₄₅ₚ1 eqA₄₅ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 308 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₅ₚ1 : Fin 1 → Fin 13
Sel₄₅ₚ1 fzero = (fsuc fzero)
o₄₅ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₅ₚ1 q ≡ i)) → sumFin (λ k → (A₄₅ₚ1 c k) ⊗ (ω₄₅ i k)) ≡ T₀
o₄₅ₚ1 fzero .(Sel₄₅ₚ1 fzero) (fzero , refl) = refl
o₄₅ₚ1 (fsuc fzero) .(Sel₄₅ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₅ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₅ₚ1 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc j) p b
lf₄₅ₚ1 pos pos-inj s pick h =
  leaf′ A₄₅ₚ1 pos pos-inj (λ q → Sel₄₅ₚ1 (s q)) pick (λ c q → o₄₅ₚ1 c (Sel₄₅ₚ1 (s q)) (s q , refl)) 9 hyp₄₅ₚ1 h

--   块 2: 目标轨道 13（backtracking, 界 11）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020002（无转置）
L₄₅ₚ2 : Mat₃
L₄₅ₚ2 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₅ₚ2 : Mat₃
R₄₅ₚ2 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₅ₚ2 : Mat₃
L̂₄₅ₚ2 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₅ₚ2 : Mat₃
R̂₄₅ₚ2 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₅ₚ2 : Fin 2 → Mat₃
C₄₅ₚ2 k = (mm₃ L₄₅ₚ2 (mm₃ (B₁₃ k) R₄₅ₚ2))
A₄₅ₚ2 : Fin 2 → Fin 3 → Trit
A₄₅ₚ2 fzero = vec₃ T₂ T₂ T₀
A₄₅ₚ2 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₄₅ₚ2 : ∀ k i j → sumFin (λ l → (A₄₅ₚ2 k l) ⊗ (B₄₅ l i j)) ≡ (C₄₅ₚ2 k i j)
eqA₄₅ₚ2 fzero fzero fzero = refl
eqA₄₅ₚ2 fzero fzero (fsuc fzero) = refl
eqA₄₅ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ2 fzero (fsuc fzero) fzero = refl
eqA₄₅ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ2 (fsuc fzero) fzero fzero = refl
eqA₄₅ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₅ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₄₅ₚ2 (C₄₅ₚ2 k)) R̂₄₅ₚ2) i j ≡ (B₁₃ k i j)
eqB₄₅ₚ2 fzero fzero fzero = refl
eqB₄₅ₚ2 fzero fzero (fsuc fzero) = refl
eqB₄₅ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ2 fzero (fsuc fzero) fzero = refl
eqB₄₅ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ2 (fsuc fzero) fzero fzero = refl
eqB₄₅ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₅ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₅ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₚ2 c k) ⊗ (T₄₅ k y z))) r → 11 ≤ r
hyp₄₅ₚ2 {r} ρ = V₁₃-bound r (transport-mat C₄₅ₚ2 L̂₄₅ₚ2 R̂₄₅ₚ2 B₁₃ eqB₄₅ₚ2 (to-basis C₄₅ₚ2 (leaf-coef B₄₅ A₄₅ₚ2 C₄₅ₚ2 eqA₄₅ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 320 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₅ₚ2 : Fin 1 → Fin 13
Sel₄₅ₚ2 fzero = (fsuc (fsuc fzero))
o₄₅ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₅ₚ2 q ≡ i)) → sumFin (λ k → (A₄₅ₚ2 c k) ⊗ (ω₄₅ i k)) ≡ T₀
o₄₅ₚ2 fzero .(Sel₄₅ₚ2 fzero) (fzero , refl) = refl
o₄₅ₚ2 (fsuc fzero) .(Sel₄₅ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₅ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₅ₚ2 (s q)) → 12 ≤ m + 11 → BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc j) p b
lf₄₅ₚ2 pos pos-inj s pick h =
  leaf′ A₄₅ₚ2 pos pos-inj (λ q → Sel₄₅ₚ2 (s q)) pick (λ c q → o₄₅ₚ2 c (Sel₄₅ₚ2 (s q)) (s q , refl)) 11 hyp₄₅ₚ2 h

--   块 3: 目标轨道 13（backtracking, 界 11）, 见证 q_l = 200010001, q_t = 000000000, s_r = 100020002（无转置）
L₄₅ₚ3 : Mat₃
L₄₅ₚ3 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₅ₚ3 : Mat₃
R₄₅ₚ3 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₅ₚ3 : Mat₃
L̂₄₅ₚ3 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₅ₚ3 : Mat₃
R̂₄₅ₚ3 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₅ₚ3 : Fin 2 → Mat₃
C₄₅ₚ3 k = (mm₃ L₄₅ₚ3 (mm₃ (B₁₃ k) R₄₅ₚ3))
A₄₅ₚ3 : Fin 2 → Fin 3 → Trit
A₄₅ₚ3 fzero = vec₃ T₂ T₁ T₀
A₄₅ₚ3 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₄₅ₚ3 : ∀ k i j → sumFin (λ l → (A₄₅ₚ3 k l) ⊗ (B₄₅ l i j)) ≡ (C₄₅ₚ3 k i j)
eqA₄₅ₚ3 fzero fzero fzero = refl
eqA₄₅ₚ3 fzero fzero (fsuc fzero) = refl
eqA₄₅ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ3 fzero (fsuc fzero) fzero = refl
eqA₄₅ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ3 (fsuc fzero) fzero fzero = refl
eqA₄₅ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₅ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₄₅ₚ3 (C₄₅ₚ3 k)) R̂₄₅ₚ3) i j ≡ (B₁₃ k i j)
eqB₄₅ₚ3 fzero fzero fzero = refl
eqB₄₅ₚ3 fzero fzero (fsuc fzero) = refl
eqB₄₅ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ3 fzero (fsuc fzero) fzero = refl
eqB₄₅ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ3 (fsuc fzero) fzero fzero = refl
eqB₄₅ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₅ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₅ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₚ3 c k) ⊗ (T₄₅ k y z))) r → 11 ≤ r
hyp₄₅ₚ3 {r} ρ = V₁₃-bound r (transport-mat C₄₅ₚ3 L̂₄₅ₚ3 R̂₄₅ₚ3 B₁₃ eqB₄₅ₚ3 (to-basis C₄₅ₚ3 (leaf-coef B₄₅ A₄₅ₚ3 C₄₅ₚ3 eqA₄₅ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 320 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₅ₚ3 : Fin 1 → Fin 13
Sel₄₅ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₄₅ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₅ₚ3 q ≡ i)) → sumFin (λ k → (A₄₅ₚ3 c k) ⊗ (ω₄₅ i k)) ≡ T₀
o₄₅ₚ3 fzero .(Sel₄₅ₚ3 fzero) (fzero , refl) = refl
o₄₅ₚ3 (fsuc fzero) .(Sel₄₅ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₅ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₅ₚ3 (s q)) → 12 ≤ m + 11 → BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc j) p b
lf₄₅ₚ3 pos pos-inj s pick h =
  leaf′ A₄₅ₚ3 pos pos-inj (λ q → Sel₄₅ₚ3 (s q)) pick (λ c q → o₄₅ₚ3 c (Sel₄₅ₚ3 (s q)) (s q , refl)) 11 hyp₄₅ₚ3 h

--   块 4: 目标轨道 12（flatten, 界 9）, 见证 q_l = 001100010, q_t = 000000000, s_r = 020002200（无转置）
L₄₅ₚ4 : Mat₃
L₄₅ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₄₅ₚ4 : Mat₃
R₄₅ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₄₅ₚ4 : Mat₃
L̂₄₅ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₅ₚ4 : Mat₃
R̂₄₅ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₅ₚ4 : Fin 2 → Mat₃
C₄₅ₚ4 k = (mm₃ L₄₅ₚ4 (mm₃ (B₁₂ k) R₄₅ₚ4))
A₄₅ₚ4 : Fin 2 → Fin 3 → Trit
A₄₅ₚ4 fzero = vec₃ T₀ T₁ T₀
A₄₅ₚ4 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₅ₚ4 : ∀ k i j → sumFin (λ l → (A₄₅ₚ4 k l) ⊗ (B₄₅ l i j)) ≡ (C₄₅ₚ4 k i j)
eqA₄₅ₚ4 fzero fzero fzero = refl
eqA₄₅ₚ4 fzero fzero (fsuc fzero) = refl
eqA₄₅ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ4 fzero (fsuc fzero) fzero = refl
eqA₄₅ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ4 (fsuc fzero) fzero fzero = refl
eqA₄₅ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₅ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₄₅ₚ4 (C₄₅ₚ4 k)) R̂₄₅ₚ4) i j ≡ (B₁₂ k i j)
eqB₄₅ₚ4 fzero fzero fzero = refl
eqB₄₅ₚ4 fzero fzero (fsuc fzero) = refl
eqB₄₅ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ4 fzero (fsuc fzero) fzero = refl
eqB₄₅ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ4 (fsuc fzero) fzero fzero = refl
eqB₄₅ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₅ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₅ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₚ4 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₚ4 {r} ρ = V₁₂-bound r (transport-mat C₄₅ₚ4 L̂₄₅ₚ4 R̂₄₅ₚ4 B₁₂ eqB₄₅ₚ4 (to-basis C₄₅ₚ4 (leaf-coef B₄₅ A₄₅ₚ4 C₄₅ₚ4 eqA₄₅ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 21 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₅ₚ4 : Fin 1 → Fin 13
Sel₄₅ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₄₅ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₅ₚ4 q ≡ i)) → sumFin (λ k → (A₄₅ₚ4 c k) ⊗ (ω₄₅ i k)) ≡ T₀
o₄₅ₚ4 fzero .(Sel₄₅ₚ4 fzero) (fzero , refl) = refl
o₄₅ₚ4 (fsuc fzero) .(Sel₄₅ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₅ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₅ₚ4 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc j) p b
lf₄₅ₚ4 pos pos-inj s pick h =
  leaf′ A₄₅ₚ4 pos pos-inj (λ q → Sel₄₅ₚ4 (s q)) pick (λ c q → o₄₅ₚ4 c (Sel₄₅ₚ4 (s q)) (s q , refl)) 9 hyp₄₅ₚ4 h

--   块 5: 目标轨道 12（flatten, 界 9）, 见证 q_l = 001210010, q_t = 000000000, s_r = 220001200（无转置）
L₄₅ₚ5 : Mat₃
L₄₅ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₄₅ₚ5 : Mat₃
R₄₅ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₅ₚ5 : Mat₃
L̂₄₅ₚ5 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₅ₚ5 : Mat₃
R̂₄₅ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₅ₚ5 : Fin 2 → Mat₃
C₄₅ₚ5 k = (mm₃ L₄₅ₚ5 (mm₃ (B₁₂ k) R₄₅ₚ5))
A₄₅ₚ5 : Fin 2 → Fin 3 → Trit
A₄₅ₚ5 fzero = vec₃ T₀ T₁ T₂
A₄₅ₚ5 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₅ₚ5 : ∀ k i j → sumFin (λ l → (A₄₅ₚ5 k l) ⊗ (B₄₅ l i j)) ≡ (C₄₅ₚ5 k i j)
eqA₄₅ₚ5 fzero fzero fzero = refl
eqA₄₅ₚ5 fzero fzero (fsuc fzero) = refl
eqA₄₅ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ5 fzero (fsuc fzero) fzero = refl
eqA₄₅ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ5 (fsuc fzero) fzero fzero = refl
eqA₄₅ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₅ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₄₅ₚ5 (C₄₅ₚ5 k)) R̂₄₅ₚ5) i j ≡ (B₁₂ k i j)
eqB₄₅ₚ5 fzero fzero fzero = refl
eqB₄₅ₚ5 fzero fzero (fsuc fzero) = refl
eqB₄₅ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ5 fzero (fsuc fzero) fzero = refl
eqB₄₅ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ5 (fsuc fzero) fzero fzero = refl
eqB₄₅ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₅ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₅ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₚ5 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₚ5 {r} ρ = V₁₂-bound r (transport-mat C₄₅ₚ5 L̂₄₅ₚ5 R̂₄₅ₚ5 B₁₂ eqB₄₅ₚ5 (to-basis C₄₅ₚ5 (leaf-coef B₄₅ A₄₅ₚ5 C₄₅ₚ5 eqA₄₅ₚ5 ρ)))

--   这一块的叶子用到的候选编号（升序）[5], 叶子 9 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₅ₚ5 : Fin 1 → Fin 13
Sel₄₅ₚ5 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
o₄₅ₚ5 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₅ₚ5 q ≡ i)) → sumFin (λ k → (A₄₅ₚ5 c k) ⊗ (ω₄₅ i k)) ≡ T₀
o₄₅ₚ5 fzero .(Sel₄₅ₚ5 fzero) (fzero , refl) = refl
o₄₅ₚ5 (fsuc fzero) .(Sel₄₅ₚ5 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₅ₚ5 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₅ₚ5 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc j) p b
lf₄₅ₚ5 pos pos-inj s pick h =
  leaf′ A₄₅ₚ5 pos pos-inj (λ q → Sel₄₅ₚ5 (s q)) pick (λ c q → o₄₅ₚ5 c (Sel₄₅ₚ5 (s q)) (s q , refl)) 9 hyp₄₅ₚ5 h

--   块 6: 目标轨道 12（flatten, 界 9）, 见证 q_l = 001110010, q_t = 000000000, s_r = 120002200（无转置）
L₄₅ₚ6 : Mat₃
L₄₅ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₄₅ₚ6 : Mat₃
R₄₅ₚ6 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₅ₚ6 : Mat₃
L̂₄₅ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₅ₚ6 : Mat₃
R̂₄₅ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₅ₚ6 : Fin 2 → Mat₃
C₄₅ₚ6 k = (mm₃ L₄₅ₚ6 (mm₃ (B₁₂ k) R₄₅ₚ6))
A₄₅ₚ6 : Fin 2 → Fin 3 → Trit
A₄₅ₚ6 fzero = vec₃ T₀ T₁ T₁
A₄₅ₚ6 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₅ₚ6 : ∀ k i j → sumFin (λ l → (A₄₅ₚ6 k l) ⊗ (B₄₅ l i j)) ≡ (C₄₅ₚ6 k i j)
eqA₄₅ₚ6 fzero fzero fzero = refl
eqA₄₅ₚ6 fzero fzero (fsuc fzero) = refl
eqA₄₅ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ6 fzero (fsuc fzero) fzero = refl
eqA₄₅ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ6 (fsuc fzero) fzero fzero = refl
eqA₄₅ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₅ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₄₅ₚ6 (C₄₅ₚ6 k)) R̂₄₅ₚ6) i j ≡ (B₁₂ k i j)
eqB₄₅ₚ6 fzero fzero fzero = refl
eqB₄₅ₚ6 fzero fzero (fsuc fzero) = refl
eqB₄₅ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ6 fzero (fsuc fzero) fzero = refl
eqB₄₅ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ6 (fsuc fzero) fzero fzero = refl
eqB₄₅ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₅ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₅ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₚ6 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₚ6 {r} ρ = V₁₂-bound r (transport-mat C₄₅ₚ6 L̂₄₅ₚ6 R̂₄₅ₚ6 B₁₂ eqB₄₅ₚ6 (to-basis C₄₅ₚ6 (leaf-coef B₄₅ A₄₅ₚ6 C₄₅ₚ6 eqA₄₅ₚ6 ρ)))

--   这一块的叶子用到的候选编号（升序）[6], 叶子 4 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₅ₚ6 : Fin 1 → Fin 13
Sel₄₅ₚ6 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
o₄₅ₚ6 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₅ₚ6 q ≡ i)) → sumFin (λ k → (A₄₅ₚ6 c k) ⊗ (ω₄₅ i k)) ≡ T₀
o₄₅ₚ6 fzero .(Sel₄₅ₚ6 fzero) (fzero , refl) = refl
o₄₅ₚ6 (fsuc fzero) .(Sel₄₅ₚ6 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₅ₚ6 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₅ₚ6 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc j) p b
lf₄₅ₚ6 pos pos-inj s pick h =
  leaf′ A₄₅ₚ6 pos pos-inj (λ q → Sel₄₅ₚ6 (s q)) pick (λ c q → o₄₅ₚ6 c (Sel₄₅ₚ6 (s q)) (s q , refl)) 9 hyp₄₅ₚ6 h

--   块 7: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100001011, q_t = 000000000, s_r = 010200022（无转置）
L₄₅ₚ7 : Mat₃
L₄₅ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₅ₚ7 : Mat₃
R₄₅ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₅ₚ7 : Mat₃
L̂₄₅ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₅ₚ7 : Mat₃
R̂₄₅ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₅ₚ7 : Fin 2 → Mat₃
C₄₅ₚ7 k = (mm₃ L₄₅ₚ7 (mm₃ (B₁₄ k) R₄₅ₚ7))
A₄₅ₚ7 : Fin 2 → Fin 3 → Trit
A₄₅ₚ7 fzero = vec₃ T₀ T₂ T₀
A₄₅ₚ7 (fsuc fzero) = vec₃ T₁ T₀ T₁
eqA₄₅ₚ7 : ∀ k i j → sumFin (λ l → (A₄₅ₚ7 k l) ⊗ (B₄₅ l i j)) ≡ (C₄₅ₚ7 k i j)
eqA₄₅ₚ7 fzero fzero fzero = refl
eqA₄₅ₚ7 fzero fzero (fsuc fzero) = refl
eqA₄₅ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ7 fzero (fsuc fzero) fzero = refl
eqA₄₅ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ7 (fsuc fzero) fzero fzero = refl
eqA₄₅ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₅ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₄₅ₚ7 (C₄₅ₚ7 k)) R̂₄₅ₚ7) i j ≡ (B₁₄ k i j)
eqB₄₅ₚ7 fzero fzero fzero = refl
eqB₄₅ₚ7 fzero fzero (fsuc fzero) = refl
eqB₄₅ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ7 fzero (fsuc fzero) fzero = refl
eqB₄₅ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ7 (fsuc fzero) fzero fzero = refl
eqB₄₅ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₅ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₅ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₚ7 c k) ⊗ (T₄₅ k y z))) r → 10 ≤ r
hyp₄₅ₚ7 {r} ρ = V₁₄-bound r (transport-mat C₄₅ₚ7 L̂₄₅ₚ7 R̂₄₅ₚ7 B₁₄ eqB₄₅ₚ7 (to-basis C₄₅ₚ7 (leaf-coef B₄₅ A₄₅ₚ7 C₄₅ₚ7 eqA₄₅ₚ7 ρ)))

--   这一块的叶子用到的候选编号（升序）[7], 叶子 32 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₅ₚ7 : Fin 1 → Fin 13
Sel₄₅ₚ7 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
o₄₅ₚ7 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₅ₚ7 q ≡ i)) → sumFin (λ k → (A₄₅ₚ7 c k) ⊗ (ω₄₅ i k)) ≡ T₀
o₄₅ₚ7 fzero .(Sel₄₅ₚ7 fzero) (fzero , refl) = refl
o₄₅ₚ7 (fsuc fzero) .(Sel₄₅ₚ7 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₅ₚ7 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₅ₚ7 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc j) p b
lf₄₅ₚ7 pos pos-inj s pick h =
  leaf′ A₄₅ₚ7 pos pos-inj (λ q → Sel₄₅ₚ7 (s q)) pick (λ c q → o₄₅ₚ7 c (Sel₄₅ₚ7 (s q)) (s q , refl)) 10 hyp₄₅ₚ7 h

--   块 8: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 210001011, q_t = 000000000, s_r = 110100222（无转置）
L₄₅ₚ8 : Mat₃
L₄₅ₚ8 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₅ₚ8 : Mat₃
R₄₅ₚ8 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₅ₚ8 : Mat₃
L̂₄₅ₚ8 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₅ₚ8 : Mat₃
R̂₄₅ₚ8 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₅ₚ8 : Fin 2 → Mat₃
C₄₅ₚ8 k = (mm₃ L₄₅ₚ8 (mm₃ (B₁₄ k) R₄₅ₚ8))
A₄₅ₚ8 : Fin 2 → Fin 3 → Trit
A₄₅ₚ8 fzero = vec₃ T₀ T₁ T₂
A₄₅ₚ8 (fsuc fzero) = vec₃ T₁ T₀ T₁
eqA₄₅ₚ8 : ∀ k i j → sumFin (λ l → (A₄₅ₚ8 k l) ⊗ (B₄₅ l i j)) ≡ (C₄₅ₚ8 k i j)
eqA₄₅ₚ8 fzero fzero fzero = refl
eqA₄₅ₚ8 fzero fzero (fsuc fzero) = refl
eqA₄₅ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ8 fzero (fsuc fzero) fzero = refl
eqA₄₅ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ8 (fsuc fzero) fzero fzero = refl
eqA₄₅ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₅ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₄₅ₚ8 (C₄₅ₚ8 k)) R̂₄₅ₚ8) i j ≡ (B₁₄ k i j)
eqB₄₅ₚ8 fzero fzero fzero = refl
eqB₄₅ₚ8 fzero fzero (fsuc fzero) = refl
eqB₄₅ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ8 fzero (fsuc fzero) fzero = refl
eqB₄₅ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ8 (fsuc fzero) fzero fzero = refl
eqB₄₅ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₅ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₅ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₚ8 c k) ⊗ (T₄₅ k y z))) r → 10 ≤ r
hyp₄₅ₚ8 {r} ρ = V₁₄-bound r (transport-mat C₄₅ₚ8 L̂₄₅ₚ8 R̂₄₅ₚ8 B₁₄ eqB₄₅ₚ8 (to-basis C₄₅ₚ8 (leaf-coef B₄₅ A₄₅ₚ8 C₄₅ₚ8 eqA₄₅ₚ8 ρ)))

--   这一块的叶子用到的候选编号（升序）[8], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₅ₚ8 : Fin 1 → Fin 13
Sel₄₅ₚ8 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
o₄₅ₚ8 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₅ₚ8 q ≡ i)) → sumFin (λ k → (A₄₅ₚ8 c k) ⊗ (ω₄₅ i k)) ≡ T₀
o₄₅ₚ8 fzero .(Sel₄₅ₚ8 fzero) (fzero , refl) = refl
o₄₅ₚ8 (fsuc fzero) .(Sel₄₅ₚ8 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₅ₚ8 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₅ₚ8 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc j) p b
lf₄₅ₚ8 pos pos-inj s pick h =
  leaf′ A₄₅ₚ8 pos pos-inj (λ q → Sel₄₅ₚ8 (s q)) pick (λ c q → o₄₅ₚ8 c (Sel₄₅ₚ8 (s q)) (s q , refl)) 10 hyp₄₅ₚ8 h

--   块 9: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 110001011, q_t = 000000000, s_r = 210200122（无转置）
L₄₅ₚ9 : Mat₃
L₄₅ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₅ₚ9 : Mat₃
R₄₅ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₅ₚ9 : Mat₃
L̂₄₅ₚ9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₅ₚ9 : Mat₃
R̂₄₅ₚ9 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₅ₚ9 : Fin 2 → Mat₃
C₄₅ₚ9 k = (mm₃ L₄₅ₚ9 (mm₃ (B₁₄ k) R₄₅ₚ9))
A₄₅ₚ9 : Fin 2 → Fin 3 → Trit
A₄₅ₚ9 fzero = vec₃ T₀ T₂ T₂
A₄₅ₚ9 (fsuc fzero) = vec₃ T₁ T₀ T₁
eqA₄₅ₚ9 : ∀ k i j → sumFin (λ l → (A₄₅ₚ9 k l) ⊗ (B₄₅ l i j)) ≡ (C₄₅ₚ9 k i j)
eqA₄₅ₚ9 fzero fzero fzero = refl
eqA₄₅ₚ9 fzero fzero (fsuc fzero) = refl
eqA₄₅ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ9 fzero (fsuc fzero) fzero = refl
eqA₄₅ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ9 (fsuc fzero) fzero fzero = refl
eqA₄₅ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₅ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₄₅ₚ9 (C₄₅ₚ9 k)) R̂₄₅ₚ9) i j ≡ (B₁₄ k i j)
eqB₄₅ₚ9 fzero fzero fzero = refl
eqB₄₅ₚ9 fzero fzero (fsuc fzero) = refl
eqB₄₅ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ9 fzero (fsuc fzero) fzero = refl
eqB₄₅ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ9 (fsuc fzero) fzero fzero = refl
eqB₄₅ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₅ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₅ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₚ9 c k) ⊗ (T₄₅ k y z))) r → 10 ≤ r
hyp₄₅ₚ9 {r} ρ = V₁₄-bound r (transport-mat C₄₅ₚ9 L̂₄₅ₚ9 R̂₄₅ₚ9 B₁₄ eqB₄₅ₚ9 (to-basis C₄₅ₚ9 (leaf-coef B₄₅ A₄₅ₚ9 C₄₅ₚ9 eqA₄₅ₚ9 ρ)))

--   这一块的叶子用到的候选编号（升序）[9], 叶子 8 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₅ₚ9 : Fin 1 → Fin 13
Sel₄₅ₚ9 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
o₄₅ₚ9 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₅ₚ9 q ≡ i)) → sumFin (λ k → (A₄₅ₚ9 c k) ⊗ (ω₄₅ i k)) ≡ T₀
o₄₅ₚ9 fzero .(Sel₄₅ₚ9 fzero) (fzero , refl) = refl
o₄₅ₚ9 (fsuc fzero) .(Sel₄₅ₚ9 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₅ₚ9 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₅ₚ9 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc j) p b
lf₄₅ₚ9 pos pos-inj s pick h =
  leaf′ A₄₅ₚ9 pos pos-inj (λ q → Sel₄₅ₚ9 (s q)) pick (λ c q → o₄₅ₚ9 c (Sel₄₅ₚ9 (s q)) (s q , refl)) 10 hyp₄₅ₚ9 h

--   块 10: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100001021, q_t = 000000000, s_r = 020200012（无转置）
L₄₅ₚ10 : Mat₃
L₄₅ₚ10 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₅ₚ10 : Mat₃
R₄₅ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₅ₚ10 : Mat₃
L̂₄₅ₚ10 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₅ₚ10 : Mat₃
R̂₄₅ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₅ₚ10 : Fin 2 → Mat₃
C₄₅ₚ10 k = (mm₃ L₄₅ₚ10 (mm₃ (B₁₄ k) R₄₅ₚ10))
A₄₅ₚ10 : Fin 2 → Fin 3 → Trit
A₄₅ₚ10 fzero = vec₃ T₀ T₂ T₀
A₄₅ₚ10 (fsuc fzero) = vec₃ T₁ T₀ T₂
eqA₄₅ₚ10 : ∀ k i j → sumFin (λ l → (A₄₅ₚ10 k l) ⊗ (B₄₅ l i j)) ≡ (C₄₅ₚ10 k i j)
eqA₄₅ₚ10 fzero fzero fzero = refl
eqA₄₅ₚ10 fzero fzero (fsuc fzero) = refl
eqA₄₅ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ10 fzero (fsuc fzero) fzero = refl
eqA₄₅ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ10 (fsuc fzero) fzero fzero = refl
eqA₄₅ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₅ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₄₅ₚ10 (C₄₅ₚ10 k)) R̂₄₅ₚ10) i j ≡ (B₁₄ k i j)
eqB₄₅ₚ10 fzero fzero fzero = refl
eqB₄₅ₚ10 fzero fzero (fsuc fzero) = refl
eqB₄₅ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ10 fzero (fsuc fzero) fzero = refl
eqB₄₅ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ10 (fsuc fzero) fzero fzero = refl
eqB₄₅ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₅ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₅ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₚ10 c k) ⊗ (T₄₅ k y z))) r → 10 ≤ r
hyp₄₅ₚ10 {r} ρ = V₁₄-bound r (transport-mat C₄₅ₚ10 L̂₄₅ₚ10 R̂₄₅ₚ10 B₁₄ eqB₄₅ₚ10 (to-basis C₄₅ₚ10 (leaf-coef B₄₅ A₄₅ₚ10 C₄₅ₚ10 eqA₄₅ₚ10 ρ)))


--   块 11: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 210001021, q_t = 000000000, s_r = 220100112（无转置）
L₄₅ₚ11 : Mat₃
L₄₅ₚ11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₅ₚ11 : Mat₃
R₄₅ₚ11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₅ₚ11 : Mat₃
L̂₄₅ₚ11 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₅ₚ11 : Mat₃
R̂₄₅ₚ11 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₅ₚ11 : Fin 2 → Mat₃
C₄₅ₚ11 k = (mm₃ L₄₅ₚ11 (mm₃ (B₁₄ k) R₄₅ₚ11))
A₄₅ₚ11 : Fin 2 → Fin 3 → Trit
A₄₅ₚ11 fzero = vec₃ T₀ T₁ T₂
A₄₅ₚ11 (fsuc fzero) = vec₃ T₁ T₀ T₂
eqA₄₅ₚ11 : ∀ k i j → sumFin (λ l → (A₄₅ₚ11 k l) ⊗ (B₄₅ l i j)) ≡ (C₄₅ₚ11 k i j)
eqA₄₅ₚ11 fzero fzero fzero = refl
eqA₄₅ₚ11 fzero fzero (fsuc fzero) = refl
eqA₄₅ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ11 fzero (fsuc fzero) fzero = refl
eqA₄₅ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ11 (fsuc fzero) fzero fzero = refl
eqA₄₅ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₅ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₄₅ₚ11 (C₄₅ₚ11 k)) R̂₄₅ₚ11) i j ≡ (B₁₄ k i j)
eqB₄₅ₚ11 fzero fzero fzero = refl
eqB₄₅ₚ11 fzero fzero (fsuc fzero) = refl
eqB₄₅ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ11 fzero (fsuc fzero) fzero = refl
eqB₄₅ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ11 (fsuc fzero) fzero fzero = refl
eqB₄₅ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₅ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₅ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₚ11 c k) ⊗ (T₄₅ k y z))) r → 10 ≤ r
hyp₄₅ₚ11 {r} ρ = V₁₄-bound r (transport-mat C₄₅ₚ11 L̂₄₅ₚ11 R̂₄₅ₚ11 B₁₄ eqB₄₅ₚ11 (to-basis C₄₅ₚ11 (leaf-coef B₄₅ A₄₅ₚ11 C₄₅ₚ11 eqA₄₅ₚ11 ρ)))


--   块 12: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 110001021, q_t = 000000000, s_r = 120200212（无转置）
L₄₅ₚ12 : Mat₃
L₄₅ₚ12 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₅ₚ12 : Mat₃
R₄₅ₚ12 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₅ₚ12 : Mat₃
L̂₄₅ₚ12 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₅ₚ12 : Mat₃
R̂₄₅ₚ12 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₅ₚ12 : Fin 2 → Mat₃
C₄₅ₚ12 k = (mm₃ L₄₅ₚ12 (mm₃ (B₁₄ k) R₄₅ₚ12))
A₄₅ₚ12 : Fin 2 → Fin 3 → Trit
A₄₅ₚ12 fzero = vec₃ T₀ T₂ T₂
A₄₅ₚ12 (fsuc fzero) = vec₃ T₁ T₀ T₂
eqA₄₅ₚ12 : ∀ k i j → sumFin (λ l → (A₄₅ₚ12 k l) ⊗ (B₄₅ l i j)) ≡ (C₄₅ₚ12 k i j)
eqA₄₅ₚ12 fzero fzero fzero = refl
eqA₄₅ₚ12 fzero fzero (fsuc fzero) = refl
eqA₄₅ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ12 fzero (fsuc fzero) fzero = refl
eqA₄₅ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ12 (fsuc fzero) fzero fzero = refl
eqA₄₅ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₅ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₄₅ₚ12 (C₄₅ₚ12 k)) R̂₄₅ₚ12) i j ≡ (B₁₄ k i j)
eqB₄₅ₚ12 fzero fzero fzero = refl
eqB₄₅ₚ12 fzero fzero (fsuc fzero) = refl
eqB₄₅ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ12 fzero (fsuc fzero) fzero = refl
eqB₄₅ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ12 (fsuc fzero) fzero fzero = refl
eqB₄₅ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₅ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₅ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₚ12 c k) ⊗ (T₄₅ k y z))) r → 10 ≤ r
hyp₄₅ₚ12 {r} ρ = V₁₄-bound r (transport-mat C₄₅ₚ12 L̂₄₅ₚ12 R̂₄₅ₚ12 B₁₄ eqB₄₅ₚ12 (to-basis C₄₅ₚ12 (leaf-coef B₄₅ A₄₅ₚ12 C₄₅ₚ12 eqA₄₅ₚ12 ρ)))


