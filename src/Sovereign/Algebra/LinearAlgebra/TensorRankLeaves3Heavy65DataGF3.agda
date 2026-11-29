{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy65DataGF3
-- M55 重条目分册 65 的共享数据: 基、候选、覆盖表、平面块（搬运的四个矩阵与两条矩阵等式、正交性表与叶子构造器、引理 hyp）。
-- 做法见 TensorRankLeaves3TreeGF3（M55, 轻条目）; 生成器也是同一个。这里没有叶子的定义, 也没有树:
-- 树在 TensorRankLeaves3Heavy65Part<k>GF3 的几个模块里（每片叶子的定义跟着它的子树走）,
-- 主模块 TensorRankLeaves3Heavy65GF3 把它们接起来并给出 V₆₅-bound。拆开的理由是编译的峰值内存（PROVEN §三十九）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy65DataGF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₀; V₁₀-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₃; V₁₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)


--------------------------------------------------------------------------------
-- §1 轨道 65: 020100000; 000002010; 002000101, 界 12
--------------------------------------------------------------------------------

B₆₅ : Fin 3 → Mat₃
B₆₅ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₆₅ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₆₅ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

T₆₅ : Fin 3 → Pos 3 → Out 3 → Trit
T₆₅ = ix B₆₅

-- 十三条候选限制到 V 上的泛函
ω₆₅ : Fin 13 → Fin 3 → Trit
ω₆₅ fzero = vec₃ T₂ T₀ T₀
ω₆₅ (fsuc fzero) = vec₃ T₀ T₀ T₂
ω₆₅ (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₂
ω₆₅ (fsuc (fsuc (fsuc fzero))) = vec₃ T₁ T₀ T₂
ω₆₅ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₀ T₂ T₀
ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₂ T₂ T₀
ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₁ T₂ T₀
ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₀ T₂ T₂
ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₂ T₂ T₂
ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₁ T₂ T₂
ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₀ T₂ T₁
ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₂ T₂ T₁
ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₁ T₂ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₆₅ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₆₅ i k))))
go₆₅ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₆₅ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₂ (ω₆₅ (fsuc fzero)) refl refl refl k))
go₆₅ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₁ (ω₆₅ (fsuc fzero)) refl refl refl k))
go₆₅ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₂ (ω₆₅ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₆₅ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₂ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₆₅ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₂ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₆₅ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₁ (ω₆₅ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₆₅ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₁ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₆₅ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₁ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₆₅ T₁ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₂ (ω₆₅ fzero) refl refl refl k))
go₆₅ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₂ (ω₆₅ (fsuc (fsuc fzero))) refl refl refl k))
go₆₅ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₁ (ω₆₅ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₆₅ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₂ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₆₅ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₂ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₆₅ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₂ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₆₅ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₁ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₆₅ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₁ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₆₅ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₁ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₆₅ T₂ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₁ (ω₆₅ fzero) refl refl refl k))
go₆₅ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₂ (ω₆₅ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₆₅ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₁ (ω₆₅ (fsuc (fsuc fzero))) refl refl refl k))
go₆₅ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₂ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₆₅ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₂ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₆₅ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₂ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₆₅ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₁ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₆₅ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₁ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₆₅ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₁ (ω₆₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))

cov₆₅ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₆₅ i k))))
cov₆₅ a (k , hk) = go₆₅ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 10（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020102（无转置）
L₆₅ₚ0 : Mat₃
L₆₅ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₅ₚ0 : Mat₃
R₆₅ₚ0 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₅ₚ0 : Mat₃
L̂₆₅ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₅ₚ0 : Mat₃
R̂₆₅ₚ0 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₅ₚ0 : Fin 2 → Mat₃
C₆₅ₚ0 k = (mm₃ L₆₅ₚ0 (mm₃ (B₁₀ k) R₆₅ₚ0))
A₆₅ₚ0 : Fin 2 → Fin 3 → Trit
A₆₅ₚ0 fzero = vec₃ T₀ T₀ T₂
A₆₅ₚ0 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₆₅ₚ0 : ∀ k i j → sumFin (λ l → (A₆₅ₚ0 k l) ⊗ (B₆₅ l i j)) ≡ (C₆₅ₚ0 k i j)
eqA₆₅ₚ0 fzero fzero fzero = refl
eqA₆₅ₚ0 fzero fzero (fsuc fzero) = refl
eqA₆₅ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ0 fzero (fsuc fzero) fzero = refl
eqA₆₅ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ0 (fsuc fzero) fzero fzero = refl
eqA₆₅ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₅ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₆₅ₚ0 (C₆₅ₚ0 k)) R̂₆₅ₚ0) i j ≡ (B₁₀ k i j)
eqB₆₅ₚ0 fzero fzero fzero = refl
eqB₆₅ₚ0 fzero fzero (fsuc fzero) = refl
eqB₆₅ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ0 fzero (fsuc fzero) fzero = refl
eqB₆₅ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ0 (fsuc fzero) fzero fzero = refl
eqB₆₅ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₅ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₅ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₚ0 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₚ0 {r} ρ = V₁₀-bound r (transport-mat C₆₅ₚ0 L̂₆₅ₚ0 R̂₆₅ₚ0 B₁₀ eqB₆₅ₚ0 (to-basis C₆₅ₚ0 (leaf-coef B₆₅ A₆₅ₚ0 C₆₅ₚ0 eqA₆₅ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 795 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₅ₚ0 : Fin 1 → Fin 13
Sel₆₅ₚ0 fzero = fzero
o₆₅ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₅ₚ0 q ≡ i)) → sumFin (λ k → (A₆₅ₚ0 c k) ⊗ (ω₆₅ i k)) ≡ T₀
o₆₅ₚ0 fzero .(Sel₆₅ₚ0 fzero) (fzero , refl) = refl
o₆₅ₚ0 (fsuc fzero) .(Sel₆₅ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₅ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₅ₚ0 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc j) p b
lf₆₅ₚ0 pos pos-inj s pick h =
  leaf′ A₆₅ₚ0 pos pos-inj (λ q → Sel₆₅ₚ0 (s q)) pick (λ c q → o₆₅ₚ0 c (Sel₆₅ₚ0 (s q)) (s q , refl)) 9 hyp₆₅ₚ0 h

--   块 1: 目标轨道 10（flatten, 界 9）, 见证 q_l = 001100010, q_t = 000000000, s_r = 002200020（无转置）
L₆₅ₚ1 : Mat₃
L₆₅ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₆₅ₚ1 : Mat₃
R₆₅ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₆₅ₚ1 : Mat₃
L̂₆₅ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₆₅ₚ1 : Mat₃
R̂₆₅ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₆₅ₚ1 : Fin 2 → Mat₃
C₆₅ₚ1 k = (mm₃ L₆₅ₚ1 (mm₃ (B₁₀ k) R₆₅ₚ1))
A₆₅ₚ1 : Fin 2 → Fin 3 → Trit
A₆₅ₚ1 fzero = vec₃ T₀ T₁ T₀
A₆₅ₚ1 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₆₅ₚ1 : ∀ k i j → sumFin (λ l → (A₆₅ₚ1 k l) ⊗ (B₆₅ l i j)) ≡ (C₆₅ₚ1 k i j)
eqA₆₅ₚ1 fzero fzero fzero = refl
eqA₆₅ₚ1 fzero fzero (fsuc fzero) = refl
eqA₆₅ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ1 fzero (fsuc fzero) fzero = refl
eqA₆₅ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ1 (fsuc fzero) fzero fzero = refl
eqA₆₅ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₅ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₆₅ₚ1 (C₆₅ₚ1 k)) R̂₆₅ₚ1) i j ≡ (B₁₀ k i j)
eqB₆₅ₚ1 fzero fzero fzero = refl
eqB₆₅ₚ1 fzero fzero (fsuc fzero) = refl
eqB₆₅ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ1 fzero (fsuc fzero) fzero = refl
eqB₆₅ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ1 (fsuc fzero) fzero fzero = refl
eqB₆₅ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₅ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₅ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₚ1 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₚ1 {r} ρ = V₁₀-bound r (transport-mat C₆₅ₚ1 L̂₆₅ₚ1 R̂₆₅ₚ1 B₁₀ eqB₆₅ₚ1 (to-basis C₆₅ₚ1 (leaf-coef B₆₅ A₆₅ₚ1 C₆₅ₚ1 eqA₆₅ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 265 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₅ₚ1 : Fin 1 → Fin 13
Sel₆₅ₚ1 fzero = (fsuc fzero)
o₆₅ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₅ₚ1 q ≡ i)) → sumFin (λ k → (A₆₅ₚ1 c k) ⊗ (ω₆₅ i k)) ≡ T₀
o₆₅ₚ1 fzero .(Sel₆₅ₚ1 fzero) (fzero , refl) = refl
o₆₅ₚ1 (fsuc fzero) .(Sel₆₅ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₅ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₅ₚ1 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc j) p b
lf₆₅ₚ1 pos pos-inj s pick h =
  leaf′ A₆₅ₚ1 pos pos-inj (λ q → Sel₆₅ₚ1 (s q)) pick (λ c q → o₆₅ₚ1 c (Sel₆₅ₚ1 (s q)) (s q , refl)) 9 hyp₆₅ₚ1 h

--   块 2: 目标轨道 13（backtracking, 界 11）, 见证 q_l = 100010021, q_t = 000000000, s_r = 200222102（无转置）
L₆₅ₚ2 : Mat₃
L₆₅ₚ2 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₅ₚ2 : Mat₃
R₆₅ₚ2 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₅ₚ2 : Mat₃
L̂₆₅ₚ2 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₅ₚ2 : Mat₃
R̂₆₅ₚ2 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₅ₚ2 : Fin 2 → Mat₃
C₆₅ₚ2 k = (mm₃ L₆₅ₚ2 (mm₃ (B₁₃ k) R₆₅ₚ2))
A₆₅ₚ2 : Fin 2 → Fin 3 → Trit
A₆₅ₚ2 fzero = vec₃ T₁ T₂ T₂
A₆₅ₚ2 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₆₅ₚ2 : ∀ k i j → sumFin (λ l → (A₆₅ₚ2 k l) ⊗ (B₆₅ l i j)) ≡ (C₆₅ₚ2 k i j)
eqA₆₅ₚ2 fzero fzero fzero = refl
eqA₆₅ₚ2 fzero fzero (fsuc fzero) = refl
eqA₆₅ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ2 fzero (fsuc fzero) fzero = refl
eqA₆₅ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ2 (fsuc fzero) fzero fzero = refl
eqA₆₅ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₅ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₆₅ₚ2 (C₆₅ₚ2 k)) R̂₆₅ₚ2) i j ≡ (B₁₃ k i j)
eqB₆₅ₚ2 fzero fzero fzero = refl
eqB₆₅ₚ2 fzero fzero (fsuc fzero) = refl
eqB₆₅ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ2 fzero (fsuc fzero) fzero = refl
eqB₆₅ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ2 (fsuc fzero) fzero fzero = refl
eqB₆₅ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₅ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₅ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₚ2 c k) ⊗ (T₆₅ k y z))) r → 11 ≤ r
hyp₆₅ₚ2 {r} ρ = V₁₃-bound r (transport-mat C₆₅ₚ2 L̂₆₅ₚ2 R̂₆₅ₚ2 B₁₃ eqB₆₅ₚ2 (to-basis C₆₅ₚ2 (leaf-coef B₆₅ A₆₅ₚ2 C₆₅ₚ2 eqA₆₅ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 265 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₅ₚ2 : Fin 1 → Fin 13
Sel₆₅ₚ2 fzero = (fsuc (fsuc fzero))
o₆₅ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₅ₚ2 q ≡ i)) → sumFin (λ k → (A₆₅ₚ2 c k) ⊗ (ω₆₅ i k)) ≡ T₀
o₆₅ₚ2 fzero .(Sel₆₅ₚ2 fzero) (fzero , refl) = refl
o₆₅ₚ2 (fsuc fzero) .(Sel₆₅ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₅ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₅ₚ2 (s q)) → 12 ≤ m + 11 → BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc j) p b
lf₆₅ₚ2 pos pos-inj s pick h =
  leaf′ A₆₅ₚ2 pos pos-inj (λ q → Sel₆₅ₚ2 (s q)) pick (λ c q → o₆₅ₚ2 c (Sel₆₅ₚ2 (s q)) (s q , refl)) 11 hyp₆₅ₚ2 h

--   块 3: 目标轨道 13（backtracking, 界 11）, 见证 q_l = 100010011, q_t = 000000000, s_r = 200121102（无转置）
L₆₅ₚ3 : Mat₃
L₆₅ₚ3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₅ₚ3 : Mat₃
R₆₅ₚ3 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₅ₚ3 : Mat₃
L̂₆₅ₚ3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₅ₚ3 : Mat₃
R̂₆₅ₚ3 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₅ₚ3 : Fin 2 → Mat₃
C₆₅ₚ3 k = (mm₃ L₆₅ₚ3 (mm₃ (B₁₃ k) R₆₅ₚ3))
A₆₅ₚ3 : Fin 2 → Fin 3 → Trit
A₆₅ₚ3 fzero = vec₃ T₂ T₁ T₂
A₆₅ₚ3 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₆₅ₚ3 : ∀ k i j → sumFin (λ l → (A₆₅ₚ3 k l) ⊗ (B₆₅ l i j)) ≡ (C₆₅ₚ3 k i j)
eqA₆₅ₚ3 fzero fzero fzero = refl
eqA₆₅ₚ3 fzero fzero (fsuc fzero) = refl
eqA₆₅ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ3 fzero (fsuc fzero) fzero = refl
eqA₆₅ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ3 (fsuc fzero) fzero fzero = refl
eqA₆₅ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₅ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₆₅ₚ3 (C₆₅ₚ3 k)) R̂₆₅ₚ3) i j ≡ (B₁₃ k i j)
eqB₆₅ₚ3 fzero fzero fzero = refl
eqB₆₅ₚ3 fzero fzero (fsuc fzero) = refl
eqB₆₅ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ3 fzero (fsuc fzero) fzero = refl
eqB₆₅ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ3 (fsuc fzero) fzero fzero = refl
eqB₆₅ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₅ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₅ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₚ3 c k) ⊗ (T₆₅ k y z))) r → 11 ≤ r
hyp₆₅ₚ3 {r} ρ = V₁₃-bound r (transport-mat C₆₅ₚ3 L̂₆₅ₚ3 R̂₆₅ₚ3 B₁₃ eqB₆₅ₚ3 (to-basis C₆₅ₚ3 (leaf-coef B₆₅ A₆₅ₚ3 C₆₅ₚ3 eqA₆₅ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 265 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₅ₚ3 : Fin 1 → Fin 13
Sel₆₅ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₆₅ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₅ₚ3 q ≡ i)) → sumFin (λ k → (A₆₅ₚ3 c k) ⊗ (ω₆₅ i k)) ≡ T₀
o₆₅ₚ3 fzero .(Sel₆₅ₚ3 fzero) (fzero , refl) = refl
o₆₅ₚ3 (fsuc fzero) .(Sel₆₅ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₅ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₅ₚ3 (s q)) → 12 ≤ m + 11 → BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc j) p b
lf₆₅ₚ3 pos pos-inj s pick h =
  leaf′ A₆₅ₚ3 pos pos-inj (λ q → Sel₆₅ₚ3 (s q)) pick (λ c q → o₆₅ₚ3 c (Sel₆₅ₚ3 (s q)) (s q , refl)) 11 hyp₆₅ₚ3 h

--   块 4: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010100201, q_t = 000000000, s_r = 002010102（无转置）
L₆₅ₚ4 : Mat₃
L₆₅ₚ4 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₅ₚ4 : Mat₃
R₆₅ₚ4 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₆₅ₚ4 : Mat₃
L̂₆₅ₚ4 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₅ₚ4 : Mat₃
R̂₆₅ₚ4 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₅ₚ4 : Fin 2 → Mat₃
C₆₅ₚ4 k = (mm₃ L₆₅ₚ4 (mm₃ (B₁₄ k) R₆₅ₚ4))
A₆₅ₚ4 : Fin 2 → Fin 3 → Trit
A₆₅ₚ4 fzero = vec₃ T₂ T₀ T₀
A₆₅ₚ4 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₆₅ₚ4 : ∀ k i j → sumFin (λ l → (A₆₅ₚ4 k l) ⊗ (B₆₅ l i j)) ≡ (C₆₅ₚ4 k i j)
eqA₆₅ₚ4 fzero fzero fzero = refl
eqA₆₅ₚ4 fzero fzero (fsuc fzero) = refl
eqA₆₅ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ4 fzero (fsuc fzero) fzero = refl
eqA₆₅ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ4 (fsuc fzero) fzero fzero = refl
eqA₆₅ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₅ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₆₅ₚ4 (C₆₅ₚ4 k)) R̂₆₅ₚ4) i j ≡ (B₁₄ k i j)
eqB₆₅ₚ4 fzero fzero fzero = refl
eqB₆₅ₚ4 fzero fzero (fsuc fzero) = refl
eqB₆₅ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ4 fzero (fsuc fzero) fzero = refl
eqB₆₅ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ4 (fsuc fzero) fzero fzero = refl
eqB₆₅ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₅ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₅ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₚ4 c k) ⊗ (T₆₅ k y z))) r → 10 ≤ r
hyp₆₅ₚ4 {r} ρ = V₁₄-bound r (transport-mat C₆₅ₚ4 L̂₆₅ₚ4 R̂₆₅ₚ4 B₁₄ eqB₆₅ₚ4 (to-basis C₆₅ₚ4 (leaf-coef B₆₅ A₆₅ₚ4 C₆₅ₚ4 eqA₆₅ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 104 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₅ₚ4 : Fin 1 → Fin 13
Sel₆₅ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₆₅ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₅ₚ4 q ≡ i)) → sumFin (λ k → (A₆₅ₚ4 c k) ⊗ (ω₆₅ i k)) ≡ T₀
o₆₅ₚ4 fzero .(Sel₆₅ₚ4 fzero) (fzero , refl) = refl
o₆₅ₚ4 (fsuc fzero) .(Sel₆₅ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₅ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₅ₚ4 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc j) p b
lf₆₅ₚ4 pos pos-inj s pick h =
  leaf′ A₆₅ₚ4 pos pos-inj (λ q → Sel₆₅ₚ4 (s q)) pick (λ c q → o₆₅ₚ4 c (Sel₆₅ₚ4 (s q)) (s q , refl)) 10 hyp₆₅ₚ4 h

--   块 5: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010101100, q_t = 000000000, s_r = 201010202（无转置）
L₆₅ₚ5 : Mat₃
L₆₅ₚ5 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₅ₚ5 : Mat₃
R₆₅ₚ5 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₅ₚ5 : Mat₃
L̂₆₅ₚ5 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₅ₚ5 : Mat₃
R̂₆₅ₚ5 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₅ₚ5 : Fin 2 → Mat₃
C₆₅ₚ5 k = (mm₃ L₆₅ₚ5 (mm₃ (B₁₄ k) R₆₅ₚ5))
A₆₅ₚ5 : Fin 2 → Fin 3 → Trit
A₆₅ₚ5 fzero = vec₃ T₂ T₁ T₀
A₆₅ₚ5 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₆₅ₚ5 : ∀ k i j → sumFin (λ l → (A₆₅ₚ5 k l) ⊗ (B₆₅ l i j)) ≡ (C₆₅ₚ5 k i j)
eqA₆₅ₚ5 fzero fzero fzero = refl
eqA₆₅ₚ5 fzero fzero (fsuc fzero) = refl
eqA₆₅ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ5 fzero (fsuc fzero) fzero = refl
eqA₆₅ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ5 (fsuc fzero) fzero fzero = refl
eqA₆₅ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₅ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₆₅ₚ5 (C₆₅ₚ5 k)) R̂₆₅ₚ5) i j ≡ (B₁₄ k i j)
eqB₆₅ₚ5 fzero fzero fzero = refl
eqB₆₅ₚ5 fzero fzero (fsuc fzero) = refl
eqB₆₅ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ5 fzero (fsuc fzero) fzero = refl
eqB₆₅ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ5 (fsuc fzero) fzero fzero = refl
eqB₆₅ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₅ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₅ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₚ5 c k) ⊗ (T₆₅ k y z))) r → 10 ≤ r
hyp₆₅ₚ5 {r} ρ = V₁₄-bound r (transport-mat C₆₅ₚ5 L̂₆₅ₚ5 R̂₆₅ₚ5 B₁₄ eqB₆₅ₚ5 (to-basis C₆₅ₚ5 (leaf-coef B₆₅ A₆₅ₚ5 C₆₅ₚ5 eqA₆₅ₚ5 ρ)))

--   这一块的叶子用到的候选编号（升序）[5], 叶子 61 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₅ₚ5 : Fin 1 → Fin 13
Sel₆₅ₚ5 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
o₆₅ₚ5 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₅ₚ5 q ≡ i)) → sumFin (λ k → (A₆₅ₚ5 c k) ⊗ (ω₆₅ i k)) ≡ T₀
o₆₅ₚ5 fzero .(Sel₆₅ₚ5 fzero) (fzero , refl) = refl
o₆₅ₚ5 (fsuc fzero) .(Sel₆₅ₚ5 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₅ₚ5 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₅ₚ5 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc j) p b
lf₆₅ₚ5 pos pos-inj s pick h =
  leaf′ A₆₅ₚ5 pos pos-inj (λ q → Sel₆₅ₚ5 (s q)) pick (λ c q → o₆₅ₚ5 c (Sel₆₅ₚ5 (s q)) (s q , refl)) 10 hyp₆₅ₚ5 h

--   块 6: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010201101, q_t = 000000000, s_r = 202020002（无转置）
L₆₅ₚ6 : Mat₃
L₆₅ₚ6 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₅ₚ6 : Mat₃
R₆₅ₚ6 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₅ₚ6 : Mat₃
L̂₆₅ₚ6 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₅ₚ6 : Mat₃
R̂₆₅ₚ6 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₅ₚ6 : Fin 2 → Mat₃
C₆₅ₚ6 k = (mm₃ L₆₅ₚ6 (mm₃ (B₁₄ k) R₆₅ₚ6))
A₆₅ₚ6 : Fin 2 → Fin 3 → Trit
A₆₅ₚ6 fzero = vec₃ T₂ T₂ T₀
A₆₅ₚ6 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₆₅ₚ6 : ∀ k i j → sumFin (λ l → (A₆₅ₚ6 k l) ⊗ (B₆₅ l i j)) ≡ (C₆₅ₚ6 k i j)
eqA₆₅ₚ6 fzero fzero fzero = refl
eqA₆₅ₚ6 fzero fzero (fsuc fzero) = refl
eqA₆₅ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ6 fzero (fsuc fzero) fzero = refl
eqA₆₅ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ6 (fsuc fzero) fzero fzero = refl
eqA₆₅ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₅ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₆₅ₚ6 (C₆₅ₚ6 k)) R̂₆₅ₚ6) i j ≡ (B₁₄ k i j)
eqB₆₅ₚ6 fzero fzero fzero = refl
eqB₆₅ₚ6 fzero fzero (fsuc fzero) = refl
eqB₆₅ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ6 fzero (fsuc fzero) fzero = refl
eqB₆₅ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ6 (fsuc fzero) fzero fzero = refl
eqB₆₅ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₅ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₅ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₚ6 c k) ⊗ (T₆₅ k y z))) r → 10 ≤ r
hyp₆₅ₚ6 {r} ρ = V₁₄-bound r (transport-mat C₆₅ₚ6 L̂₆₅ₚ6 R̂₆₅ₚ6 B₁₄ eqB₆₅ₚ6 (to-basis C₆₅ₚ6 (leaf-coef B₆₅ A₆₅ₚ6 C₆₅ₚ6 eqA₆₅ₚ6 ρ)))

--   这一块的叶子用到的候选编号（升序）[6], 叶子 36 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₅ₚ6 : Fin 1 → Fin 13
Sel₆₅ₚ6 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
o₆₅ₚ6 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₅ₚ6 q ≡ i)) → sumFin (λ k → (A₆₅ₚ6 c k) ⊗ (ω₆₅ i k)) ≡ T₀
o₆₅ₚ6 fzero .(Sel₆₅ₚ6 fzero) (fzero , refl) = refl
o₆₅ₚ6 (fsuc fzero) .(Sel₆₅ₚ6 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₅ₚ6 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₅ₚ6 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc j) p b
lf₆₅ₚ6 pos pos-inj s pick h =
  leaf′ A₆₅ₚ6 pos pos-inj (λ q → Sel₆₅ₚ6 (s q)) pick (λ c q → o₆₅ₚ6 c (Sel₆₅ₚ6 (s q)) (s q , refl)) 10 hyp₆₅ₚ6 h

--   块 7: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100210211, q_t = 000000000, s_r = 001220022（无转置）
L₆₅ₚ7 : Mat₃
L₆₅ₚ7 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₅ₚ7 : Mat₃
R₆₅ₚ7 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₆₅ₚ7 : Mat₃
L̂₆₅ₚ7 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₅ₚ7 : Mat₃
R̂₆₅ₚ7 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₅ₚ7 : Fin 2 → Mat₃
C₆₅ₚ7 k = (mm₃ L₆₅ₚ7 (mm₃ (B₁₄ k) R₆₅ₚ7))
A₆₅ₚ7 : Fin 2 → Fin 3 → Trit
A₆₅ₚ7 fzero = vec₃ T₂ T₀ T₀
A₆₅ₚ7 (fsuc fzero) = vec₃ T₀ T₂ T₁
eqA₆₅ₚ7 : ∀ k i j → sumFin (λ l → (A₆₅ₚ7 k l) ⊗ (B₆₅ l i j)) ≡ (C₆₅ₚ7 k i j)
eqA₆₅ₚ7 fzero fzero fzero = refl
eqA₆₅ₚ7 fzero fzero (fsuc fzero) = refl
eqA₆₅ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ7 fzero (fsuc fzero) fzero = refl
eqA₆₅ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ7 (fsuc fzero) fzero fzero = refl
eqA₆₅ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₅ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₆₅ₚ7 (C₆₅ₚ7 k)) R̂₆₅ₚ7) i j ≡ (B₁₄ k i j)
eqB₆₅ₚ7 fzero fzero fzero = refl
eqB₆₅ₚ7 fzero fzero (fsuc fzero) = refl
eqB₆₅ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ7 fzero (fsuc fzero) fzero = refl
eqB₆₅ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ7 (fsuc fzero) fzero fzero = refl
eqB₆₅ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₅ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₅ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₚ7 c k) ⊗ (T₆₅ k y z))) r → 10 ≤ r
hyp₆₅ₚ7 {r} ρ = V₁₄-bound r (transport-mat C₆₅ₚ7 L̂₆₅ₚ7 R̂₆₅ₚ7 B₁₄ eqB₆₅ₚ7 (to-basis C₆₅ₚ7 (leaf-coef B₆₅ A₆₅ₚ7 C₆₅ₚ7 eqA₆₅ₚ7 ρ)))

--   这一块的叶子用到的候选编号（升序）[7], 叶子 32 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₅ₚ7 : Fin 1 → Fin 13
Sel₆₅ₚ7 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
o₆₅ₚ7 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₅ₚ7 q ≡ i)) → sumFin (λ k → (A₆₅ₚ7 c k) ⊗ (ω₆₅ i k)) ≡ T₀
o₆₅ₚ7 fzero .(Sel₆₅ₚ7 fzero) (fzero , refl) = refl
o₆₅ₚ7 (fsuc fzero) .(Sel₆₅ₚ7 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₅ₚ7 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₅ₚ7 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc j) p b
lf₆₅ₚ7 pos pos-inj s pick h =
  leaf′ A₆₅ₚ7 pos pos-inj (λ q → Sel₆₅ₚ7 (s q)) pick (λ c q → o₆₅ₚ7 c (Sel₆₅ₚ7 (s q)) (s q , refl)) 10 hyp₆₅ₚ7 h

--   块 8: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010121210, q_t = 000000000, s_r = 102110202（无转置）
L₆₅ₚ8 : Mat₃
L₆₅ₚ8 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₅ₚ8 : Mat₃
R₆₅ₚ8 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₅ₚ8 : Mat₃
L̂₆₅ₚ8 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₅ₚ8 : Mat₃
R̂₆₅ₚ8 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₅ₚ8 : Fin 2 → Mat₃
C₆₅ₚ8 k = (mm₃ L₆₅ₚ8 (mm₃ (B₁₄ k) R₆₅ₚ8))
A₆₅ₚ8 : Fin 2 → Fin 3 → Trit
A₆₅ₚ8 fzero = vec₃ T₂ T₁ T₀
A₆₅ₚ8 (fsuc fzero) = vec₃ T₀ T₁ T₂
eqA₆₅ₚ8 : ∀ k i j → sumFin (λ l → (A₆₅ₚ8 k l) ⊗ (B₆₅ l i j)) ≡ (C₆₅ₚ8 k i j)
eqA₆₅ₚ8 fzero fzero fzero = refl
eqA₆₅ₚ8 fzero fzero (fsuc fzero) = refl
eqA₆₅ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ8 fzero (fsuc fzero) fzero = refl
eqA₆₅ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ8 (fsuc fzero) fzero fzero = refl
eqA₆₅ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₅ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₆₅ₚ8 (C₆₅ₚ8 k)) R̂₆₅ₚ8) i j ≡ (B₁₄ k i j)
eqB₆₅ₚ8 fzero fzero fzero = refl
eqB₆₅ₚ8 fzero fzero (fsuc fzero) = refl
eqB₆₅ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ8 fzero (fsuc fzero) fzero = refl
eqB₆₅ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ8 (fsuc fzero) fzero fzero = refl
eqB₆₅ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₅ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₅ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₚ8 c k) ⊗ (T₆₅ k y z))) r → 10 ≤ r
hyp₆₅ₚ8 {r} ρ = V₁₄-bound r (transport-mat C₆₅ₚ8 L̂₆₅ₚ8 R̂₆₅ₚ8 B₁₄ eqB₆₅ₚ8 (to-basis C₆₅ₚ8 (leaf-coef B₆₅ A₆₅ₚ8 C₆₅ₚ8 eqA₆₅ₚ8 ρ)))

--   这一块的叶子用到的候选编号（升序）[8], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₅ₚ8 : Fin 1 → Fin 13
Sel₆₅ₚ8 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
o₆₅ₚ8 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₅ₚ8 q ≡ i)) → sumFin (λ k → (A₆₅ₚ8 c k) ⊗ (ω₆₅ i k)) ≡ T₀
o₆₅ₚ8 fzero .(Sel₆₅ₚ8 fzero) (fzero , refl) = refl
o₆₅ₚ8 (fsuc fzero) .(Sel₆₅ₚ8 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₅ₚ8 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₅ₚ8 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc j) p b
lf₆₅ₚ8 pos pos-inj s pick h =
  leaf′ A₆₅ₚ8 pos pos-inj (λ q → Sel₆₅ₚ8 (s q)) pick (λ c q → o₆₅ₚ8 c (Sel₆₅ₚ8 (s q)) (s q , refl)) 10 hyp₆₅ₚ8 h

--   块 9: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010211121, q_t = 000000000, s_r = 202220002（无转置）
L₆₅ₚ9 : Mat₃
L₆₅ₚ9 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₅ₚ9 : Mat₃
R₆₅ₚ9 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₅ₚ9 : Mat₃
L̂₆₅ₚ9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₅ₚ9 : Mat₃
R̂₆₅ₚ9 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₅ₚ9 : Fin 2 → Mat₃
C₆₅ₚ9 k = (mm₃ L₆₅ₚ9 (mm₃ (B₁₄ k) R₆₅ₚ9))
A₆₅ₚ9 : Fin 2 → Fin 3 → Trit
A₆₅ₚ9 fzero = vec₃ T₂ T₂ T₀
A₆₅ₚ9 (fsuc fzero) = vec₃ T₀ T₂ T₁
eqA₆₅ₚ9 : ∀ k i j → sumFin (λ l → (A₆₅ₚ9 k l) ⊗ (B₆₅ l i j)) ≡ (C₆₅ₚ9 k i j)
eqA₆₅ₚ9 fzero fzero fzero = refl
eqA₆₅ₚ9 fzero fzero (fsuc fzero) = refl
eqA₆₅ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ9 fzero (fsuc fzero) fzero = refl
eqA₆₅ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ9 (fsuc fzero) fzero fzero = refl
eqA₆₅ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₅ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₆₅ₚ9 (C₆₅ₚ9 k)) R̂₆₅ₚ9) i j ≡ (B₁₄ k i j)
eqB₆₅ₚ9 fzero fzero fzero = refl
eqB₆₅ₚ9 fzero fzero (fsuc fzero) = refl
eqB₆₅ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ9 fzero (fsuc fzero) fzero = refl
eqB₆₅ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ9 (fsuc fzero) fzero fzero = refl
eqB₆₅ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₅ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₅ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₚ9 c k) ⊗ (T₆₅ k y z))) r → 10 ≤ r
hyp₆₅ₚ9 {r} ρ = V₁₄-bound r (transport-mat C₆₅ₚ9 L̂₆₅ₚ9 R̂₆₅ₚ9 B₁₄ eqB₆₅ₚ9 (to-basis C₆₅ₚ9 (leaf-coef B₆₅ A₆₅ₚ9 C₆₅ₚ9 eqA₆₅ₚ9 ρ)))

--   这一块的叶子用到的候选编号（升序）[9], 叶子 8 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₅ₚ9 : Fin 1 → Fin 13
Sel₆₅ₚ9 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
o₆₅ₚ9 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₅ₚ9 q ≡ i)) → sumFin (λ k → (A₆₅ₚ9 c k) ⊗ (ω₆₅ i k)) ≡ T₀
o₆₅ₚ9 fzero .(Sel₆₅ₚ9 fzero) (fzero , refl) = refl
o₆₅ₚ9 (fsuc fzero) .(Sel₆₅ₚ9 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₅ₚ9 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₅ₚ9 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc j) p b
lf₆₅ₚ9 pos pos-inj s pick h =
  leaf′ A₆₅ₚ9 pos pos-inj (λ q → Sel₆₅ₚ9 (s q)) pick (λ c q → o₆₅ₚ9 c (Sel₆₅ₚ9 (s q)) (s q , refl)) 10 hyp₆₅ₚ9 h

--   块 10: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100110221, q_t = 000000000, s_r = 002120012（无转置）
L₆₅ₚ10 : Mat₃
L₆₅ₚ10 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₅ₚ10 : Mat₃
R₆₅ₚ10 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₆₅ₚ10 : Mat₃
L̂₆₅ₚ10 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₅ₚ10 : Mat₃
R̂₆₅ₚ10 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₅ₚ10 : Fin 2 → Mat₃
C₆₅ₚ10 k = (mm₃ L₆₅ₚ10 (mm₃ (B₁₄ k) R₆₅ₚ10))
A₆₅ₚ10 : Fin 2 → Fin 3 → Trit
A₆₅ₚ10 fzero = vec₃ T₁ T₀ T₀
A₆₅ₚ10 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₆₅ₚ10 : ∀ k i j → sumFin (λ l → (A₆₅ₚ10 k l) ⊗ (B₆₅ l i j)) ≡ (C₆₅ₚ10 k i j)
eqA₆₅ₚ10 fzero fzero fzero = refl
eqA₆₅ₚ10 fzero fzero (fsuc fzero) = refl
eqA₆₅ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ10 fzero (fsuc fzero) fzero = refl
eqA₆₅ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ10 (fsuc fzero) fzero fzero = refl
eqA₆₅ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₅ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₆₅ₚ10 (C₆₅ₚ10 k)) R̂₆₅ₚ10) i j ≡ (B₁₄ k i j)
eqB₆₅ₚ10 fzero fzero fzero = refl
eqB₆₅ₚ10 fzero fzero (fsuc fzero) = refl
eqB₆₅ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ10 fzero (fsuc fzero) fzero = refl
eqB₆₅ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ10 (fsuc fzero) fzero fzero = refl
eqB₆₅ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₅ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₅ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₚ10 c k) ⊗ (T₆₅ k y z))) r → 10 ≤ r
hyp₆₅ₚ10 {r} ρ = V₁₄-bound r (transport-mat C₆₅ₚ10 L̂₆₅ₚ10 R̂₆₅ₚ10 B₁₄ eqB₆₅ₚ10 (to-basis C₆₅ₚ10 (leaf-coef B₆₅ A₆₅ₚ10 C₆₅ₚ10 eqA₆₅ₚ10 ρ)))


--   块 11: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010111110, q_t = 000000000, s_r = 201210202（无转置）
L₆₅ₚ11 : Mat₃
L₆₅ₚ11 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₅ₚ11 : Mat₃
R₆₅ₚ11 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₅ₚ11 : Mat₃
L̂₆₅ₚ11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₅ₚ11 : Mat₃
R̂₆₅ₚ11 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₅ₚ11 : Fin 2 → Mat₃
C₆₅ₚ11 k = (mm₃ L₆₅ₚ11 (mm₃ (B₁₄ k) R₆₅ₚ11))
A₆₅ₚ11 : Fin 2 → Fin 3 → Trit
A₆₅ₚ11 fzero = vec₃ T₂ T₁ T₀
A₆₅ₚ11 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₆₅ₚ11 : ∀ k i j → sumFin (λ l → (A₆₅ₚ11 k l) ⊗ (B₆₅ l i j)) ≡ (C₆₅ₚ11 k i j)
eqA₆₅ₚ11 fzero fzero fzero = refl
eqA₆₅ₚ11 fzero fzero (fsuc fzero) = refl
eqA₆₅ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ11 fzero (fsuc fzero) fzero = refl
eqA₆₅ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ11 (fsuc fzero) fzero fzero = refl
eqA₆₅ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₅ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₆₅ₚ11 (C₆₅ₚ11 k)) R̂₆₅ₚ11) i j ≡ (B₁₄ k i j)
eqB₆₅ₚ11 fzero fzero fzero = refl
eqB₆₅ₚ11 fzero fzero (fsuc fzero) = refl
eqB₆₅ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ11 fzero (fsuc fzero) fzero = refl
eqB₆₅ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ11 (fsuc fzero) fzero fzero = refl
eqB₆₅ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₅ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₅ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₚ11 c k) ⊗ (T₆₅ k y z))) r → 10 ≤ r
hyp₆₅ₚ11 {r} ρ = V₁₄-bound r (transport-mat C₆₅ₚ11 L̂₆₅ₚ11 R̂₆₅ₚ11 B₁₄ eqB₆₅ₚ11 (to-basis C₆₅ₚ11 (leaf-coef B₆₅ A₆₅ₚ11 C₆₅ₚ11 eqA₆₅ₚ11 ρ)))


--   块 12: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010221111, q_t = 000000000, s_r = 202120002（无转置）
L₆₅ₚ12 : Mat₃
L₆₅ₚ12 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₅ₚ12 : Mat₃
R₆₅ₚ12 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₅ₚ12 : Mat₃
L̂₆₅ₚ12 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₅ₚ12 : Mat₃
R̂₆₅ₚ12 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₅ₚ12 : Fin 2 → Mat₃
C₆₅ₚ12 k = (mm₃ L₆₅ₚ12 (mm₃ (B₁₄ k) R₆₅ₚ12))
A₆₅ₚ12 : Fin 2 → Fin 3 → Trit
A₆₅ₚ12 fzero = vec₃ T₂ T₂ T₀
A₆₅ₚ12 (fsuc fzero) = vec₃ T₀ T₁ T₁
eqA₆₅ₚ12 : ∀ k i j → sumFin (λ l → (A₆₅ₚ12 k l) ⊗ (B₆₅ l i j)) ≡ (C₆₅ₚ12 k i j)
eqA₆₅ₚ12 fzero fzero fzero = refl
eqA₆₅ₚ12 fzero fzero (fsuc fzero) = refl
eqA₆₅ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ12 fzero (fsuc fzero) fzero = refl
eqA₆₅ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ12 (fsuc fzero) fzero fzero = refl
eqA₆₅ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₅ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₆₅ₚ12 (C₆₅ₚ12 k)) R̂₆₅ₚ12) i j ≡ (B₁₄ k i j)
eqB₆₅ₚ12 fzero fzero fzero = refl
eqB₆₅ₚ12 fzero fzero (fsuc fzero) = refl
eqB₆₅ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ12 fzero (fsuc fzero) fzero = refl
eqB₆₅ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ12 (fsuc fzero) fzero fzero = refl
eqB₆₅ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₅ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₅ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₚ12 c k) ⊗ (T₆₅ k y z))) r → 10 ≤ r
hyp₆₅ₚ12 {r} ρ = V₁₄-bound r (transport-mat C₆₅ₚ12 L̂₆₅ₚ12 R̂₆₅ₚ12 B₁₄ eqB₆₅ₚ12 (to-basis C₆₅ₚ12 (leaf-coef B₆₅ A₆₅ₚ12 C₆₅ₚ12 eqA₆₅ₚ12 ρ)))


