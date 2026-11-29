{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy43GF3
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 43, 界 11）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: 570 片叶子（直线 167、平面 403）、544 个内部节点、13 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 1 个）;
--   树里有叶子只选路径的一部分（一般 mask）; mask 的格数分布 {1: 50, 2: 452, 5: 68}; 8 个块用共用的正交性表, 其余逐片写。
--   目标平面: 轨道 6（flatten, 6）; 轨道 7（flatten, 9）; 轨道 12（flatten, 9）; 轨道 14（backtracking, 10）; 轨道 15（flatten, 9）。
--   模块的组织: 570 片叶子, 不超过 1000, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V₄₃-bound 都在这里。
--   理由是编译的峰值内存: 叶子少的条目一个模块就够了, 峰值不大（读数见 PROVEN §三十九）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V₄₃-bound: 轨道 43 上的张量至少 11 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（8472 行）, 不打算手读; 要读的话从 V₄₃-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy43GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₆; V₆-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₇; V₇-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₂; V₁₂-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₅; V₁₅-bound)

--------------------------------------------------------------------------------
-- §1 轨道 43: 001000000; 000000100; 000020001, 界 11
--------------------------------------------------------------------------------

B₄₃ : Fin 3 → Mat₃
B₄₃ fzero i j = (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))
B₄₃ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))
B₄₃ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

T₄₃ : Fin 3 → Pos 3 → Out 3 → Trit
T₄₃ = ix B₄₃

-- 十三条候选限制到 V 上的泛函
ω₄₃ : Fin 13 → Fin 3 → Trit
ω₄₃ fzero = vec₃ T₁ T₀ T₀
ω₄₃ (fsuc fzero) = vec₃ T₀ T₀ T₂
ω₄₃ (fsuc (fsuc fzero)) = vec₃ T₁ T₀ T₂
ω₄₃ (fsuc (fsuc (fsuc fzero))) = vec₃ T₂ T₀ T₂
ω₄₃ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₀ T₁ T₀
ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₁ T₁ T₀
ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₂ T₁ T₀
ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₀ T₁ T₂
ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₁ T₁ T₂
ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₂ T₁ T₂
ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₀ T₁ T₁
ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₁ T₁ T₁
ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₂ T₁ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₄₃ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₄₃ i k))))
go₄₃ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₄₃ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₂ (ω₄₃ (fsuc fzero)) refl refl refl k))
go₄₃ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₁ (ω₄₃ (fsuc fzero)) refl refl refl k))
go₄₃ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₁ (ω₄₃ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₄₃ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₁ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₄₃ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₁ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₄₃ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₂ (ω₄₃ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₄₃ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₂ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₄₃ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₂ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₄₃ T₁ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₁ (ω₄₃ fzero) refl refl refl k))
go₄₃ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₂ (ω₄₃ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₄₃ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₁ (ω₄₃ (fsuc (fsuc fzero))) refl refl refl k))
go₄₃ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₁ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₄₃ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₁ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₄₃ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₁ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₄₃ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₂ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₄₃ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₂ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₄₃ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₂ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₄₃ T₂ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₂ (ω₄₃ fzero) refl refl refl k))
go₄₃ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₂ (ω₄₃ (fsuc (fsuc fzero))) refl refl refl k))
go₄₃ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₁ (ω₄₃ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₄₃ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₁ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₄₃ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₁ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₄₃ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₁ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₄₃ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₂ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₄₃ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₂ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₄₃ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₂ (ω₄₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))

cov₄₃ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₄₃ i k))))
cov₄₃ a (k , hk) = go₄₃ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 002202020（无转置）
L₄₃ₚ0 : Mat₃
L₄₃ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₃ₚ0 : Mat₃
R₄₃ₚ0 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₃ₚ0 : Mat₃
L̂₄₃ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₃ₚ0 : Mat₃
R̂₄₃ₚ0 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₃ₚ0 : Fin 2 → Mat₃
C₄₃ₚ0 k = (mm₃ L₄₃ₚ0 (mm₃ (B₇ k) R₄₃ₚ0))
A₄₃ₚ0 : Fin 2 → Fin 3 → Trit
A₄₃ₚ0 fzero = vec₃ T₀ T₁ T₂
A₄₃ₚ0 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₄₃ₚ0 : ∀ k i j → sumFin (λ l → (A₄₃ₚ0 k l) ⊗ (B₄₃ l i j)) ≡ (C₄₃ₚ0 k i j)
eqA₄₃ₚ0 fzero fzero fzero = refl
eqA₄₃ₚ0 fzero fzero (fsuc fzero) = refl
eqA₄₃ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ0 fzero (fsuc fzero) fzero = refl
eqA₄₃ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ0 (fsuc fzero) fzero fzero = refl
eqA₄₃ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₃ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₃ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₄₃ₚ0 (C₄₃ₚ0 k)) R̂₄₃ₚ0) i j ≡ (B₇ k i j)
eqB₄₃ₚ0 fzero fzero fzero = refl
eqB₄₃ₚ0 fzero fzero (fsuc fzero) = refl
eqB₄₃ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ0 fzero (fsuc fzero) fzero = refl
eqB₄₃ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ0 (fsuc fzero) fzero fzero = refl
eqB₄₃ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₃ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₃ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₃ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₚ0 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₚ0 {r} ρ = V₇-bound r (transport-mat C₄₃ₚ0 L̂₄₃ₚ0 R̂₄₃ₚ0 B₇ eqB₄₃ₚ0 (to-basis C₄₃ₚ0 (leaf-coef B₄₃ A₄₃ₚ0 C₄₃ₚ0 eqA₄₃ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 272 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₃ₚ0 : Fin 1 → Fin 13
Sel₄₃ₚ0 fzero = fzero
o₄₃ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₃ₚ0 q ≡ i)) → sumFin (λ k → (A₄₃ₚ0 c k) ⊗ (ω₄₃ i k)) ≡ T₀
o₄₃ₚ0 fzero .(Sel₄₃ₚ0 fzero) (fzero , refl) = refl
o₄₃ₚ0 (fsuc fzero) .(Sel₄₃ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₃ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₃ₚ0 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₃ (Pos 3) (Out 3) T₄₃ (suc j) p b
lf₄₃ₚ0 pos pos-inj s pick h =
  leaf′ A₄₃ₚ0 pos pos-inj (λ q → Sel₄₃ₚ0 (s q)) pick (λ c q → o₄₃ₚ0 c (Sel₄₃ₚ0 (s q)) (s q , refl)) 9 hyp₄₃ₚ0 h

--   块 1: 目标轨道 6（flatten, 界 6）, 见证 q_l = 010001100, q_t = 000000000, s_r = 020022220（无转置）
L₄₃ₚ1 : Mat₃
L₄₃ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₃ₚ1 : Mat₃
R₄₃ₚ1 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₄₃ₚ1 : Mat₃
L̂₄₃ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₄₃ₚ1 : Mat₃
R̂₄₃ₚ1 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₃ₚ1 : Fin 2 → Mat₃
C₄₃ₚ1 k = (mm₃ L₄₃ₚ1 (mm₃ (B₆ k) R₄₃ₚ1))
A₄₃ₚ1 : Fin 2 → Fin 3 → Trit
A₄₃ₚ1 fzero = vec₃ T₀ T₂ T₀
A₄₃ₚ1 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₃ₚ1 : ∀ k i j → sumFin (λ l → (A₄₃ₚ1 k l) ⊗ (B₄₃ l i j)) ≡ (C₄₃ₚ1 k i j)
eqA₄₃ₚ1 fzero fzero fzero = refl
eqA₄₃ₚ1 fzero fzero (fsuc fzero) = refl
eqA₄₃ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ1 fzero (fsuc fzero) fzero = refl
eqA₄₃ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ1 (fsuc fzero) fzero fzero = refl
eqA₄₃ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₃ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₃ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₄₃ₚ1 (C₄₃ₚ1 k)) R̂₄₃ₚ1) i j ≡ (B₆ k i j)
eqB₄₃ₚ1 fzero fzero fzero = refl
eqB₄₃ₚ1 fzero fzero (fsuc fzero) = refl
eqB₄₃ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ1 fzero (fsuc fzero) fzero = refl
eqB₄₃ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ1 (fsuc fzero) fzero fzero = refl
eqB₄₃ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₃ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₃ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₃ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₚ1 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₚ1 {r} ρ = V₆-bound r (transport-mat C₄₃ₚ1 L̂₄₃ₚ1 R̂₄₃ₚ1 B₆ eqB₄₃ₚ1 (to-basis C₄₃ₚ1 (leaf-coef B₄₃ A₄₃ₚ1 C₄₃ₚ1 eqA₄₃ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 14 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₃ₚ1 : Fin 1 → Fin 13
Sel₄₃ₚ1 fzero = (fsuc fzero)
o₄₃ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₃ₚ1 q ≡ i)) → sumFin (λ k → (A₄₃ₚ1 c k) ⊗ (ω₄₃ i k)) ≡ T₀
o₄₃ₚ1 fzero .(Sel₄₃ₚ1 fzero) (fzero , refl) = refl
o₄₃ₚ1 (fsuc fzero) .(Sel₄₃ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₃ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₃ₚ1 (s q)) → 11 ≤ m + 6 → BT 13 11 3 ω₄₃ (Pos 3) (Out 3) T₄₃ (suc j) p b
lf₄₃ₚ1 pos pos-inj s pick h =
  leaf′ A₄₃ₚ1 pos pos-inj (λ q → Sel₄₃ₚ1 (s q)) pick (λ c q → o₄₃ₚ1 c (Sel₄₃ₚ1 (s q)) (s q , refl)) 6 hyp₄₃ₚ1 h

--   块 2: 目标轨道 12（flatten, 界 9）, 见证 q_l = 101010001, q_t = 000000000, s_r = 200020002（无转置）
L₄₃ₚ2 : Mat₃
L₄₃ₚ2 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₃ₚ2 : Mat₃
R₄₃ₚ2 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₃ₚ2 : Mat₃
L̂₄₃ₚ2 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₃ₚ2 : Mat₃
R̂₄₃ₚ2 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₃ₚ2 : Fin 2 → Mat₃
C₄₃ₚ2 k = (mm₃ L₄₃ₚ2 (mm₃ (B₁₂ k) R₄₃ₚ2))
A₄₃ₚ2 : Fin 2 → Fin 3 → Trit
A₄₃ₚ2 fzero = vec₃ T₁ T₀ T₁
A₄₃ₚ2 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₄₃ₚ2 : ∀ k i j → sumFin (λ l → (A₄₃ₚ2 k l) ⊗ (B₄₃ l i j)) ≡ (C₄₃ₚ2 k i j)
eqA₄₃ₚ2 fzero fzero fzero = refl
eqA₄₃ₚ2 fzero fzero (fsuc fzero) = refl
eqA₄₃ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ2 fzero (fsuc fzero) fzero = refl
eqA₄₃ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ2 (fsuc fzero) fzero fzero = refl
eqA₄₃ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₃ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₃ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₄₃ₚ2 (C₄₃ₚ2 k)) R̂₄₃ₚ2) i j ≡ (B₁₂ k i j)
eqB₄₃ₚ2 fzero fzero fzero = refl
eqB₄₃ₚ2 fzero fzero (fsuc fzero) = refl
eqB₄₃ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ2 fzero (fsuc fzero) fzero = refl
eqB₄₃ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ2 (fsuc fzero) fzero fzero = refl
eqB₄₃ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₃ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₃ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₃ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₚ2 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₚ2 {r} ρ = V₁₂-bound r (transport-mat C₄₃ₚ2 L̂₄₃ₚ2 R̂₄₃ₚ2 B₁₂ eqB₄₃ₚ2 (to-basis C₄₃ₚ2 (leaf-coef B₄₃ A₄₃ₚ2 C₄₃ₚ2 eqA₄₃ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 10 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₃ₚ2 : Fin 1 → Fin 13
Sel₄₃ₚ2 fzero = (fsuc (fsuc fzero))
o₄₃ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₃ₚ2 q ≡ i)) → sumFin (λ k → (A₄₃ₚ2 c k) ⊗ (ω₄₃ i k)) ≡ T₀
o₄₃ₚ2 fzero .(Sel₄₃ₚ2 fzero) (fzero , refl) = refl
o₄₃ₚ2 (fsuc fzero) .(Sel₄₃ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₃ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₃ₚ2 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₃ (Pos 3) (Out 3) T₄₃ (suc j) p b
lf₄₃ₚ2 pos pos-inj s pick h =
  leaf′ A₄₃ₚ2 pos pos-inj (λ q → Sel₄₃ₚ2 (s q)) pick (λ c q → o₄₃ₚ2 c (Sel₄₃ₚ2 (s q)) (s q , refl)) 9 hyp₄₃ₚ2 h

--   块 3: 目标轨道 12（flatten, 界 9）, 见证 q_l = 201010001, q_t = 000000000, s_r = 200020002（无转置）
L₄₃ₚ3 : Mat₃
L₄₃ₚ3 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₃ₚ3 : Mat₃
R₄₃ₚ3 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₃ₚ3 : Mat₃
L̂₄₃ₚ3 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₃ₚ3 : Mat₃
R̂₄₃ₚ3 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₃ₚ3 : Fin 2 → Mat₃
C₄₃ₚ3 k = (mm₃ L₄₃ₚ3 (mm₃ (B₁₂ k) R₄₃ₚ3))
A₄₃ₚ3 : Fin 2 → Fin 3 → Trit
A₄₃ₚ3 fzero = vec₃ T₂ T₀ T₁
A₄₃ₚ3 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₄₃ₚ3 : ∀ k i j → sumFin (λ l → (A₄₃ₚ3 k l) ⊗ (B₄₃ l i j)) ≡ (C₄₃ₚ3 k i j)
eqA₄₃ₚ3 fzero fzero fzero = refl
eqA₄₃ₚ3 fzero fzero (fsuc fzero) = refl
eqA₄₃ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ3 fzero (fsuc fzero) fzero = refl
eqA₄₃ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ3 (fsuc fzero) fzero fzero = refl
eqA₄₃ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₃ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₃ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₄₃ₚ3 (C₄₃ₚ3 k)) R̂₄₃ₚ3) i j ≡ (B₁₂ k i j)
eqB₄₃ₚ3 fzero fzero fzero = refl
eqB₄₃ₚ3 fzero fzero (fsuc fzero) = refl
eqB₄₃ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ3 fzero (fsuc fzero) fzero = refl
eqB₄₃ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ3 (fsuc fzero) fzero fzero = refl
eqB₄₃ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₃ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₃ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₃ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₚ3 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₚ3 {r} ρ = V₁₂-bound r (transport-mat C₄₃ₚ3 L̂₄₃ₚ3 R̂₄₃ₚ3 B₁₂ eqB₄₃ₚ3 (to-basis C₄₃ₚ3 (leaf-coef B₄₃ A₄₃ₚ3 C₄₃ₚ3 eqA₄₃ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 8 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₃ₚ3 : Fin 1 → Fin 13
Sel₄₃ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₄₃ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₃ₚ3 q ≡ i)) → sumFin (λ k → (A₄₃ₚ3 c k) ⊗ (ω₄₃ i k)) ≡ T₀
o₄₃ₚ3 fzero .(Sel₄₃ₚ3 fzero) (fzero , refl) = refl
o₄₃ₚ3 (fsuc fzero) .(Sel₄₃ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₃ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₃ₚ3 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₃ (Pos 3) (Out 3) T₄₃ (suc j) p b
lf₄₃ₚ3 pos pos-inj s pick h =
  leaf′ A₄₃ₚ3 pos pos-inj (λ q → Sel₄₃ₚ3 (s q)) pick (λ c q → o₄₃ₚ3 c (Sel₄₃ₚ3 (s q)) (s q , refl)) 9 hyp₄₃ₚ3 h

--   块 4: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100010001, q_t = 100000000, s_r = 002202020（有转置）
L₄₃ₚ4 : Mat₃
L₄₃ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₃ₚ4 : Mat₃
R₄₃ₚ4 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₃ₚ4 : Mat₃
L̂₄₃ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₃ₚ4 : Mat₃
R̂₄₃ₚ4 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₃ₚ4 : Fin 2 → Mat₃
C₄₃ₚ4 k = (tr₃ (mm₃ L₄₃ₚ4 (mm₃ (B₇ k) R₄₃ₚ4)))
A₄₃ₚ4 : Fin 2 → Fin 3 → Trit
A₄₃ₚ4 fzero = vec₃ T₁ T₀ T₂
A₄₃ₚ4 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₃ₚ4 : ∀ k i j → sumFin (λ l → (A₄₃ₚ4 k l) ⊗ (B₄₃ l i j)) ≡ (C₄₃ₚ4 k i j)
eqA₄₃ₚ4 fzero fzero fzero = refl
eqA₄₃ₚ4 fzero fzero (fsuc fzero) = refl
eqA₄₃ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ4 fzero (fsuc fzero) fzero = refl
eqA₄₃ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ4 (fsuc fzero) fzero fzero = refl
eqA₄₃ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₃ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₃ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₄₃ₚ4 (tr₃ (C₄₃ₚ4 k))) R̂₄₃ₚ4) i j ≡ (B₇ k i j)
eqB₄₃ₚ4 fzero fzero fzero = refl
eqB₄₃ₚ4 fzero fzero (fsuc fzero) = refl
eqB₄₃ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ4 fzero (fsuc fzero) fzero = refl
eqB₄₃ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ4 (fsuc fzero) fzero fzero = refl
eqB₄₃ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₃ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₃ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₃ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₚ4 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₚ4 {r} ρ = V₇-bound r (transport-matᵀ C₄₃ₚ4 L̂₄₃ₚ4 R̂₄₃ₚ4 B₇ eqB₄₃ₚ4 (to-basis C₄₃ₚ4 (leaf-coef B₄₃ A₄₃ₚ4 C₄₃ₚ4 eqA₄₃ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 25 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₃ₚ4 : Fin 1 → Fin 13
Sel₄₃ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₄₃ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₃ₚ4 q ≡ i)) → sumFin (λ k → (A₄₃ₚ4 c k) ⊗ (ω₄₃ i k)) ≡ T₀
o₄₃ₚ4 fzero .(Sel₄₃ₚ4 fzero) (fzero , refl) = refl
o₄₃ₚ4 (fsuc fzero) .(Sel₄₃ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₃ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₃ₚ4 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₃ (Pos 3) (Out 3) T₄₃ (suc j) p b
lf₄₃ₚ4 pos pos-inj s pick h =
  leaf′ A₄₃ₚ4 pos pos-inj (λ q → Sel₄₃ₚ4 (s q)) pick (λ c q → o₄₃ₚ4 c (Sel₄₃ₚ4 (s q)) (s q , refl)) 9 hyp₄₃ₚ4 h

--   块 5: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100001010, q_t = 000000000, s_r = 020200002（无转置）
L₄₃ₚ5 : Mat₃
L₄₃ₚ5 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₃ₚ5 : Mat₃
R₄₃ₚ5 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₃ₚ5 : Mat₃
L̂₄₃ₚ5 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₃ₚ5 : Mat₃
R̂₄₃ₚ5 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₃ₚ5 : Fin 2 → Mat₃
C₄₃ₚ5 k = (mm₃ L₄₃ₚ5 (mm₃ (B₁₄ k) R₄₃ₚ5))
A₄₃ₚ5 : Fin 2 → Fin 3 → Trit
A₄₃ₚ5 fzero = vec₃ T₁ T₂ T₀
A₄₃ₚ5 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₄₃ₚ5 : ∀ k i j → sumFin (λ l → (A₄₃ₚ5 k l) ⊗ (B₄₃ l i j)) ≡ (C₄₃ₚ5 k i j)
eqA₄₃ₚ5 fzero fzero fzero = refl
eqA₄₃ₚ5 fzero fzero (fsuc fzero) = refl
eqA₄₃ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ5 fzero (fsuc fzero) fzero = refl
eqA₄₃ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ5 (fsuc fzero) fzero fzero = refl
eqA₄₃ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₃ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₃ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₄₃ₚ5 (C₄₃ₚ5 k)) R̂₄₃ₚ5) i j ≡ (B₁₄ k i j)
eqB₄₃ₚ5 fzero fzero fzero = refl
eqB₄₃ₚ5 fzero fzero (fsuc fzero) = refl
eqB₄₃ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ5 fzero (fsuc fzero) fzero = refl
eqB₄₃ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ5 (fsuc fzero) fzero fzero = refl
eqB₄₃ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₃ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₃ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₃ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₚ5 c k) ⊗ (T₄₃ k y z))) r → 10 ≤ r
hyp₄₃ₚ5 {r} ρ = V₁₄-bound r (transport-mat C₄₃ₚ5 L̂₄₃ₚ5 R̂₄₃ₚ5 B₁₄ eqB₄₃ₚ5 (to-basis C₄₃ₚ5 (leaf-coef B₄₃ A₄₃ₚ5 C₄₃ₚ5 eqA₄₃ₚ5 ρ)))

--   这一块的叶子用到的候选编号（升序）[5], 叶子 25 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₃ₚ5 : Fin 1 → Fin 13
Sel₄₃ₚ5 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
o₄₃ₚ5 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₃ₚ5 q ≡ i)) → sumFin (λ k → (A₄₃ₚ5 c k) ⊗ (ω₄₃ i k)) ≡ T₀
o₄₃ₚ5 fzero .(Sel₄₃ₚ5 fzero) (fzero , refl) = refl
o₄₃ₚ5 (fsuc fzero) .(Sel₄₃ₚ5 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₃ₚ5 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₃ₚ5 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₄₃ (Pos 3) (Out 3) T₄₃ (suc j) p b
lf₄₃ₚ5 pos pos-inj s pick h =
  leaf′ A₄₃ₚ5 pos pos-inj (λ q → Sel₄₃ₚ5 (s q)) pick (λ c q → o₄₃ₚ5 c (Sel₄₃ₚ5 (s q)) (s q , refl)) 10 hyp₄₃ₚ5 h

--   块 6: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100001010, q_t = 000000000, s_r = 020100002（无转置）
L₄₃ₚ6 : Mat₃
L₄₃ₚ6 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₃ₚ6 : Mat₃
R₄₃ₚ6 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₃ₚ6 : Mat₃
L̂₄₃ₚ6 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₃ₚ6 : Mat₃
R̂₄₃ₚ6 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₃ₚ6 : Fin 2 → Mat₃
C₄₃ₚ6 k = (mm₃ L₄₃ₚ6 (mm₃ (B₁₄ k) R₄₃ₚ6))
A₄₃ₚ6 : Fin 2 → Fin 3 → Trit
A₄₃ₚ6 fzero = vec₃ T₁ T₁ T₀
A₄₃ₚ6 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₄₃ₚ6 : ∀ k i j → sumFin (λ l → (A₄₃ₚ6 k l) ⊗ (B₄₃ l i j)) ≡ (C₄₃ₚ6 k i j)
eqA₄₃ₚ6 fzero fzero fzero = refl
eqA₄₃ₚ6 fzero fzero (fsuc fzero) = refl
eqA₄₃ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ6 fzero (fsuc fzero) fzero = refl
eqA₄₃ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ6 (fsuc fzero) fzero fzero = refl
eqA₄₃ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₃ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₃ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₄₃ₚ6 (C₄₃ₚ6 k)) R̂₄₃ₚ6) i j ≡ (B₁₄ k i j)
eqB₄₃ₚ6 fzero fzero fzero = refl
eqB₄₃ₚ6 fzero fzero (fsuc fzero) = refl
eqB₄₃ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ6 fzero (fsuc fzero) fzero = refl
eqB₄₃ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ6 (fsuc fzero) fzero fzero = refl
eqB₄₃ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₃ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₃ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₃ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₚ6 c k) ⊗ (T₄₃ k y z))) r → 10 ≤ r
hyp₄₃ₚ6 {r} ρ = V₁₄-bound r (transport-mat C₄₃ₚ6 L̂₄₃ₚ6 R̂₄₃ₚ6 B₁₄ eqB₄₃ₚ6 (to-basis C₄₃ₚ6 (leaf-coef B₄₃ A₄₃ₚ6 C₄₃ₚ6 eqA₄₃ₚ6 ρ)))

--   这一块的叶子用到的候选编号（升序）[6], 叶子 25 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₃ₚ6 : Fin 1 → Fin 13
Sel₄₃ₚ6 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
o₄₃ₚ6 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₃ₚ6 q ≡ i)) → sumFin (λ k → (A₄₃ₚ6 c k) ⊗ (ω₄₃ i k)) ≡ T₀
o₄₃ₚ6 fzero .(Sel₄₃ₚ6 fzero) (fzero , refl) = refl
o₄₃ₚ6 (fsuc fzero) .(Sel₄₃ₚ6 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₃ₚ6 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₃ₚ6 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₄₃ (Pos 3) (Out 3) T₄₃ (suc j) p b
lf₄₃ₚ6 pos pos-inj s pick h =
  leaf′ A₄₃ₚ6 pos pos-inj (λ q → Sel₄₃ₚ6 (s q)) pick (λ c q → o₄₃ₚ6 c (Sel₄₃ₚ6 (s q)) (s q , refl)) 10 hyp₄₃ₚ6 h

--   块 7: 目标轨道 12（flatten, 界 9）, 见证 q_l = 001010100, q_t = 000000000, s_r = 102020200（无转置）
L₄₃ₚ7 : Mat₃
L₄₃ₚ7 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₄₃ₚ7 : Mat₃
R₄₃ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₃ₚ7 : Mat₃
L̂₄₃ₚ7 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₄₃ₚ7 : Mat₃
R̂₄₃ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₄₃ₚ7 : Fin 2 → Mat₃
C₄₃ₚ7 k = (mm₃ L₄₃ₚ7 (mm₃ (B₁₂ k) R₄₃ₚ7))
A₄₃ₚ7 : Fin 2 → Fin 3 → Trit
A₄₃ₚ7 fzero = vec₃ T₀ T₁ T₁
A₄₃ₚ7 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₃ₚ7 : ∀ k i j → sumFin (λ l → (A₄₃ₚ7 k l) ⊗ (B₄₃ l i j)) ≡ (C₄₃ₚ7 k i j)
eqA₄₃ₚ7 fzero fzero fzero = refl
eqA₄₃ₚ7 fzero fzero (fsuc fzero) = refl
eqA₄₃ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ7 fzero (fsuc fzero) fzero = refl
eqA₄₃ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ7 (fsuc fzero) fzero fzero = refl
eqA₄₃ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₃ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₃ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₄₃ₚ7 (C₄₃ₚ7 k)) R̂₄₃ₚ7) i j ≡ (B₁₂ k i j)
eqB₄₃ₚ7 fzero fzero fzero = refl
eqB₄₃ₚ7 fzero fzero (fsuc fzero) = refl
eqB₄₃ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ7 fzero (fsuc fzero) fzero = refl
eqB₄₃ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ7 (fsuc fzero) fzero fzero = refl
eqB₄₃ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₃ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₃ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₃ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₚ7 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₚ7 {r} ρ = V₁₂-bound r (transport-mat C₄₃ₚ7 L̂₄₃ₚ7 R̂₄₃ₚ7 B₁₂ eqB₄₃ₚ7 (to-basis C₄₃ₚ7 (leaf-coef B₄₃ A₄₃ₚ7 C₄₃ₚ7 eqA₄₃ₚ7 ρ)))


--   块 8: 目标轨道 15（flatten, 界 9）, 见证 q_l = 101001010, q_t = 000000000, s_r = 020200102（无转置）
L₄₃ₚ8 : Mat₃
L₄₃ₚ8 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₃ₚ8 : Mat₃
R₄₃ₚ8 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₃ₚ8 : Mat₃
L̂₄₃ₚ8 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₃ₚ8 : Mat₃
R̂₄₃ₚ8 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₃ₚ8 : Fin 2 → Mat₃
C₄₃ₚ8 k = (mm₃ L₄₃ₚ8 (mm₃ (B₁₅ k) R₄₃ₚ8))
A₄₃ₚ8 : Fin 2 → Fin 3 → Trit
A₄₃ₚ8 fzero = vec₃ T₁ T₂ T₀
A₄₃ₚ8 (fsuc fzero) = vec₃ T₁ T₀ T₁
eqA₄₃ₚ8 : ∀ k i j → sumFin (λ l → (A₄₃ₚ8 k l) ⊗ (B₄₃ l i j)) ≡ (C₄₃ₚ8 k i j)
eqA₄₃ₚ8 fzero fzero fzero = refl
eqA₄₃ₚ8 fzero fzero (fsuc fzero) = refl
eqA₄₃ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ8 fzero (fsuc fzero) fzero = refl
eqA₄₃ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ8 (fsuc fzero) fzero fzero = refl
eqA₄₃ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₃ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₃ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₄₃ₚ8 (C₄₃ₚ8 k)) R̂₄₃ₚ8) i j ≡ (B₁₅ k i j)
eqB₄₃ₚ8 fzero fzero fzero = refl
eqB₄₃ₚ8 fzero fzero (fsuc fzero) = refl
eqB₄₃ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ8 fzero (fsuc fzero) fzero = refl
eqB₄₃ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ8 (fsuc fzero) fzero fzero = refl
eqB₄₃ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₃ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₃ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₃ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₚ8 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₚ8 {r} ρ = V₁₅-bound r (transport-mat C₄₃ₚ8 L̂₄₃ₚ8 R̂₄₃ₚ8 B₁₅ eqB₄₃ₚ8 (to-basis C₄₃ₚ8 (leaf-coef B₄₃ A₄₃ₚ8 C₄₃ₚ8 eqA₄₃ₚ8 ρ)))

--   这一块的叶子用到的候选编号（升序）[8], 叶子 8 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₃ₚ8 : Fin 1 → Fin 13
Sel₄₃ₚ8 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
o₄₃ₚ8 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₃ₚ8 q ≡ i)) → sumFin (λ k → (A₄₃ₚ8 c k) ⊗ (ω₄₃ i k)) ≡ T₀
o₄₃ₚ8 fzero .(Sel₄₃ₚ8 fzero) (fzero , refl) = refl
o₄₃ₚ8 (fsuc fzero) .(Sel₄₃ₚ8 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₃ₚ8 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₃ₚ8 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₃ (Pos 3) (Out 3) T₄₃ (suc j) p b
lf₄₃ₚ8 pos pos-inj s pick h =
  leaf′ A₄₃ₚ8 pos pos-inj (λ q → Sel₄₃ₚ8 (s q)) pick (λ c q → o₄₃ₚ8 c (Sel₄₃ₚ8 (s q)) (s q , refl)) 9 hyp₄₃ₚ8 h

--   块 9: 目标轨道 15（flatten, 界 9）, 见证 q_l = 201001010, q_t = 000000000, s_r = 020200102（无转置）
L₄₃ₚ9 : Mat₃
L₄₃ₚ9 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₃ₚ9 : Mat₃
R₄₃ₚ9 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₃ₚ9 : Mat₃
L̂₄₃ₚ9 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₃ₚ9 : Mat₃
R̂₄₃ₚ9 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₃ₚ9 : Fin 2 → Mat₃
C₄₃ₚ9 k = (mm₃ L₄₃ₚ9 (mm₃ (B₁₅ k) R₄₃ₚ9))
A₄₃ₚ9 : Fin 2 → Fin 3 → Trit
A₄₃ₚ9 fzero = vec₃ T₂ T₂ T₀
A₄₃ₚ9 (fsuc fzero) = vec₃ T₂ T₀ T₁
eqA₄₃ₚ9 : ∀ k i j → sumFin (λ l → (A₄₃ₚ9 k l) ⊗ (B₄₃ l i j)) ≡ (C₄₃ₚ9 k i j)
eqA₄₃ₚ9 fzero fzero fzero = refl
eqA₄₃ₚ9 fzero fzero (fsuc fzero) = refl
eqA₄₃ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ9 fzero (fsuc fzero) fzero = refl
eqA₄₃ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ9 (fsuc fzero) fzero fzero = refl
eqA₄₃ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₃ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₃ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₄₃ₚ9 (C₄₃ₚ9 k)) R̂₄₃ₚ9) i j ≡ (B₁₅ k i j)
eqB₄₃ₚ9 fzero fzero fzero = refl
eqB₄₃ₚ9 fzero fzero (fsuc fzero) = refl
eqB₄₃ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ9 fzero (fsuc fzero) fzero = refl
eqB₄₃ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ9 (fsuc fzero) fzero fzero = refl
eqB₄₃ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₃ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₃ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₃ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₚ9 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₚ9 {r} ρ = V₁₅-bound r (transport-mat C₄₃ₚ9 L̂₄₃ₚ9 R̂₄₃ₚ9 B₁₅ eqB₄₃ₚ9 (to-basis C₄₃ₚ9 (leaf-coef B₄₃ A₄₃ₚ9 C₄₃ₚ9 eqA₄₃ₚ9 ρ)))


--   块 10: 目标轨道 12（flatten, 界 9）, 见证 q_l = 001010100, q_t = 000000000, s_r = 202010200（无转置）
L₄₃ₚ10 : Mat₃
L₄₃ₚ10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₄₃ₚ10 : Mat₃
R₄₃ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₃ₚ10 : Mat₃
L̂₄₃ₚ10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₄₃ₚ10 : Mat₃
R̂₄₃ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₄₃ₚ10 : Fin 2 → Mat₃
C₄₃ₚ10 k = (mm₃ L₄₃ₚ10 (mm₃ (B₁₂ k) R₄₃ₚ10))
A₄₃ₚ10 : Fin 2 → Fin 3 → Trit
A₄₃ₚ10 fzero = vec₃ T₀ T₁ T₂
A₄₃ₚ10 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₃ₚ10 : ∀ k i j → sumFin (λ l → (A₄₃ₚ10 k l) ⊗ (B₄₃ l i j)) ≡ (C₄₃ₚ10 k i j)
eqA₄₃ₚ10 fzero fzero fzero = refl
eqA₄₃ₚ10 fzero fzero (fsuc fzero) = refl
eqA₄₃ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ10 fzero (fsuc fzero) fzero = refl
eqA₄₃ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ10 (fsuc fzero) fzero fzero = refl
eqA₄₃ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₃ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₃ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₄₃ₚ10 (C₄₃ₚ10 k)) R̂₄₃ₚ10) i j ≡ (B₁₂ k i j)
eqB₄₃ₚ10 fzero fzero fzero = refl
eqB₄₃ₚ10 fzero fzero (fsuc fzero) = refl
eqB₄₃ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ10 fzero (fsuc fzero) fzero = refl
eqB₄₃ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ10 (fsuc fzero) fzero fzero = refl
eqB₄₃ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₃ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₃ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₃ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₚ10 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₚ10 {r} ρ = V₁₂-bound r (transport-mat C₄₃ₚ10 L̂₄₃ₚ10 R̂₄₃ₚ10 B₁₂ eqB₄₃ₚ10 (to-basis C₄₃ₚ10 (leaf-coef B₄₃ A₄₃ₚ10 C₄₃ₚ10 eqA₄₃ₚ10 ρ)))


--   块 11: 目标轨道 15（flatten, 界 9）, 见证 q_l = 201001010, q_t = 000000000, s_r = 020100202（无转置）
L₄₃ₚ11 : Mat₃
L₄₃ₚ11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₃ₚ11 : Mat₃
R₄₃ₚ11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₃ₚ11 : Mat₃
L̂₄₃ₚ11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₃ₚ11 : Mat₃
R̂₄₃ₚ11 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₃ₚ11 : Fin 2 → Mat₃
C₄₃ₚ11 k = (mm₃ L₄₃ₚ11 (mm₃ (B₁₅ k) R₄₃ₚ11))
A₄₃ₚ11 : Fin 2 → Fin 3 → Trit
A₄₃ₚ11 fzero = vec₃ T₂ T₁ T₀
A₄₃ₚ11 (fsuc fzero) = vec₃ T₂ T₀ T₁
eqA₄₃ₚ11 : ∀ k i j → sumFin (λ l → (A₄₃ₚ11 k l) ⊗ (B₄₃ l i j)) ≡ (C₄₃ₚ11 k i j)
eqA₄₃ₚ11 fzero fzero fzero = refl
eqA₄₃ₚ11 fzero fzero (fsuc fzero) = refl
eqA₄₃ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ11 fzero (fsuc fzero) fzero = refl
eqA₄₃ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ11 (fsuc fzero) fzero fzero = refl
eqA₄₃ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₃ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₃ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₄₃ₚ11 (C₄₃ₚ11 k)) R̂₄₃ₚ11) i j ≡ (B₁₅ k i j)
eqB₄₃ₚ11 fzero fzero fzero = refl
eqB₄₃ₚ11 fzero fzero (fsuc fzero) = refl
eqB₄₃ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ11 fzero (fsuc fzero) fzero = refl
eqB₄₃ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ11 (fsuc fzero) fzero fzero = refl
eqB₄₃ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₃ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₃ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₃ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₚ11 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₚ11 {r} ρ = V₁₅-bound r (transport-mat C₄₃ₚ11 L̂₄₃ₚ11 R̂₄₃ₚ11 B₁₅ eqB₄₃ₚ11 (to-basis C₄₃ₚ11 (leaf-coef B₄₃ A₄₃ₚ11 C₄₃ₚ11 eqA₄₃ₚ11 ρ)))


--   块 12: 目标轨道 15（flatten, 界 9）, 见证 q_l = 101001010, q_t = 000000000, s_r = 020100202（无转置）
L₄₃ₚ12 : Mat₃
L₄₃ₚ12 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₃ₚ12 : Mat₃
R₄₃ₚ12 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₃ₚ12 : Mat₃
L̂₄₃ₚ12 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₃ₚ12 : Mat₃
R̂₄₃ₚ12 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₃ₚ12 : Fin 2 → Mat₃
C₄₃ₚ12 k = (mm₃ L₄₃ₚ12 (mm₃ (B₁₅ k) R₄₃ₚ12))
A₄₃ₚ12 : Fin 2 → Fin 3 → Trit
A₄₃ₚ12 fzero = vec₃ T₁ T₁ T₀
A₄₃ₚ12 (fsuc fzero) = vec₃ T₁ T₀ T₁
eqA₄₃ₚ12 : ∀ k i j → sumFin (λ l → (A₄₃ₚ12 k l) ⊗ (B₄₃ l i j)) ≡ (C₄₃ₚ12 k i j)
eqA₄₃ₚ12 fzero fzero fzero = refl
eqA₄₃ₚ12 fzero fzero (fsuc fzero) = refl
eqA₄₃ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ12 fzero (fsuc fzero) fzero = refl
eqA₄₃ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ12 (fsuc fzero) fzero fzero = refl
eqA₄₃ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₃ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₃ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₃ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₃ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₃ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₃ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₄₃ₚ12 (C₄₃ₚ12 k)) R̂₄₃ₚ12) i j ≡ (B₁₅ k i j)
eqB₄₃ₚ12 fzero fzero fzero = refl
eqB₄₃ₚ12 fzero fzero (fsuc fzero) = refl
eqB₄₃ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ12 fzero (fsuc fzero) fzero = refl
eqB₄₃ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ12 (fsuc fzero) fzero fzero = refl
eqB₄₃ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₃ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₃ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₃ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₃ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₃ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₃ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₃ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₚ12 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₚ12 {r} ρ = V₁₅-bound r (transport-mat C₄₃ₚ12 L̂₄₃ₚ12 R̂₄₃ₚ12 B₁₅ eqB₄₃ₚ12 (to-basis C₄₃ₚ12 (leaf-coef B₄₃ A₄₃ₚ12 C₄₃ₚ12 eqA₄₃ₚ12 ρ)))


-- 叶子（570 片: 直线 167、平面 403）: 路径、mask 选中的格（证书从最早的一格数起; 内核的 path-nth 从最新数起, 所以格取 n−1−格）
--   叶 0: 路径 (0, 0), 选格 [0, 1], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ0 : Fin 2 → Fin 1
s₄₃ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1: 路径 (1, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ1 : Fin 2 → Fin 1
s₄₃ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2: 路径 (1, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ2 : Fin 2 → Fin 1
s₄₃ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 3: 路径 (1, 1, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ3 : Fin 2 → Fin 1
s₄₃ₗ3 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 4: 路径 (1, 1, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ4 : Fin 2 → Fin 1
s₄₃ₗ4 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 5: 路径 (1, 1, 1, 1, 1), 选格 [0, 1, 2, 3, 4], 平面, 块 1; 证书: 轨道 6（flatten, 6）
M₄₃ₗ5 : Fin 5 → Fin 5
M₄₃ₗ5 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ5 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ5 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ5 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ5 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₄₃ₗ5 : Fin 5 → Fin 1
s₄₃ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₄₃ₗ5-inj : ∀ q q′ → M₄₃ₗ5 q ≡ M₄₃ₗ5 q′ → q ≡ q′
M₄₃ₗ5-inj fzero fzero refl = refl
M₄₃ₗ5-inj fzero (fsuc fzero) ()
M₄₃ₗ5-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ5-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ5-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ5-inj (fsuc fzero) fzero ()
M₄₃ₗ5-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ5-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ5-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ5-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ5-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ5-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ5-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ5-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ5-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ5-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ5-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ5-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ5-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ5-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ5-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ5-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ5-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ5-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ5-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 6: 路径 (2, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ6 : Fin 2 → Fin 1
s₄₃ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 7: 路径 (2, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ7 : Fin 2 → Fin 1
s₄₃ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 8: 路径 (2, 1, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ8 : Fin 2 → Fin 1
s₄₃ₗ8 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 9: 路径 (2, 1, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ9 : Fin 2 → Fin 1
s₄₃ₗ9 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 10: 路径 (2, 1, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ10 : Fin 2 → Fin 1
s₄₃ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 11: 路径 (2, 1, 1, 1, 1, 1), 选格 [1, 2, 3, 4, 5], 平面, 块 1; 证书: 轨道 6（flatten, 6）
M₄₃ₗ11 : Fin 5 → Fin 6
M₄₃ₗ11 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ11 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ11 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ11 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ11 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₄₃ₗ11 : Fin 5 → Fin 1
s₄₃ₗ11 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₄₃ₗ11-inj : ∀ q q′ → M₄₃ₗ11 q ≡ M₄₃ₗ11 q′ → q ≡ q′
M₄₃ₗ11-inj fzero fzero refl = refl
M₄₃ₗ11-inj fzero (fsuc fzero) ()
M₄₃ₗ11-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ11-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ11-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ11-inj (fsuc fzero) fzero ()
M₄₃ₗ11-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ11-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ11-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ11-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ11-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ11-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ11-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ11-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ11-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ11-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 12: 路径 (2, 2), 选格 [0, 1], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ12 : Fin 2 → Fin 1
s₄₃ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 13: 路径 (3, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ13 : Fin 2 → Fin 1
s₄₃ₗ13 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 14: 路径 (3, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ14 : Fin 2 → Fin 1
s₄₃ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 15: 路径 (3, 1, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ15 : Fin 2 → Fin 1
s₄₃ₗ15 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 16: 路径 (3, 1, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ16 : Fin 2 → Fin 1
s₄₃ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 17: 路径 (3, 1, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ17 : Fin 2 → Fin 1
s₄₃ₗ17 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 18: 路径 (3, 1, 1, 1, 1, 1), 选格 [1, 2, 3, 4, 5], 平面, 块 1; 证书: 轨道 6（flatten, 6）
M₄₃ₗ18 : Fin 5 → Fin 6
M₄₃ₗ18 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ18 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ18 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ18 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ18 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₄₃ₗ18 : Fin 5 → Fin 1
s₄₃ₗ18 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₄₃ₗ18-inj : ∀ q q′ → M₄₃ₗ18 q ≡ M₄₃ₗ18 q′ → q ≡ q′
M₄₃ₗ18-inj fzero fzero refl = refl
M₄₃ₗ18-inj fzero (fsuc fzero) ()
M₄₃ₗ18-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ18-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ18-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ18-inj (fsuc fzero) fzero ()
M₄₃ₗ18-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ18-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ18-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ18-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ18-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ18-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ18-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ18-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ18-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ18-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ18-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ18-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ18-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ18-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ18-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ18-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ18-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ18-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ18-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 19: 路径 (3, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ19 : Fin 2 → Fin 1
s₄₃ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 20: 路径 (3, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ20 : Fin 2 → Fin 1
s₄₃ₗ20 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 21: 路径 (3, 2, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ21 : Fin 2 → Fin 1
s₄₃ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 22: 路径 (3, 2, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ22 : Fin 2 → Fin 1
s₄₃ₗ22 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 23: 路径 (3, 2, 1, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ23 : Fin 2 → Fin 1
s₄₃ₗ23 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 24: 路径 (3, 2, 1, 1, 1, 1, 1), 选格 [2, 3, 4, 5, 6], 平面, 块 1; 证书: 轨道 6（flatten, 6）
M₄₃ₗ24 : Fin 5 → Fin 7
M₄₃ₗ24 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ24 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ24 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ24 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ24 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₄₃ₗ24 : Fin 5 → Fin 1
s₄₃ₗ24 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₄₃ₗ24-inj : ∀ q q′ → M₄₃ₗ24 q ≡ M₄₃ₗ24 q′ → q ≡ q′
M₄₃ₗ24-inj fzero fzero refl = refl
M₄₃ₗ24-inj fzero (fsuc fzero) ()
M₄₃ₗ24-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ24-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ24-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ24-inj (fsuc fzero) fzero ()
M₄₃ₗ24-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ24-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ24-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ24-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ24-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ24-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ24-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ24-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ24-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ24-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ24-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ24-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ24-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ24-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ24-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ24-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ24-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ24-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ24-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 25: 路径 (3, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ25 : Fin 2 → Fin 1
s₄₃ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 26: 路径 (3, 3), 选格 [0, 1], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ26 : Fin 2 → Fin 1
s₄₃ₗ26 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 27: 路径 (4, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ27 : Fin 2 → Fin 1
s₄₃ₗ27 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 28: 路径 (4, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ28 : Fin 2 → Fin 1
s₄₃ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 29: 路径 (4, 1, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ29 : Fin 2 → Fin 1
s₄₃ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 30: 路径 (4, 1, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ30 : Fin 2 → Fin 1
s₄₃ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 31: 路径 (4, 1, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ31 : Fin 2 → Fin 1
s₄₃ₗ31 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 32: 路径 (4, 1, 1, 1, 1, 1), 选格 [1, 2, 3, 4, 5], 平面, 块 1; 证书: 轨道 6（flatten, 6）
M₄₃ₗ32 : Fin 5 → Fin 6
M₄₃ₗ32 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ32 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ32 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ32 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ32 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₄₃ₗ32 : Fin 5 → Fin 1
s₄₃ₗ32 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₄₃ₗ32-inj : ∀ q q′ → M₄₃ₗ32 q ≡ M₄₃ₗ32 q′ → q ≡ q′
M₄₃ₗ32-inj fzero fzero refl = refl
M₄₃ₗ32-inj fzero (fsuc fzero) ()
M₄₃ₗ32-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ32-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ32-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ32-inj (fsuc fzero) fzero ()
M₄₃ₗ32-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ32-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ32-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ32-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ32-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ32-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ32-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ32-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ32-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ32-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ32-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ32-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ32-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ32-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ32-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ32-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ32-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ32-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ32-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 33: 路径 (4, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ33 : Fin 2 → Fin 1
s₄₃ₗ33 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 34: 路径 (4, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ34 : Fin 2 → Fin 1
s₄₃ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 35: 路径 (4, 2, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ35 : Fin 2 → Fin 1
s₄₃ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 36: 路径 (4, 2, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ36 : Fin 2 → Fin 1
s₄₃ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 37: 路径 (4, 2, 1, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ37 : Fin 2 → Fin 1
s₄₃ₗ37 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 38: 路径 (4, 2, 1, 1, 1, 1, 1), 选格 [2, 3, 4, 5, 6], 平面, 块 1; 证书: 轨道 6（flatten, 6）
M₄₃ₗ38 : Fin 5 → Fin 7
M₄₃ₗ38 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ38 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ38 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ38 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ38 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₄₃ₗ38 : Fin 5 → Fin 1
s₄₃ₗ38 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₄₃ₗ38-inj : ∀ q q′ → M₄₃ₗ38 q ≡ M₄₃ₗ38 q′ → q ≡ q′
M₄₃ₗ38-inj fzero fzero refl = refl
M₄₃ₗ38-inj fzero (fsuc fzero) ()
M₄₃ₗ38-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ38-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ38-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ38-inj (fsuc fzero) fzero ()
M₄₃ₗ38-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ38-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ38-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ38-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ38-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ38-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ38-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ38-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ38-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ38-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ38-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ38-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ38-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ38-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ38-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ38-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ38-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ38-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ38-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 39: 路径 (4, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ39 : Fin 2 → Fin 1
s₄₃ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 40: 路径 (4, 3, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ40 : Fin 2 → Fin 1
s₄₃ₗ40 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 41: 路径 (4, 3, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ41 : Fin 2 → Fin 1
s₄₃ₗ41 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 42: 路径 (4, 3, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ42 : Fin 2 → Fin 1
s₄₃ₗ42 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 43: 路径 (4, 3, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ43 : Fin 2 → Fin 1
s₄₃ₗ43 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 44: 路径 (4, 3, 1, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ44 : Fin 2 → Fin 1
s₄₃ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 45: 路径 (4, 3, 1, 1, 1, 1, 1), 选格 [2, 3, 4, 5, 6], 平面, 块 1; 证书: 轨道 6（flatten, 6）
M₄₃ₗ45 : Fin 5 → Fin 7
M₄₃ₗ45 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ45 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ45 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ45 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ45 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₄₃ₗ45 : Fin 5 → Fin 1
s₄₃ₗ45 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₄₃ₗ45-inj : ∀ q q′ → M₄₃ₗ45 q ≡ M₄₃ₗ45 q′ → q ≡ q′
M₄₃ₗ45-inj fzero fzero refl = refl
M₄₃ₗ45-inj fzero (fsuc fzero) ()
M₄₃ₗ45-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ45-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ45-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ45-inj (fsuc fzero) fzero ()
M₄₃ₗ45-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ45-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ45-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ45-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ45-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ45-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ45-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ45-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ45-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ45-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ45-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ45-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ45-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ45-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ45-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ45-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ45-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ45-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ45-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 46: 路径 (4, 3, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ46 : Fin 2 → Fin 1
s₄₃ₗ46 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 47: 路径 (4, 3, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ47 : Fin 2 → Fin 1
s₄₃ₗ47 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 48: 路径 (4, 3, 2, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ48 : Fin 2 → Fin 1
s₄₃ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 49: 路径 (4, 3, 2, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ49 : Fin 2 → Fin 1
s₄₃ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 50: 路径 (4, 3, 2, 1, 1, 1, 1, 0, 0), 选格 [7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ50 : Fin 2 → Fin 1
s₄₃ₗ50 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 51: 路径 (4, 3, 2, 1, 1, 1, 1, 1), 选格 [3, 4, 5, 6, 7], 平面, 块 1; 证书: 轨道 6（flatten, 6）
M₄₃ₗ51 : Fin 5 → Fin 8
M₄₃ₗ51 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ51 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ51 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ51 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ51 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₄₃ₗ51 : Fin 5 → Fin 1
s₄₃ₗ51 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₄₃ₗ51-inj : ∀ q q′ → M₄₃ₗ51 q ≡ M₄₃ₗ51 q′ → q ≡ q′
M₄₃ₗ51-inj fzero fzero refl = refl
M₄₃ₗ51-inj fzero (fsuc fzero) ()
M₄₃ₗ51-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ51-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ51-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ51-inj (fsuc fzero) fzero ()
M₄₃ₗ51-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ51-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ51-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ51-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ51-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ51-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ51-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ51-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ51-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ51-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ51-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ51-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ51-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ51-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ51-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ51-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ51-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ51-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ51-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 52: 路径 (4, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ52 : Fin 2 → Fin 1
s₄₃ₗ52 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 53: 路径 (4, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ53 : Fin 2 → Fin 1
s₄₃ₗ53 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 54: 路径 (4, 4), 选格 [0, 1], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ54 : Fin 2 → Fin 1
s₄₃ₗ54 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 55: 路径 (5), 选格 [0], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ55 : Fin 1 → Fin 1
s₄₃ₗ55 = (λ { fzero → fzero })

--   叶 56: 路径 (6), 选格 [0], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ56 : Fin 1 → Fin 1
s₄₃ₗ56 = (λ { fzero → fzero })

--   叶 57: 路径 (7, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ57 : Fin 2 → Fin 1
s₄₃ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 58: 路径 (7, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ58 : Fin 2 → Fin 1
s₄₃ₗ58 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 59: 路径 (7, 1, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ59 : Fin 2 → Fin 1
s₄₃ₗ59 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 60: 路径 (7, 1, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ60 : Fin 2 → Fin 1
s₄₃ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 61: 路径 (7, 1, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ61 : Fin 2 → Fin 1
s₄₃ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 62: 路径 (7, 1, 1, 1, 1, 1), 选格 [1, 2, 3, 4, 5], 平面, 块 1; 证书: 轨道 6（flatten, 6）
M₄₃ₗ62 : Fin 5 → Fin 6
M₄₃ₗ62 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ62 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ62 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ62 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ62 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₄₃ₗ62 : Fin 5 → Fin 1
s₄₃ₗ62 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₄₃ₗ62-inj : ∀ q q′ → M₄₃ₗ62 q ≡ M₄₃ₗ62 q′ → q ≡ q′
M₄₃ₗ62-inj fzero fzero refl = refl
M₄₃ₗ62-inj fzero (fsuc fzero) ()
M₄₃ₗ62-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ62-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ62-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ62-inj (fsuc fzero) fzero ()
M₄₃ₗ62-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ62-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ62-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ62-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ62-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ62-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ62-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ62-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ62-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ62-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ62-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ62-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ62-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ62-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ62-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ62-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ62-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ62-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ62-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 63: 路径 (7, 2), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ63 : Fin 1 → Fin 3 → Trit
A₄₃ₗ63 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ63 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ63 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ63 fzero fzero = refl
orth₄₃ₗ63 fzero (fsuc fzero) = refl
hyp₄₃ₗ63 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ63 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ63 = line-bound≡ B₄₃ A₄₃ₗ63 9 refl

--   叶 64: 路径 (7, 3), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ64 : Fin 1 → Fin 3 → Trit
A₄₃ₗ64 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ64 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ64 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ64 fzero fzero = refl
orth₄₃ₗ64 fzero (fsuc fzero) = refl
hyp₄₃ₗ64 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ64 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ64 = line-bound≡ B₄₃ A₄₃ₗ64 9 refl

--   叶 65: 路径 (7, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ65 : Fin 2 → Fin 1
s₄₃ₗ65 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 66: 路径 (7, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ66 : Fin 2 → Fin 1
s₄₃ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 67: 路径 (7, 4, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ67 : Fin 2 → Fin 1
s₄₃ₗ67 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 68: 路径 (7, 4, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ68 : Fin 2 → Fin 1
s₄₃ₗ68 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 69: 路径 (7, 4, 1, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ69 : Fin 2 → Fin 1
s₄₃ₗ69 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 70: 路径 (7, 4, 1, 1, 1, 1, 1), 选格 [2, 3, 4, 5, 6], 平面, 块 1; 证书: 轨道 6（flatten, 6）
M₄₃ₗ70 : Fin 5 → Fin 7
M₄₃ₗ70 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ70 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ70 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ70 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ70 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₄₃ₗ70 : Fin 5 → Fin 1
s₄₃ₗ70 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₄₃ₗ70-inj : ∀ q q′ → M₄₃ₗ70 q ≡ M₄₃ₗ70 q′ → q ≡ q′
M₄₃ₗ70-inj fzero fzero refl = refl
M₄₃ₗ70-inj fzero (fsuc fzero) ()
M₄₃ₗ70-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ70-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ70-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ70-inj (fsuc fzero) fzero ()
M₄₃ₗ70-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ70-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ70-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ70-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ70-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ70-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ70-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ70-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ70-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ70-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ70-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ70-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ70-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ70-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ70-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ70-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ70-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ70-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ70-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 71: 路径 (7, 4, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ71 : Fin 1 → Fin 3 → Trit
A₄₃ₗ71 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ71 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ71 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ71 fzero fzero = refl
orth₄₃ₗ71 fzero (fsuc fzero) = refl
hyp₄₃ₗ71 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ71 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ71 = line-bound≡ B₄₃ A₄₃ₗ71 9 refl

--   叶 72: 路径 (7, 4, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ72 : Fin 1 → Fin 3 → Trit
A₄₃ₗ72 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ72 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ72 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ72 fzero fzero = refl
orth₄₃ₗ72 fzero (fsuc fzero) = refl
hyp₄₃ₗ72 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ72 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ72 = line-bound≡ B₄₃ A₄₃ₗ72 9 refl

--   叶 73: 路径 (7, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ73 : Fin 2 → Fin 1
s₄₃ₗ73 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 74: 路径 (7, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ74 : Fin 1 → Fin 1
s₄₃ₗ74 = (λ { fzero → fzero })

--   叶 75: 路径 (7, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ75 : Fin 1 → Fin 1
s₄₃ₗ75 = (λ { fzero → fzero })

--   叶 76: 路径 (7, 7), 选格 [0, 1], 平面, 块 7; 证书: 轨道 12（flatten, 9）
orth₄₃ₗ76 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ7 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ76 fzero fzero = refl
orth₄₃ₗ76 fzero (fsuc fzero) = refl
orth₄₃ₗ76 (fsuc fzero) fzero = refl
orth₄₃ₗ76 (fsuc fzero) (fsuc fzero) = refl

--   叶 77: 路径 (8, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ77 : Fin 2 → Fin 1
s₄₃ₗ77 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 78: 路径 (8, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ78 : Fin 2 → Fin 1
s₄₃ₗ78 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 79: 路径 (8, 1, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ79 : Fin 2 → Fin 1
s₄₃ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 80: 路径 (8, 1, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ80 : Fin 2 → Fin 1
s₄₃ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 81: 路径 (8, 1, 1, 1, 1), 选格 [0, 1, 2, 3, 4], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ81 : Fin 1 → Fin 3 → Trit
A₄₃ₗ81 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ81 : Fin 5 → Fin 5
M₄₃ₗ81 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ81 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ81 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ81 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ81 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ81 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ81 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ81 q)) k)) ≡ T₀
orth₄₃ₗ81 fzero fzero = refl
orth₄₃ₗ81 fzero (fsuc fzero) = refl
orth₄₃ₗ81 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ81 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ81 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ81-inj : ∀ q q′ → M₄₃ₗ81 q ≡ M₄₃ₗ81 q′ → q ≡ q′
M₄₃ₗ81-inj fzero fzero refl = refl
M₄₃ₗ81-inj fzero (fsuc fzero) ()
M₄₃ₗ81-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ81-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ81-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ81-inj (fsuc fzero) fzero ()
M₄₃ₗ81-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ81-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ81-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ81-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ81-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ81-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ81-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ81-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ81-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ81-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ81-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ81-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ81-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ81-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ81-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ81-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ81-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ81-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ81-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ81 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ81 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ81 = line-bound≡ B₄₃ A₄₃ₗ81 6 refl

--   叶 82: 路径 (8, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ82 : Fin 2 → Fin 1
s₄₃ₗ82 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 83: 路径 (8, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ83 : Fin 2 → Fin 1
s₄₃ₗ83 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 84: 路径 (8, 2, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ84 : Fin 2 → Fin 1
s₄₃ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 85: 路径 (8, 2, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ85 : Fin 2 → Fin 1
s₄₃ₗ85 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 86: 路径 (8, 2, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ86 : Fin 1 → Fin 3 → Trit
A₄₃ₗ86 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ86 : Fin 5 → Fin 6
M₄₃ₗ86 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ86 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ86 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ86 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ86 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ86 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ86 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ86 q)) k)) ≡ T₀
orth₄₃ₗ86 fzero fzero = refl
orth₄₃ₗ86 fzero (fsuc fzero) = refl
orth₄₃ₗ86 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ86 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ86 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ86-inj : ∀ q q′ → M₄₃ₗ86 q ≡ M₄₃ₗ86 q′ → q ≡ q′
M₄₃ₗ86-inj fzero fzero refl = refl
M₄₃ₗ86-inj fzero (fsuc fzero) ()
M₄₃ₗ86-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ86-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ86-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ86-inj (fsuc fzero) fzero ()
M₄₃ₗ86-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ86-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ86-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ86-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ86-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ86-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ86-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ86-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ86-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ86-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ86-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ86-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ86-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ86-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ86-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ86-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ86-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ86-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ86-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ86 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ86 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ86 = line-bound≡ B₄₃ A₄₃ₗ86 6 refl

--   叶 87: 路径 (8, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ87 : Fin 2 → Fin 1
s₄₃ₗ87 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 88: 路径 (8, 3), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ88 : Fin 1 → Fin 3 → Trit
A₄₃ₗ88 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ88 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ88 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ88 fzero fzero = refl
orth₄₃ₗ88 fzero (fsuc fzero) = refl
hyp₄₃ₗ88 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ88 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ88 = line-bound≡ B₄₃ A₄₃ₗ88 9 refl

--   叶 89: 路径 (8, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ89 : Fin 2 → Fin 1
s₄₃ₗ89 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 90: 路径 (8, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ90 : Fin 2 → Fin 1
s₄₃ₗ90 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 91: 路径 (8, 4, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ91 : Fin 2 → Fin 1
s₄₃ₗ91 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 92: 路径 (8, 4, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ92 : Fin 2 → Fin 1
s₄₃ₗ92 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 93: 路径 (8, 4, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ93 : Fin 1 → Fin 3 → Trit
A₄₃ₗ93 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ93 : Fin 5 → Fin 6
M₄₃ₗ93 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ93 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ93 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ93 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ93 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ93 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ93 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ93 q)) k)) ≡ T₀
orth₄₃ₗ93 fzero fzero = refl
orth₄₃ₗ93 fzero (fsuc fzero) = refl
orth₄₃ₗ93 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ93 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ93 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ93-inj : ∀ q q′ → M₄₃ₗ93 q ≡ M₄₃ₗ93 q′ → q ≡ q′
M₄₃ₗ93-inj fzero fzero refl = refl
M₄₃ₗ93-inj fzero (fsuc fzero) ()
M₄₃ₗ93-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ93-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ93-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ93-inj (fsuc fzero) fzero ()
M₄₃ₗ93-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ93-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ93-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ93-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ93-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ93-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ93-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ93-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ93-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ93-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ93-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ93-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ93-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ93-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ93-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ93-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ93-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ93-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ93-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ93 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ93 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ93 = line-bound≡ B₄₃ A₄₃ₗ93 6 refl

--   叶 94: 路径 (8, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ94 : Fin 2 → Fin 1
s₄₃ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 95: 路径 (8, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ95 : Fin 2 → Fin 1
s₄₃ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 96: 路径 (8, 4, 2, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ96 : Fin 2 → Fin 1
s₄₃ₗ96 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 97: 路径 (8, 4, 2, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ97 : Fin 2 → Fin 1
s₄₃ₗ97 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 98: 路径 (8, 4, 2, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ98 : Fin 1 → Fin 3 → Trit
A₄₃ₗ98 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ98 : Fin 5 → Fin 7
M₄₃ₗ98 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ98 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ98 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ98 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ98 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ98 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ98 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ98 q)) k)) ≡ T₀
orth₄₃ₗ98 fzero fzero = refl
orth₄₃ₗ98 fzero (fsuc fzero) = refl
orth₄₃ₗ98 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ98 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ98 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ98-inj : ∀ q q′ → M₄₃ₗ98 q ≡ M₄₃ₗ98 q′ → q ≡ q′
M₄₃ₗ98-inj fzero fzero refl = refl
M₄₃ₗ98-inj fzero (fsuc fzero) ()
M₄₃ₗ98-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ98-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ98-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ98-inj (fsuc fzero) fzero ()
M₄₃ₗ98-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ98-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ98-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ98-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ98-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ98-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ98-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ98-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ98-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ98-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ98-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ98-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ98-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ98-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ98-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ98-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ98-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ98-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ98-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ98 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ98 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ98 = line-bound≡ B₄₃ A₄₃ₗ98 6 refl

--   叶 99: 路径 (8, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ99 : Fin 2 → Fin 1
s₄₃ₗ99 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 100: 路径 (8, 4, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ100 : Fin 1 → Fin 3 → Trit
A₄₃ₗ100 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ100 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ100 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ100 fzero fzero = refl
orth₄₃ₗ100 fzero (fsuc fzero) = refl
hyp₄₃ₗ100 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ100 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ100 = line-bound≡ B₄₃ A₄₃ₗ100 9 refl

--   叶 101: 路径 (8, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ101 : Fin 2 → Fin 1
s₄₃ₗ101 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 102: 路径 (8, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ102 : Fin 1 → Fin 1
s₄₃ₗ102 = (λ { fzero → fzero })

--   叶 103: 路径 (8, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ103 : Fin 1 → Fin 1
s₄₃ₗ103 = (λ { fzero → fzero })

--   叶 104: 路径 (8, 7, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ104 : Fin 2 → Fin 1
s₄₃ₗ104 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 105: 路径 (8, 7, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ105 : Fin 2 → Fin 1
s₄₃ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 106: 路径 (8, 7, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ106 : Fin 2 → Fin 1
s₄₃ₗ106 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 107: 路径 (8, 7, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ107 : Fin 2 → Fin 1
s₄₃ₗ107 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 108: 路径 (8, 7, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ108 : Fin 1 → Fin 3 → Trit
A₄₃ₗ108 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ108 : Fin 5 → Fin 6
M₄₃ₗ108 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ108 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ108 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ108 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ108 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ108 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ108 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ108 q)) k)) ≡ T₀
orth₄₃ₗ108 fzero fzero = refl
orth₄₃ₗ108 fzero (fsuc fzero) = refl
orth₄₃ₗ108 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ108 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ108 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ108-inj : ∀ q q′ → M₄₃ₗ108 q ≡ M₄₃ₗ108 q′ → q ≡ q′
M₄₃ₗ108-inj fzero fzero refl = refl
M₄₃ₗ108-inj fzero (fsuc fzero) ()
M₄₃ₗ108-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ108-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ108-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ108-inj (fsuc fzero) fzero ()
M₄₃ₗ108-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ108-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ108-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ108-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ108-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ108-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ108-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ108-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ108-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ108-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ108-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ108-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ108-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ108-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ108-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ108-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ108-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ108-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ108-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ108 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ108 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ108 = line-bound≡ B₄₃ A₄₃ₗ108 6 refl

--   叶 109: 路径 (8, 7, 2), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ109 : Fin 1 → Fin 3 → Trit
A₄₃ₗ109 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ109 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ109 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ109 fzero fzero = refl
orth₄₃ₗ109 fzero (fsuc fzero) = refl
hyp₄₃ₗ109 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ109 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ109 = line-bound≡ B₄₃ A₄₃ₗ109 9 refl

--   叶 110: 路径 (8, 7, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ110 : Fin 1 → Fin 3 → Trit
A₄₃ₗ110 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ110 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ110 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ110 fzero fzero = refl
orth₄₃ₗ110 fzero (fsuc fzero) = refl
hyp₄₃ₗ110 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ110 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ110 = line-bound≡ B₄₃ A₄₃ₗ110 9 refl

--   叶 111: 路径 (8, 7, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ111 : Fin 2 → Fin 1
s₄₃ₗ111 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 112: 路径 (8, 7, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ112 : Fin 2 → Fin 1
s₄₃ₗ112 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 113: 路径 (8, 7, 4, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ113 : Fin 2 → Fin 1
s₄₃ₗ113 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 114: 路径 (8, 7, 4, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ114 : Fin 2 → Fin 1
s₄₃ₗ114 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 115: 路径 (8, 7, 4, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ115 : Fin 1 → Fin 3 → Trit
A₄₃ₗ115 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ115 : Fin 5 → Fin 7
M₄₃ₗ115 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ115 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ115 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ115 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ115 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ115 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ115 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ115 q)) k)) ≡ T₀
orth₄₃ₗ115 fzero fzero = refl
orth₄₃ₗ115 fzero (fsuc fzero) = refl
orth₄₃ₗ115 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ115 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ115 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ115-inj : ∀ q q′ → M₄₃ₗ115 q ≡ M₄₃ₗ115 q′ → q ≡ q′
M₄₃ₗ115-inj fzero fzero refl = refl
M₄₃ₗ115-inj fzero (fsuc fzero) ()
M₄₃ₗ115-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ115-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ115-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ115-inj (fsuc fzero) fzero ()
M₄₃ₗ115-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ115-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ115-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ115-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ115-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ115-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ115-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ115-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ115-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ115-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ115-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ115-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ115-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ115-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ115-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ115-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ115-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ115-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ115-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ115 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ115 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ115 = line-bound≡ B₄₃ A₄₃ₗ115 6 refl

--   叶 116: 路径 (8, 7, 4, 2), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ116 : Fin 1 → Fin 3 → Trit
A₄₃ₗ116 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ116 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ116 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ116 fzero fzero = refl
orth₄₃ₗ116 fzero (fsuc fzero) = refl
hyp₄₃ₗ116 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ116 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ116 = line-bound≡ B₄₃ A₄₃ₗ116 9 refl

--   叶 117: 路径 (8, 7, 4, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ117 : Fin 1 → Fin 3 → Trit
A₄₃ₗ117 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ117 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ117 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ117 fzero fzero = refl
orth₄₃ₗ117 fzero (fsuc fzero) = refl
hyp₄₃ₗ117 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ117 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ117 = line-bound≡ B₄₃ A₄₃ₗ117 9 refl

--   叶 118: 路径 (8, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ118 : Fin 2 → Fin 1
s₄₃ₗ118 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 119: 路径 (8, 7, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ119 : Fin 1 → Fin 1
s₄₃ₗ119 = (λ { fzero → fzero })

--   叶 120: 路径 (8, 7, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ120 : Fin 1 → Fin 1
s₄₃ₗ120 = (λ { fzero → fzero })

--   叶 121: 路径 (8, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 12（flatten, 9）
orth₄₃ₗ121 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ7 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ121 fzero fzero = refl
orth₄₃ₗ121 fzero (fsuc fzero) = refl
orth₄₃ₗ121 (fsuc fzero) fzero = refl
orth₄₃ₗ121 (fsuc fzero) (fsuc fzero) = refl

--   叶 122: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ122 : Fin 2 → Fin 1
s₄₃ₗ122 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 123: 路径 (9, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ123 : Fin 2 → Fin 1
s₄₃ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 124: 路径 (9, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ124 : Fin 2 → Fin 1
s₄₃ₗ124 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 125: 路径 (9, 1, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ125 : Fin 2 → Fin 1
s₄₃ₗ125 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 126: 路径 (9, 1, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ126 : Fin 2 → Fin 1
s₄₃ₗ126 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 127: 路径 (9, 1, 1, 1, 1), 选格 [0, 1, 2, 3, 4], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ127 : Fin 1 → Fin 3 → Trit
A₄₃ₗ127 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ127 : Fin 5 → Fin 5
M₄₃ₗ127 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ127 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ127 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ127 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ127 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ127 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ127 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ127 q)) k)) ≡ T₀
orth₄₃ₗ127 fzero fzero = refl
orth₄₃ₗ127 fzero (fsuc fzero) = refl
orth₄₃ₗ127 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ127 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ127 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ127-inj : ∀ q q′ → M₄₃ₗ127 q ≡ M₄₃ₗ127 q′ → q ≡ q′
M₄₃ₗ127-inj fzero fzero refl = refl
M₄₃ₗ127-inj fzero (fsuc fzero) ()
M₄₃ₗ127-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ127-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ127-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ127-inj (fsuc fzero) fzero ()
M₄₃ₗ127-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ127-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ127-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ127-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ127-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ127-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ127-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ127-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ127-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ127-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ127-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ127-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ127-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ127-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ127-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ127-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ127-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ127-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ127-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ127 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ127 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ127 = line-bound≡ B₄₃ A₄₃ₗ127 6 refl

--   叶 128: 路径 (9, 2), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ128 : Fin 1 → Fin 3 → Trit
A₄₃ₗ128 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ128 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ128 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ128 fzero fzero = refl
orth₄₃ₗ128 fzero (fsuc fzero) = refl
hyp₄₃ₗ128 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ128 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ128 = line-bound≡ B₄₃ A₄₃ₗ128 9 refl

--   叶 129: 路径 (9, 3, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ129 : Fin 2 → Fin 1
s₄₃ₗ129 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 130: 路径 (9, 3, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ130 : Fin 2 → Fin 1
s₄₃ₗ130 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 131: 路径 (9, 3, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ131 : Fin 2 → Fin 1
s₄₃ₗ131 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 132: 路径 (9, 3, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ132 : Fin 2 → Fin 1
s₄₃ₗ132 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 133: 路径 (9, 3, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ133 : Fin 1 → Fin 3 → Trit
A₄₃ₗ133 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ133 : Fin 5 → Fin 6
M₄₃ₗ133 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ133 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ133 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ133 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ133 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ133 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ133 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ133 q)) k)) ≡ T₀
orth₄₃ₗ133 fzero fzero = refl
orth₄₃ₗ133 fzero (fsuc fzero) = refl
orth₄₃ₗ133 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ133 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ133 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ133-inj : ∀ q q′ → M₄₃ₗ133 q ≡ M₄₃ₗ133 q′ → q ≡ q′
M₄₃ₗ133-inj fzero fzero refl = refl
M₄₃ₗ133-inj fzero (fsuc fzero) ()
M₄₃ₗ133-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ133-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ133-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ133-inj (fsuc fzero) fzero ()
M₄₃ₗ133-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ133-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ133-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ133-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ133-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ133-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ133-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ133-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ133-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ133-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ133-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ133-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ133-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ133-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ133-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ133-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ133-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ133-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ133-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ133 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ133 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ133 = line-bound≡ B₄₃ A₄₃ₗ133 6 refl

--   叶 134: 路径 (9, 3, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ134 : Fin 1 → Fin 3 → Trit
A₄₃ₗ134 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ134 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ134 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ134 fzero fzero = refl
orth₄₃ₗ134 fzero (fsuc fzero) = refl
hyp₄₃ₗ134 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ134 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ134 = line-bound≡ B₄₃ A₄₃ₗ134 9 refl

--   叶 135: 路径 (9, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ135 : Fin 2 → Fin 1
s₄₃ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 136: 路径 (9, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ136 : Fin 2 → Fin 1
s₄₃ₗ136 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 137: 路径 (9, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ137 : Fin 2 → Fin 1
s₄₃ₗ137 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 138: 路径 (9, 4, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ138 : Fin 2 → Fin 1
s₄₃ₗ138 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 139: 路径 (9, 4, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ139 : Fin 2 → Fin 1
s₄₃ₗ139 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 140: 路径 (9, 4, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ140 : Fin 1 → Fin 3 → Trit
A₄₃ₗ140 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ140 : Fin 5 → Fin 6
M₄₃ₗ140 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ140 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ140 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ140 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ140 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ140 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ140 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ140 q)) k)) ≡ T₀
orth₄₃ₗ140 fzero fzero = refl
orth₄₃ₗ140 fzero (fsuc fzero) = refl
orth₄₃ₗ140 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ140 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ140 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ140-inj : ∀ q q′ → M₄₃ₗ140 q ≡ M₄₃ₗ140 q′ → q ≡ q′
M₄₃ₗ140-inj fzero fzero refl = refl
M₄₃ₗ140-inj fzero (fsuc fzero) ()
M₄₃ₗ140-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ140-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ140-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ140-inj (fsuc fzero) fzero ()
M₄₃ₗ140-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ140-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ140-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ140-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ140-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ140-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ140-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ140-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ140-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ140-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ140-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ140-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ140-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ140-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ140-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ140-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ140-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ140-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ140-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ140 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ140 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ140 = line-bound≡ B₄₃ A₄₃ₗ140 6 refl

--   叶 141: 路径 (9, 4, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ141 : Fin 1 → Fin 3 → Trit
A₄₃ₗ141 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ141 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ141 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ141 fzero fzero = refl
orth₄₃ₗ141 fzero (fsuc fzero) = refl
hyp₄₃ₗ141 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ141 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ141 = line-bound≡ B₄₃ A₄₃ₗ141 9 refl

--   叶 142: 路径 (9, 4, 3, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ142 : Fin 2 → Fin 1
s₄₃ₗ142 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 143: 路径 (9, 4, 3, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ143 : Fin 2 → Fin 1
s₄₃ₗ143 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 144: 路径 (9, 4, 3, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ144 : Fin 2 → Fin 1
s₄₃ₗ144 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 145: 路径 (9, 4, 3, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ145 : Fin 2 → Fin 1
s₄₃ₗ145 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 146: 路径 (9, 4, 3, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ146 : Fin 1 → Fin 3 → Trit
A₄₃ₗ146 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ146 : Fin 5 → Fin 7
M₄₃ₗ146 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ146 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ146 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ146 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ146 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ146 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ146 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ146 q)) k)) ≡ T₀
orth₄₃ₗ146 fzero fzero = refl
orth₄₃ₗ146 fzero (fsuc fzero) = refl
orth₄₃ₗ146 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ146 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ146 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ146-inj : ∀ q q′ → M₄₃ₗ146 q ≡ M₄₃ₗ146 q′ → q ≡ q′
M₄₃ₗ146-inj fzero fzero refl = refl
M₄₃ₗ146-inj fzero (fsuc fzero) ()
M₄₃ₗ146-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ146-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ146-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ146-inj (fsuc fzero) fzero ()
M₄₃ₗ146-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ146-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ146-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ146-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ146-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ146-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ146-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ146-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ146-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ146-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ146-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ146-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ146-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ146-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ146-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ146-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ146-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ146-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ146-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ146 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ146 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ146 = line-bound≡ B₄₃ A₄₃ₗ146 6 refl

--   叶 147: 路径 (9, 4, 3, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ147 : Fin 1 → Fin 3 → Trit
A₄₃ₗ147 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ147 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ147 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ147 fzero fzero = refl
orth₄₃ₗ147 fzero (fsuc fzero) = refl
hyp₄₃ₗ147 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ147 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ147 = line-bound≡ B₄₃ A₄₃ₗ147 9 refl

--   叶 148: 路径 (9, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ148 : Fin 2 → Fin 1
s₄₃ₗ148 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 149: 路径 (9, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ149 : Fin 2 → Fin 1
s₄₃ₗ149 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 150: 路径 (9, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ150 : Fin 1 → Fin 1
s₄₃ₗ150 = (λ { fzero → fzero })

--   叶 151: 路径 (9, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ151 : Fin 1 → Fin 1
s₄₃ₗ151 = (λ { fzero → fzero })

--   叶 152: 路径 (9, 7, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ152 : Fin 2 → Fin 1
s₄₃ₗ152 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 153: 路径 (9, 7, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ153 : Fin 2 → Fin 1
s₄₃ₗ153 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 154: 路径 (9, 7, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ154 : Fin 2 → Fin 1
s₄₃ₗ154 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 155: 路径 (9, 7, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ155 : Fin 2 → Fin 1
s₄₃ₗ155 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 156: 路径 (9, 7, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ156 : Fin 1 → Fin 3 → Trit
A₄₃ₗ156 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ156 : Fin 5 → Fin 6
M₄₃ₗ156 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ156 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ156 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ156 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ156 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ156 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ156 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ156 q)) k)) ≡ T₀
orth₄₃ₗ156 fzero fzero = refl
orth₄₃ₗ156 fzero (fsuc fzero) = refl
orth₄₃ₗ156 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ156 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ156 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ156-inj : ∀ q q′ → M₄₃ₗ156 q ≡ M₄₃ₗ156 q′ → q ≡ q′
M₄₃ₗ156-inj fzero fzero refl = refl
M₄₃ₗ156-inj fzero (fsuc fzero) ()
M₄₃ₗ156-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ156-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ156-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ156-inj (fsuc fzero) fzero ()
M₄₃ₗ156-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ156-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ156-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ156-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ156-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ156-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ156-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ156-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ156-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ156-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ156-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ156-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ156-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ156-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ156-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ156-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ156-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ156-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ156-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ156 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ156 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ156 = line-bound≡ B₄₃ A₄₃ₗ156 6 refl

--   叶 157: 路径 (9, 7, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ157 : Fin 1 → Fin 3 → Trit
A₄₃ₗ157 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ157 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ157 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ157 fzero fzero = refl
orth₄₃ₗ157 fzero (fsuc fzero) = refl
hyp₄₃ₗ157 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ157 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ157 = line-bound≡ B₄₃ A₄₃ₗ157 9 refl

--   叶 158: 路径 (9, 7, 3), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ158 : Fin 1 → Fin 3 → Trit
A₄₃ₗ158 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ158 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ158 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ158 fzero fzero = refl
orth₄₃ₗ158 fzero (fsuc fzero) = refl
hyp₄₃ₗ158 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ158 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ158 = line-bound≡ B₄₃ A₄₃ₗ158 9 refl

--   叶 159: 路径 (9, 7, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ159 : Fin 2 → Fin 1
s₄₃ₗ159 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 160: 路径 (9, 7, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ160 : Fin 2 → Fin 1
s₄₃ₗ160 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 161: 路径 (9, 7, 4, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ161 : Fin 2 → Fin 1
s₄₃ₗ161 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 162: 路径 (9, 7, 4, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ162 : Fin 2 → Fin 1
s₄₃ₗ162 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 163: 路径 (9, 7, 4, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ163 : Fin 1 → Fin 3 → Trit
A₄₃ₗ163 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ163 : Fin 5 → Fin 7
M₄₃ₗ163 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ163 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ163 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ163 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ163 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ163 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ163 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ163 q)) k)) ≡ T₀
orth₄₃ₗ163 fzero fzero = refl
orth₄₃ₗ163 fzero (fsuc fzero) = refl
orth₄₃ₗ163 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ163 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ163 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ163-inj : ∀ q q′ → M₄₃ₗ163 q ≡ M₄₃ₗ163 q′ → q ≡ q′
M₄₃ₗ163-inj fzero fzero refl = refl
M₄₃ₗ163-inj fzero (fsuc fzero) ()
M₄₃ₗ163-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ163-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ163-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ163-inj (fsuc fzero) fzero ()
M₄₃ₗ163-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ163-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ163-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ163-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ163-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ163-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ163-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ163-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ163-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ163-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ163-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ163-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ163-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ163-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ163-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ163-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ163-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ163-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ163-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ163 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ163 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ163 = line-bound≡ B₄₃ A₄₃ₗ163 6 refl

--   叶 164: 路径 (9, 7, 4, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ164 : Fin 1 → Fin 3 → Trit
A₄₃ₗ164 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ164 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ164 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ164 fzero fzero = refl
orth₄₃ₗ164 fzero (fsuc fzero) = refl
hyp₄₃ₗ164 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ164 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ164 = line-bound≡ B₄₃ A₄₃ₗ164 9 refl

--   叶 165: 路径 (9, 7, 4, 3), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ165 : Fin 1 → Fin 3 → Trit
A₄₃ₗ165 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ165 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ165 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ165 fzero fzero = refl
orth₄₃ₗ165 fzero (fsuc fzero) = refl
hyp₄₃ₗ165 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ165 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ165 = line-bound≡ B₄₃ A₄₃ₗ165 9 refl

--   叶 166: 路径 (9, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ166 : Fin 2 → Fin 1
s₄₃ₗ166 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 167: 路径 (9, 7, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ167 : Fin 1 → Fin 1
s₄₃ₗ167 = (λ { fzero → fzero })

--   叶 168: 路径 (9, 7, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ168 : Fin 1 → Fin 1
s₄₃ₗ168 = (λ { fzero → fzero })

--   叶 169: 路径 (9, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 12（flatten, 9）
orth₄₃ₗ169 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ7 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ169 fzero fzero = refl
orth₄₃ₗ169 fzero (fsuc fzero) = refl
orth₄₃ₗ169 (fsuc fzero) fzero = refl
orth₄₃ₗ169 (fsuc fzero) (fsuc fzero) = refl

--   叶 170: 路径 (9, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ170 : Fin 2 → Fin 1
s₄₃ₗ170 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 171: 路径 (9, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ171 : Fin 2 → Fin 1
s₄₃ₗ171 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 172: 路径 (9, 8, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ172 : Fin 2 → Fin 1
s₄₃ₗ172 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 173: 路径 (9, 8, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ173 : Fin 2 → Fin 1
s₄₃ₗ173 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 174: 路径 (9, 8, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ174 : Fin 1 → Fin 3 → Trit
A₄₃ₗ174 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ174 : Fin 5 → Fin 6
M₄₃ₗ174 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ174 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ174 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ174 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ174 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ174 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ174 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ174 q)) k)) ≡ T₀
orth₄₃ₗ174 fzero fzero = refl
orth₄₃ₗ174 fzero (fsuc fzero) = refl
orth₄₃ₗ174 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ174 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ174 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ174-inj : ∀ q q′ → M₄₃ₗ174 q ≡ M₄₃ₗ174 q′ → q ≡ q′
M₄₃ₗ174-inj fzero fzero refl = refl
M₄₃ₗ174-inj fzero (fsuc fzero) ()
M₄₃ₗ174-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ174-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ174-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ174-inj (fsuc fzero) fzero ()
M₄₃ₗ174-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ174-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ174-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ174-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ174-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ174-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ174-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ174-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ174-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ174-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ174-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ174-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ174-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ174-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ174-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ174-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ174-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ174-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ174-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ174 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ174 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ174 = line-bound≡ B₄₃ A₄₃ₗ174 6 refl

--   叶 175: 路径 (9, 8, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ175 : Fin 1 → Fin 3 → Trit
A₄₃ₗ175 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ175 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ175 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ175 fzero fzero = refl
orth₄₃ₗ175 fzero (fsuc fzero) = refl
hyp₄₃ₗ175 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ175 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ175 = line-bound≡ B₄₃ A₄₃ₗ175 9 refl

--   叶 176: 路径 (9, 8, 3), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ176 : Fin 1 → Fin 3 → Trit
A₄₃ₗ176 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ176 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ176 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ176 fzero fzero = refl
orth₄₃ₗ176 fzero (fsuc fzero) = refl
hyp₄₃ₗ176 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ176 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ176 = line-bound≡ B₄₃ A₄₃ₗ176 9 refl

--   叶 177: 路径 (9, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ177 : Fin 2 → Fin 1
s₄₃ₗ177 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 178: 路径 (9, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ178 : Fin 2 → Fin 1
s₄₃ₗ178 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 179: 路径 (9, 8, 4, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ179 : Fin 2 → Fin 1
s₄₃ₗ179 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 180: 路径 (9, 8, 4, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ180 : Fin 2 → Fin 1
s₄₃ₗ180 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 181: 路径 (9, 8, 4, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ181 : Fin 1 → Fin 3 → Trit
A₄₃ₗ181 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ181 : Fin 5 → Fin 7
M₄₃ₗ181 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ181 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ181 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ181 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ181 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ181 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ181 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ181 q)) k)) ≡ T₀
orth₄₃ₗ181 fzero fzero = refl
orth₄₃ₗ181 fzero (fsuc fzero) = refl
orth₄₃ₗ181 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ181 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ181 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ181-inj : ∀ q q′ → M₄₃ₗ181 q ≡ M₄₃ₗ181 q′ → q ≡ q′
M₄₃ₗ181-inj fzero fzero refl = refl
M₄₃ₗ181-inj fzero (fsuc fzero) ()
M₄₃ₗ181-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ181-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ181-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ181-inj (fsuc fzero) fzero ()
M₄₃ₗ181-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ181-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ181-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ181-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ181-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ181-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ181-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ181-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ181-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ181-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ181-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ181-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ181-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ181-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ181-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ181-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ181-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ181-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ181-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ181 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ181 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ181 = line-bound≡ B₄₃ A₄₃ₗ181 6 refl

--   叶 182: 路径 (9, 8, 4, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ182 : Fin 1 → Fin 3 → Trit
A₄₃ₗ182 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ182 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ182 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ182 fzero fzero = refl
orth₄₃ₗ182 fzero (fsuc fzero) = refl
hyp₄₃ₗ182 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ182 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ182 = line-bound≡ B₄₃ A₄₃ₗ182 9 refl

--   叶 183: 路径 (9, 8, 4, 3), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ183 : Fin 1 → Fin 3 → Trit
A₄₃ₗ183 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ183 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ183 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ183 fzero fzero = refl
orth₄₃ₗ183 fzero (fsuc fzero) = refl
hyp₄₃ₗ183 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ183 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ183 = line-bound≡ B₄₃ A₄₃ₗ183 9 refl

--   叶 184: 路径 (9, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ184 : Fin 2 → Fin 1
s₄₃ₗ184 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 185: 路径 (9, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ185 : Fin 1 → Fin 1
s₄₃ₗ185 = (λ { fzero → fzero })

--   叶 186: 路径 (9, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ186 : Fin 1 → Fin 1
s₄₃ₗ186 = (λ { fzero → fzero })

--   叶 187: 路径 (9, 8, 7, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ187 : Fin 2 → Fin 1
s₄₃ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 188: 路径 (9, 8, 7, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ188 : Fin 2 → Fin 1
s₄₃ₗ188 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 189: 路径 (9, 8, 7, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ189 : Fin 2 → Fin 1
s₄₃ₗ189 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 190: 路径 (9, 8, 7, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ190 : Fin 2 → Fin 1
s₄₃ₗ190 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 191: 路径 (9, 8, 7, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ191 : Fin 1 → Fin 3 → Trit
A₄₃ₗ191 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ191 : Fin 5 → Fin 7
M₄₃ₗ191 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ191 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ191 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ191 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ191 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ191 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ191 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ191 q)) k)) ≡ T₀
orth₄₃ₗ191 fzero fzero = refl
orth₄₃ₗ191 fzero (fsuc fzero) = refl
orth₄₃ₗ191 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ191 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ191 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ191-inj : ∀ q q′ → M₄₃ₗ191 q ≡ M₄₃ₗ191 q′ → q ≡ q′
M₄₃ₗ191-inj fzero fzero refl = refl
M₄₃ₗ191-inj fzero (fsuc fzero) ()
M₄₃ₗ191-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ191-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ191-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ191-inj (fsuc fzero) fzero ()
M₄₃ₗ191-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ191-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ191-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ191-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ191-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ191-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ191-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ191-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ191-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ191-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ191-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ191-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ191-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ191-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ191-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ191-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ191-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ191-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ191-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ191 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ191 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ191 = line-bound≡ B₄₃ A₄₃ₗ191 6 refl

--   叶 192: 路径 (9, 8, 7, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ192 : Fin 1 → Fin 3 → Trit
A₄₃ₗ192 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ192 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ192 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ192 fzero fzero = refl
orth₄₃ₗ192 fzero (fsuc fzero) = refl
hyp₄₃ₗ192 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ192 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ192 = line-bound≡ B₄₃ A₄₃ₗ192 9 refl

--   叶 193: 路径 (9, 8, 7, 3), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ193 : Fin 1 → Fin 3 → Trit
A₄₃ₗ193 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ193 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ193 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ193 fzero fzero = refl
orth₄₃ₗ193 fzero (fsuc fzero) = refl
hyp₄₃ₗ193 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ193 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ193 = line-bound≡ B₄₃ A₄₃ₗ193 9 refl

--   叶 194: 路径 (9, 8, 7, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ194 : Fin 2 → Fin 1
s₄₃ₗ194 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 195: 路径 (9, 8, 7, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ195 : Fin 2 → Fin 1
s₄₃ₗ195 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 196: 路径 (9, 8, 7, 4, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ196 : Fin 2 → Fin 1
s₄₃ₗ196 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 197: 路径 (9, 8, 7, 4, 1, 1, 1, 0, 0), 选格 [7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ197 : Fin 2 → Fin 1
s₄₃ₗ197 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 198: 路径 (9, 8, 7, 4, 1, 1, 1, 1), 选格 [1, 4, 5, 6, 7], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ198 : Fin 1 → Fin 3 → Trit
A₄₃ₗ198 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ198 : Fin 5 → Fin 8
M₄₃ₗ198 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ198 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ198 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ198 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ198 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ198 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ198 c k) ⊗ (ω₄₃ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ198 q)) k)) ≡ T₀
orth₄₃ₗ198 fzero fzero = refl
orth₄₃ₗ198 fzero (fsuc fzero) = refl
orth₄₃ₗ198 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ198 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ198 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ198-inj : ∀ q q′ → M₄₃ₗ198 q ≡ M₄₃ₗ198 q′ → q ≡ q′
M₄₃ₗ198-inj fzero fzero refl = refl
M₄₃ₗ198-inj fzero (fsuc fzero) ()
M₄₃ₗ198-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ198-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ198-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ198-inj (fsuc fzero) fzero ()
M₄₃ₗ198-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ198-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ198-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ198-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ198-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ198-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ198-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ198-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ198-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ198-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ198-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ198-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ198-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ198-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ198-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ198-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ198-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ198-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ198-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ198 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ198 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ198 = line-bound≡ B₄₃ A₄₃ₗ198 6 refl

--   叶 199: 路径 (9, 8, 7, 4, 2), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ199 : Fin 1 → Fin 3 → Trit
A₄₃ₗ199 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ199 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ199 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₃ₗ199 fzero fzero = refl
orth₄₃ₗ199 fzero (fsuc fzero) = refl
hyp₄₃ₗ199 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ199 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ199 = line-bound≡ B₄₃ A₄₃ₗ199 9 refl

--   叶 200: 路径 (9, 8, 7, 4, 3), 选格 [1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ200 : Fin 1 → Fin 3 → Trit
A₄₃ₗ200 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ200 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ200 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ200 fzero fzero = refl
orth₄₃ₗ200 fzero (fsuc fzero) = refl
hyp₄₃ₗ200 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ200 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ200 = line-bound≡ B₄₃ A₄₃ₗ200 9 refl

--   叶 201: 路径 (9, 8, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ201 : Fin 2 → Fin 1
s₄₃ₗ201 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 202: 路径 (9, 8, 7, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ202 : Fin 1 → Fin 1
s₄₃ₗ202 = (λ { fzero → fzero })

--   叶 203: 路径 (9, 8, 7, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ203 : Fin 1 → Fin 1
s₄₃ₗ203 = (λ { fzero → fzero })

--   叶 204: 路径 (9, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 12（flatten, 9）
orth₄₃ₗ204 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ7 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ204 fzero fzero = refl
orth₄₃ₗ204 fzero (fsuc fzero) = refl
orth₄₃ₗ204 (fsuc fzero) fzero = refl
orth₄₃ₗ204 (fsuc fzero) (fsuc fzero) = refl

--   叶 205: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ205 : Fin 2 → Fin 1
s₄₃ₗ205 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 206: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₃ₗ206 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ9 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ206 fzero fzero = refl
orth₄₃ₗ206 fzero (fsuc fzero) = refl
orth₄₃ₗ206 (fsuc fzero) fzero = refl
orth₄₃ₗ206 (fsuc fzero) (fsuc fzero) = refl

--   叶 207: 路径 (10, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ207 : Fin 2 → Fin 1
s₄₃ₗ207 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 208: 路径 (10, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ208 : Fin 2 → Fin 1
s₄₃ₗ208 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 209: 路径 (10, 1, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ209 : Fin 2 → Fin 1
s₄₃ₗ209 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 210: 路径 (10, 1, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ210 : Fin 2 → Fin 1
s₄₃ₗ210 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 211: 路径 (10, 1, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ211 : Fin 2 → Fin 1
s₄₃ₗ211 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 212: 路径 (10, 1, 1, 1, 1, 1), 选格 [1, 2, 3, 4, 5], 平面, 块 1; 证书: 轨道 6（flatten, 6）
M₄₃ₗ212 : Fin 5 → Fin 6
M₄₃ₗ212 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ212 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ212 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ212 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ212 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₄₃ₗ212 : Fin 5 → Fin 1
s₄₃ₗ212 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₄₃ₗ212-inj : ∀ q q′ → M₄₃ₗ212 q ≡ M₄₃ₗ212 q′ → q ≡ q′
M₄₃ₗ212-inj fzero fzero refl = refl
M₄₃ₗ212-inj fzero (fsuc fzero) ()
M₄₃ₗ212-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ212-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ212-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ212-inj (fsuc fzero) fzero ()
M₄₃ₗ212-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ212-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ212-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ212-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ212-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ212-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ212-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ212-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ212-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ212-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ212-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ212-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ212-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ212-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ212-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ212-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ212-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ212-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ212-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 213: 路径 (10, 2), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ213 : Fin 1 → Fin 3 → Trit
A₄₃ₗ213 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ213 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ213 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ213 fzero fzero = refl
orth₄₃ₗ213 fzero (fsuc fzero) = refl
hyp₄₃ₗ213 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ213 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ213 = line-bound≡ B₄₃ A₄₃ₗ213 9 refl

--   叶 214: 路径 (10, 3), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ214 : Fin 1 → Fin 3 → Trit
A₄₃ₗ214 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ214 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ214 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ214 fzero fzero = refl
orth₄₃ₗ214 fzero (fsuc fzero) = refl
hyp₄₃ₗ214 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ214 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ214 = line-bound≡ B₄₃ A₄₃ₗ214 9 refl

--   叶 215: 路径 (10, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ215 : Fin 2 → Fin 1
s₄₃ₗ215 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 216: 路径 (10, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ216 : Fin 2 → Fin 1
s₄₃ₗ216 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 217: 路径 (10, 4, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ217 : Fin 2 → Fin 1
s₄₃ₗ217 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 218: 路径 (10, 4, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ218 : Fin 2 → Fin 1
s₄₃ₗ218 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 219: 路径 (10, 4, 1, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ219 : Fin 2 → Fin 1
s₄₃ₗ219 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 220: 路径 (10, 4, 1, 1, 1, 1, 1), 选格 [2, 3, 4, 5, 6], 平面, 块 1; 证书: 轨道 6（flatten, 6）
M₄₃ₗ220 : Fin 5 → Fin 7
M₄₃ₗ220 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ220 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ220 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ220 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ220 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₄₃ₗ220 : Fin 5 → Fin 1
s₄₃ₗ220 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₄₃ₗ220-inj : ∀ q q′ → M₄₃ₗ220 q ≡ M₄₃ₗ220 q′ → q ≡ q′
M₄₃ₗ220-inj fzero fzero refl = refl
M₄₃ₗ220-inj fzero (fsuc fzero) ()
M₄₃ₗ220-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ220-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ220-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ220-inj (fsuc fzero) fzero ()
M₄₃ₗ220-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ220-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ220-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ220-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ220-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ220-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ220-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ220-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ220-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ220-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ220-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ220-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ220-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ220-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ220-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ220-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ220-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ220-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ220-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 221: 路径 (10, 4, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ221 : Fin 1 → Fin 3 → Trit
A₄₃ₗ221 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ221 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ221 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ221 fzero fzero = refl
orth₄₃ₗ221 fzero (fsuc fzero) = refl
hyp₄₃ₗ221 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ221 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ221 = line-bound≡ B₄₃ A₄₃ₗ221 9 refl

--   叶 222: 路径 (10, 4, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ222 : Fin 1 → Fin 3 → Trit
A₄₃ₗ222 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ222 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ222 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ222 fzero fzero = refl
orth₄₃ₗ222 fzero (fsuc fzero) = refl
hyp₄₃ₗ222 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ222 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ222 = line-bound≡ B₄₃ A₄₃ₗ222 9 refl

--   叶 223: 路径 (10, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ223 : Fin 2 → Fin 1
s₄₃ₗ223 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 224: 路径 (10, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ224 : Fin 1 → Fin 1
s₄₃ₗ224 = (λ { fzero → fzero })

--   叶 225: 路径 (10, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ225 : Fin 1 → Fin 1
s₄₃ₗ225 = (λ { fzero → fzero })

--   叶 226: 路径 (10, 7, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ226 : Fin 2 → Fin 1
s₄₃ₗ226 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 227: 路径 (10, 7, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ227 : Fin 2 → Fin 1
s₄₃ₗ227 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 228: 路径 (10, 7, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ228 : Fin 2 → Fin 1
s₄₃ₗ228 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 229: 路径 (10, 7, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ229 : Fin 2 → Fin 1
s₄₃ₗ229 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 230: 路径 (10, 7, 1, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ230 : Fin 2 → Fin 1
s₄₃ₗ230 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 231: 路径 (10, 7, 1, 1, 1, 1, 1), 选格 [2, 3, 4, 5, 6], 平面, 块 1; 证书: 轨道 6（flatten, 6）
M₄₃ₗ231 : Fin 5 → Fin 7
M₄₃ₗ231 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ231 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ231 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ231 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ231 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₄₃ₗ231 : Fin 5 → Fin 1
s₄₃ₗ231 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₄₃ₗ231-inj : ∀ q q′ → M₄₃ₗ231 q ≡ M₄₃ₗ231 q′ → q ≡ q′
M₄₃ₗ231-inj fzero fzero refl = refl
M₄₃ₗ231-inj fzero (fsuc fzero) ()
M₄₃ₗ231-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ231-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ231-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ231-inj (fsuc fzero) fzero ()
M₄₃ₗ231-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ231-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ231-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ231-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ231-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ231-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ231-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ231-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ231-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ231-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ231-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ231-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ231-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ231-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ231-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ231-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ231-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ231-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ231-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 232: 路径 (10, 7, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ232 : Fin 1 → Fin 3 → Trit
A₄₃ₗ232 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ232 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ232 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ232 fzero fzero = refl
orth₄₃ₗ232 fzero (fsuc fzero) = refl
hyp₄₃ₗ232 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ232 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ232 = line-bound≡ B₄₃ A₄₃ₗ232 9 refl

--   叶 233: 路径 (10, 7, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ233 : Fin 1 → Fin 3 → Trit
A₄₃ₗ233 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ233 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ233 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ233 fzero fzero = refl
orth₄₃ₗ233 fzero (fsuc fzero) = refl
hyp₄₃ₗ233 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ233 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ233 = line-bound≡ B₄₃ A₄₃ₗ233 9 refl

--   叶 234: 路径 (10, 7, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ234 : Fin 2 → Fin 1
s₄₃ₗ234 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 235: 路径 (10, 7, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ235 : Fin 2 → Fin 1
s₄₃ₗ235 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 236: 路径 (10, 7, 4, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ236 : Fin 2 → Fin 1
s₄₃ₗ236 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 237: 路径 (10, 7, 4, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ237 : Fin 2 → Fin 1
s₄₃ₗ237 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 238: 路径 (10, 7, 4, 1, 1, 1, 1, 0, 0), 选格 [7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ238 : Fin 2 → Fin 1
s₄₃ₗ238 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 239: 路径 (10, 7, 4, 1, 1, 1, 1, 1), 选格 [3, 4, 5, 6, 7], 平面, 块 1; 证书: 轨道 6（flatten, 6）
M₄₃ₗ239 : Fin 5 → Fin 8
M₄₃ₗ239 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ239 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ239 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ239 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ239 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₄₃ₗ239 : Fin 5 → Fin 1
s₄₃ₗ239 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₄₃ₗ239-inj : ∀ q q′ → M₄₃ₗ239 q ≡ M₄₃ₗ239 q′ → q ≡ q′
M₄₃ₗ239-inj fzero fzero refl = refl
M₄₃ₗ239-inj fzero (fsuc fzero) ()
M₄₃ₗ239-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ239-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ239-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ239-inj (fsuc fzero) fzero ()
M₄₃ₗ239-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ239-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ239-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ239-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ239-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ239-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ239-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ239-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ239-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ239-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ239-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ239-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ239-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ239-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ239-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ239-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ239-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ239-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ239-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 240: 路径 (10, 7, 4, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ240 : Fin 1 → Fin 3 → Trit
A₄₃ₗ240 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ240 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ240 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ240 fzero fzero = refl
orth₄₃ₗ240 fzero (fsuc fzero) = refl
hyp₄₃ₗ240 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ240 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ240 = line-bound≡ B₄₃ A₄₃ₗ240 9 refl

--   叶 241: 路径 (10, 7, 4, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ241 : Fin 1 → Fin 3 → Trit
A₄₃ₗ241 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ241 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ241 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ241 fzero fzero = refl
orth₄₃ₗ241 fzero (fsuc fzero) = refl
hyp₄₃ₗ241 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ241 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ241 = line-bound≡ B₄₃ A₄₃ₗ241 9 refl

--   叶 242: 路径 (10, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ242 : Fin 2 → Fin 1
s₄₃ₗ242 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 243: 路径 (10, 7, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ243 : Fin 1 → Fin 1
s₄₃ₗ243 = (λ { fzero → fzero })

--   叶 244: 路径 (10, 7, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ244 : Fin 1 → Fin 1
s₄₃ₗ244 = (λ { fzero → fzero })

--   叶 245: 路径 (10, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 12（flatten, 9）
orth₄₃ₗ245 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ7 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ245 fzero fzero = refl
orth₄₃ₗ245 fzero (fsuc fzero) = refl
orth₄₃ₗ245 (fsuc fzero) fzero = refl
orth₄₃ₗ245 (fsuc fzero) (fsuc fzero) = refl

--   叶 246: 路径 (10, 8), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ246 : Fin 1 → Fin 3 → Trit
A₄₃ₗ246 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ246 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ246 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ246 fzero fzero = refl
orth₄₃ₗ246 fzero (fsuc fzero) = refl
hyp₄₃ₗ246 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ246 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ246 = line-bound≡ B₄₃ A₄₃ₗ246 9 refl

--   叶 247: 路径 (10, 9), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ247 : Fin 1 → Fin 3 → Trit
A₄₃ₗ247 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ247 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ247 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ247 fzero fzero = refl
orth₄₃ₗ247 fzero (fsuc fzero) = refl
hyp₄₃ₗ247 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ247 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ247 = line-bound≡ B₄₃ A₄₃ₗ247 9 refl

--   叶 248: 路径 (10, 10), 选格 [0, 1], 平面, 块 10; 证书: 轨道 12（flatten, 9）
orth₄₃ₗ248 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ10 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ248 fzero fzero = refl
orth₄₃ₗ248 fzero (fsuc fzero) = refl
orth₄₃ₗ248 (fsuc fzero) fzero = refl
orth₄₃ₗ248 (fsuc fzero) (fsuc fzero) = refl

--   叶 249: 路径 (11, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ249 : Fin 2 → Fin 1
s₄₃ₗ249 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 250: 路径 (11, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ250 : Fin 2 → Fin 1
s₄₃ₗ250 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 251: 路径 (11, 1, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ251 : Fin 2 → Fin 1
s₄₃ₗ251 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 252: 路径 (11, 1, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ252 : Fin 2 → Fin 1
s₄₃ₗ252 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 253: 路径 (11, 1, 1, 1, 1), 选格 [0, 1, 2, 3, 4], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ253 : Fin 1 → Fin 3 → Trit
A₄₃ₗ253 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ253 : Fin 5 → Fin 5
M₄₃ₗ253 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ253 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ253 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ253 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ253 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ253 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ253 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ253 q)) k)) ≡ T₀
orth₄₃ₗ253 fzero fzero = refl
orth₄₃ₗ253 fzero (fsuc fzero) = refl
orth₄₃ₗ253 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ253 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ253 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ253-inj : ∀ q q′ → M₄₃ₗ253 q ≡ M₄₃ₗ253 q′ → q ≡ q′
M₄₃ₗ253-inj fzero fzero refl = refl
M₄₃ₗ253-inj fzero (fsuc fzero) ()
M₄₃ₗ253-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ253-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ253-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ253-inj (fsuc fzero) fzero ()
M₄₃ₗ253-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ253-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ253-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ253-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ253-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ253-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ253-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ253-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ253-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ253-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ253-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ253-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ253-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ253-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ253-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ253-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ253-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ253-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ253-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ253 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ253 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ253 = line-bound≡ B₄₃ A₄₃ₗ253 6 refl

--   叶 254: 路径 (11, 2), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ254 : Fin 1 → Fin 3 → Trit
A₄₃ₗ254 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ254 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ254 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ254 fzero fzero = refl
orth₄₃ₗ254 fzero (fsuc fzero) = refl
hyp₄₃ₗ254 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ254 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ254 = line-bound≡ B₄₃ A₄₃ₗ254 9 refl

--   叶 255: 路径 (11, 3, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ255 : Fin 2 → Fin 1
s₄₃ₗ255 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 256: 路径 (11, 3, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ256 : Fin 2 → Fin 1
s₄₃ₗ256 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 257: 路径 (11, 3, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ257 : Fin 2 → Fin 1
s₄₃ₗ257 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 258: 路径 (11, 3, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ258 : Fin 2 → Fin 1
s₄₃ₗ258 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 259: 路径 (11, 3, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ259 : Fin 1 → Fin 3 → Trit
A₄₃ₗ259 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ259 : Fin 5 → Fin 6
M₄₃ₗ259 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ259 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ259 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ259 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ259 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ259 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ259 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ259 q)) k)) ≡ T₀
orth₄₃ₗ259 fzero fzero = refl
orth₄₃ₗ259 fzero (fsuc fzero) = refl
orth₄₃ₗ259 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ259 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ259 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ259-inj : ∀ q q′ → M₄₃ₗ259 q ≡ M₄₃ₗ259 q′ → q ≡ q′
M₄₃ₗ259-inj fzero fzero refl = refl
M₄₃ₗ259-inj fzero (fsuc fzero) ()
M₄₃ₗ259-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ259-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ259-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ259-inj (fsuc fzero) fzero ()
M₄₃ₗ259-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ259-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ259-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ259-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ259-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ259-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ259-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ259-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ259-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ259-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ259-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ259-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ259-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ259-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ259-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ259-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ259-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ259-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ259-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ259 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ259 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ259 = line-bound≡ B₄₃ A₄₃ₗ259 6 refl

--   叶 260: 路径 (11, 3, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ260 : Fin 1 → Fin 3 → Trit
A₄₃ₗ260 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ260 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ260 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ260 fzero fzero = refl
orth₄₃ₗ260 fzero (fsuc fzero) = refl
hyp₄₃ₗ260 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ260 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ260 = line-bound≡ B₄₃ A₄₃ₗ260 9 refl

--   叶 261: 路径 (11, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ261 : Fin 2 → Fin 1
s₄₃ₗ261 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 262: 路径 (11, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ262 : Fin 2 → Fin 1
s₄₃ₗ262 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 263: 路径 (11, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ263 : Fin 2 → Fin 1
s₄₃ₗ263 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 264: 路径 (11, 4, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ264 : Fin 2 → Fin 1
s₄₃ₗ264 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 265: 路径 (11, 4, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ265 : Fin 2 → Fin 1
s₄₃ₗ265 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 266: 路径 (11, 4, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ266 : Fin 1 → Fin 3 → Trit
A₄₃ₗ266 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ266 : Fin 5 → Fin 6
M₄₃ₗ266 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ266 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ266 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ266 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ266 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ266 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ266 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ266 q)) k)) ≡ T₀
orth₄₃ₗ266 fzero fzero = refl
orth₄₃ₗ266 fzero (fsuc fzero) = refl
orth₄₃ₗ266 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ266 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ266 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ266-inj : ∀ q q′ → M₄₃ₗ266 q ≡ M₄₃ₗ266 q′ → q ≡ q′
M₄₃ₗ266-inj fzero fzero refl = refl
M₄₃ₗ266-inj fzero (fsuc fzero) ()
M₄₃ₗ266-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ266-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ266-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ266-inj (fsuc fzero) fzero ()
M₄₃ₗ266-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ266-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ266-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ266-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ266-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ266-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ266-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ266-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ266-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ266-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ266-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ266-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ266-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ266-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ266-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ266-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ266-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ266-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ266-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ266 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ266 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ266 = line-bound≡ B₄₃ A₄₃ₗ266 6 refl

--   叶 267: 路径 (11, 4, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ267 : Fin 1 → Fin 3 → Trit
A₄₃ₗ267 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ267 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ267 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ267 fzero fzero = refl
orth₄₃ₗ267 fzero (fsuc fzero) = refl
hyp₄₃ₗ267 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ267 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ267 = line-bound≡ B₄₃ A₄₃ₗ267 9 refl

--   叶 268: 路径 (11, 4, 3, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ268 : Fin 2 → Fin 1
s₄₃ₗ268 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 269: 路径 (11, 4, 3, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ269 : Fin 2 → Fin 1
s₄₃ₗ269 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 270: 路径 (11, 4, 3, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ270 : Fin 2 → Fin 1
s₄₃ₗ270 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 271: 路径 (11, 4, 3, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ271 : Fin 2 → Fin 1
s₄₃ₗ271 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 272: 路径 (11, 4, 3, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ272 : Fin 1 → Fin 3 → Trit
A₄₃ₗ272 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ272 : Fin 5 → Fin 7
M₄₃ₗ272 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ272 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ272 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ272 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ272 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ272 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ272 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ272 q)) k)) ≡ T₀
orth₄₃ₗ272 fzero fzero = refl
orth₄₃ₗ272 fzero (fsuc fzero) = refl
orth₄₃ₗ272 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ272 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ272 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ272-inj : ∀ q q′ → M₄₃ₗ272 q ≡ M₄₃ₗ272 q′ → q ≡ q′
M₄₃ₗ272-inj fzero fzero refl = refl
M₄₃ₗ272-inj fzero (fsuc fzero) ()
M₄₃ₗ272-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ272-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ272-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ272-inj (fsuc fzero) fzero ()
M₄₃ₗ272-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ272-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ272-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ272-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ272-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ272-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ272-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ272-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ272-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ272-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ272-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ272-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ272-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ272-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ272-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ272-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ272-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ272-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ272-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ272 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ272 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ272 = line-bound≡ B₄₃ A₄₃ₗ272 6 refl

--   叶 273: 路径 (11, 4, 3, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ273 : Fin 1 → Fin 3 → Trit
A₄₃ₗ273 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ273 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ273 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ273 fzero fzero = refl
orth₄₃ₗ273 fzero (fsuc fzero) = refl
hyp₄₃ₗ273 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ273 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ273 = line-bound≡ B₄₃ A₄₃ₗ273 9 refl

--   叶 274: 路径 (11, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ274 : Fin 2 → Fin 1
s₄₃ₗ274 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 275: 路径 (11, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ275 : Fin 2 → Fin 1
s₄₃ₗ275 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 276: 路径 (11, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ276 : Fin 1 → Fin 1
s₄₃ₗ276 = (λ { fzero → fzero })

--   叶 277: 路径 (11, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ277 : Fin 1 → Fin 1
s₄₃ₗ277 = (λ { fzero → fzero })

--   叶 278: 路径 (11, 7), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ278 : Fin 1 → Fin 3 → Trit
A₄₃ₗ278 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ278 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ278 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ278 fzero fzero = refl
orth₄₃ₗ278 fzero (fsuc fzero) = refl
hyp₄₃ₗ278 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ278 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ278 = line-bound≡ B₄₃ A₄₃ₗ278 9 refl

--   叶 279: 路径 (11, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ279 : Fin 2 → Fin 1
s₄₃ₗ279 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 280: 路径 (11, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ280 : Fin 2 → Fin 1
s₄₃ₗ280 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 281: 路径 (11, 8, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ281 : Fin 2 → Fin 1
s₄₃ₗ281 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 282: 路径 (11, 8, 1, 1, 1), 选格 [0, 1, 2, 3, 4], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ282 : Fin 1 → Fin 3 → Trit
A₄₃ₗ282 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ282 : Fin 5 → Fin 5
M₄₃ₗ282 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ282 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ282 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ282 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ282 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ282 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ282 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ282 q)) k)) ≡ T₀
orth₄₃ₗ282 fzero fzero = refl
orth₄₃ₗ282 fzero (fsuc fzero) = refl
orth₄₃ₗ282 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ282 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ282 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ282-inj : ∀ q q′ → M₄₃ₗ282 q ≡ M₄₃ₗ282 q′ → q ≡ q′
M₄₃ₗ282-inj fzero fzero refl = refl
M₄₃ₗ282-inj fzero (fsuc fzero) ()
M₄₃ₗ282-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ282-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ282-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ282-inj (fsuc fzero) fzero ()
M₄₃ₗ282-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ282-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ282-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ282-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ282-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ282-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ282-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ282-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ282-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ282-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ282-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ282-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ282-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ282-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ282-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ282-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ282-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ282-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ282-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ282 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ282 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ282 = line-bound≡ B₄₃ A₄₃ₗ282 6 refl

--   叶 283: 路径 (11, 8, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ283 : Fin 1 → Fin 3 → Trit
A₄₃ₗ283 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ283 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ283 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ283 fzero fzero = refl
orth₄₃ₗ283 fzero (fsuc fzero) = refl
hyp₄₃ₗ283 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ283 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ283 = line-bound≡ B₄₃ A₄₃ₗ283 9 refl

--   叶 284: 路径 (11, 8, 3), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ284 : Fin 1 → Fin 3 → Trit
A₄₃ₗ284 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ284 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ284 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ284 fzero fzero = refl
orth₄₃ₗ284 fzero (fsuc fzero) = refl
hyp₄₃ₗ284 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ284 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ284 = line-bound≡ B₄₃ A₄₃ₗ284 9 refl

--   叶 285: 路径 (11, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ285 : Fin 2 → Fin 1
s₄₃ₗ285 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 286: 路径 (11, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ286 : Fin 2 → Fin 1
s₄₃ₗ286 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 287: 路径 (11, 8, 4, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ287 : Fin 2 → Fin 1
s₄₃ₗ287 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 288: 路径 (11, 8, 4, 1, 1, 1), 选格 [0, 1, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ288 : Fin 1 → Fin 3 → Trit
A₄₃ₗ288 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ288 : Fin 5 → Fin 6
M₄₃ₗ288 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ288 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ288 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ288 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ288 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ288 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ288 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ288 q)) k)) ≡ T₀
orth₄₃ₗ288 fzero fzero = refl
orth₄₃ₗ288 fzero (fsuc fzero) = refl
orth₄₃ₗ288 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ288 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ288 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ288-inj : ∀ q q′ → M₄₃ₗ288 q ≡ M₄₃ₗ288 q′ → q ≡ q′
M₄₃ₗ288-inj fzero fzero refl = refl
M₄₃ₗ288-inj fzero (fsuc fzero) ()
M₄₃ₗ288-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ288-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ288-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ288-inj (fsuc fzero) fzero ()
M₄₃ₗ288-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ288-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ288-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ288-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ288-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ288-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ288-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ288-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ288-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ288-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ288-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ288-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ288-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ288-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ288-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ288-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ288-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ288-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ288-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ288 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ288 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ288 = line-bound≡ B₄₃ A₄₃ₗ288 6 refl

--   叶 289: 路径 (11, 8, 4, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ289 : Fin 1 → Fin 3 → Trit
A₄₃ₗ289 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ289 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ289 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ289 fzero fzero = refl
orth₄₃ₗ289 fzero (fsuc fzero) = refl
hyp₄₃ₗ289 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ289 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ289 = line-bound≡ B₄₃ A₄₃ₗ289 9 refl

--   叶 290: 路径 (11, 8, 4, 3), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ290 : Fin 1 → Fin 3 → Trit
A₄₃ₗ290 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ290 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ290 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ290 fzero fzero = refl
orth₄₃ₗ290 fzero (fsuc fzero) = refl
hyp₄₃ₗ290 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ290 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ290 = line-bound≡ B₄₃ A₄₃ₗ290 9 refl

--   叶 291: 路径 (11, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ291 : Fin 2 → Fin 1
s₄₃ₗ291 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 292: 路径 (11, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ292 : Fin 1 → Fin 1
s₄₃ₗ292 = (λ { fzero → fzero })

--   叶 293: 路径 (11, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ293 : Fin 1 → Fin 1
s₄₃ₗ293 = (λ { fzero → fzero })

--   叶 294: 路径 (11, 8, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ294 : Fin 1 → Fin 3 → Trit
A₄₃ₗ294 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ294 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ294 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ294 fzero fzero = refl
orth₄₃ₗ294 fzero (fsuc fzero) = refl
hyp₄₃ₗ294 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ294 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ294 = line-bound≡ B₄₃ A₄₃ₗ294 9 refl

--   叶 295: 路径 (11, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ295 : Fin 2 → Fin 1
s₄₃ₗ295 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 296: 路径 (11, 9, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ296 : Fin 2 → Fin 1
s₄₃ₗ296 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 297: 路径 (11, 9, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ297 : Fin 2 → Fin 1
s₄₃ₗ297 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 298: 路径 (11, 9, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ298 : Fin 2 → Fin 1
s₄₃ₗ298 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 299: 路径 (11, 9, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ299 : Fin 2 → Fin 1
s₄₃ₗ299 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 300: 路径 (11, 9, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ300 : Fin 1 → Fin 3 → Trit
A₄₃ₗ300 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ300 : Fin 5 → Fin 6
M₄₃ₗ300 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ300 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ300 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ300 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ300 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ300 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ300 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ300 q)) k)) ≡ T₀
orth₄₃ₗ300 fzero fzero = refl
orth₄₃ₗ300 fzero (fsuc fzero) = refl
orth₄₃ₗ300 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ300 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ300 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ300-inj : ∀ q q′ → M₄₃ₗ300 q ≡ M₄₃ₗ300 q′ → q ≡ q′
M₄₃ₗ300-inj fzero fzero refl = refl
M₄₃ₗ300-inj fzero (fsuc fzero) ()
M₄₃ₗ300-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ300-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ300-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ300-inj (fsuc fzero) fzero ()
M₄₃ₗ300-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ300-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ300-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ300-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ300-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ300-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ300-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ300-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ300-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ300-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ300-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ300-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ300-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ300-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ300-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ300-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ300-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ300-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ300-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ300 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ300 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ300 = line-bound≡ B₄₃ A₄₃ₗ300 6 refl

--   叶 301: 路径 (11, 9, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ301 : Fin 1 → Fin 3 → Trit
A₄₃ₗ301 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ301 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ301 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ301 fzero fzero = refl
orth₄₃ₗ301 fzero (fsuc fzero) = refl
hyp₄₃ₗ301 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ301 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ301 = line-bound≡ B₄₃ A₄₃ₗ301 9 refl

--   叶 302: 路径 (11, 9, 3, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ302 : Fin 2 → Fin 1
s₄₃ₗ302 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 303: 路径 (11, 9, 3, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ303 : Fin 2 → Fin 1
s₄₃ₗ303 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 304: 路径 (11, 9, 3, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ304 : Fin 2 → Fin 1
s₄₃ₗ304 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 305: 路径 (11, 9, 3, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ305 : Fin 2 → Fin 1
s₄₃ₗ305 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 306: 路径 (11, 9, 3, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ306 : Fin 1 → Fin 3 → Trit
A₄₃ₗ306 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ306 : Fin 5 → Fin 7
M₄₃ₗ306 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ306 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ306 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ306 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ306 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ306 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ306 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ306 q)) k)) ≡ T₀
orth₄₃ₗ306 fzero fzero = refl
orth₄₃ₗ306 fzero (fsuc fzero) = refl
orth₄₃ₗ306 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ306 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ306 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ306-inj : ∀ q q′ → M₄₃ₗ306 q ≡ M₄₃ₗ306 q′ → q ≡ q′
M₄₃ₗ306-inj fzero fzero refl = refl
M₄₃ₗ306-inj fzero (fsuc fzero) ()
M₄₃ₗ306-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ306-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ306-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ306-inj (fsuc fzero) fzero ()
M₄₃ₗ306-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ306-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ306-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ306-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ306-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ306-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ306-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ306-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ306-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ306-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ306-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ306-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ306-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ306-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ306-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ306-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ306-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ306-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ306-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ306 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ306 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ306 = line-bound≡ B₄₃ A₄₃ₗ306 6 refl

--   叶 307: 路径 (11, 9, 3, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ307 : Fin 1 → Fin 3 → Trit
A₄₃ₗ307 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ307 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ307 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ307 fzero fzero = refl
orth₄₃ₗ307 fzero (fsuc fzero) = refl
hyp₄₃ₗ307 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ307 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ307 = line-bound≡ B₄₃ A₄₃ₗ307 9 refl

--   叶 308: 路径 (11, 9, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ308 : Fin 2 → Fin 1
s₄₃ₗ308 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 309: 路径 (11, 9, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ309 : Fin 2 → Fin 1
s₄₃ₗ309 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 310: 路径 (11, 9, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ310 : Fin 2 → Fin 1
s₄₃ₗ310 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 311: 路径 (11, 9, 4, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ311 : Fin 2 → Fin 1
s₄₃ₗ311 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 312: 路径 (11, 9, 4, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ312 : Fin 2 → Fin 1
s₄₃ₗ312 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 313: 路径 (11, 9, 4, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ313 : Fin 1 → Fin 3 → Trit
A₄₃ₗ313 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ313 : Fin 5 → Fin 7
M₄₃ₗ313 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ313 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ313 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ313 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ313 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ313 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ313 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ313 q)) k)) ≡ T₀
orth₄₃ₗ313 fzero fzero = refl
orth₄₃ₗ313 fzero (fsuc fzero) = refl
orth₄₃ₗ313 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ313 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ313 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ313-inj : ∀ q q′ → M₄₃ₗ313 q ≡ M₄₃ₗ313 q′ → q ≡ q′
M₄₃ₗ313-inj fzero fzero refl = refl
M₄₃ₗ313-inj fzero (fsuc fzero) ()
M₄₃ₗ313-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ313-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ313-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ313-inj (fsuc fzero) fzero ()
M₄₃ₗ313-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ313-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ313-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ313-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ313-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ313-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ313-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ313-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ313-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ313-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ313-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ313-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ313-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ313-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ313-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ313-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ313-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ313-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ313-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ313 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ313 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ313 = line-bound≡ B₄₃ A₄₃ₗ313 6 refl

--   叶 314: 路径 (11, 9, 4, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ314 : Fin 1 → Fin 3 → Trit
A₄₃ₗ314 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ314 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ314 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ314 fzero fzero = refl
orth₄₃ₗ314 fzero (fsuc fzero) = refl
hyp₄₃ₗ314 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ314 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ314 = line-bound≡ B₄₃ A₄₃ₗ314 9 refl

--   叶 315: 路径 (11, 9, 4, 3, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ315 : Fin 2 → Fin 1
s₄₃ₗ315 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 316: 路径 (11, 9, 4, 3, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ316 : Fin 2 → Fin 1
s₄₃ₗ316 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 317: 路径 (11, 9, 4, 3, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ317 : Fin 2 → Fin 1
s₄₃ₗ317 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 318: 路径 (11, 9, 4, 3, 1, 1, 1, 0, 0), 选格 [7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ318 : Fin 2 → Fin 1
s₄₃ₗ318 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 319: 路径 (11, 9, 4, 3, 1, 1, 1, 1), 选格 [1, 4, 5, 6, 7], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ319 : Fin 1 → Fin 3 → Trit
A₄₃ₗ319 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ319 : Fin 5 → Fin 8
M₄₃ₗ319 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ319 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ319 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ319 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ319 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ319 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ319 c k) ⊗ (ω₄₃ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ319 q)) k)) ≡ T₀
orth₄₃ₗ319 fzero fzero = refl
orth₄₃ₗ319 fzero (fsuc fzero) = refl
orth₄₃ₗ319 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ319 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ319 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ319-inj : ∀ q q′ → M₄₃ₗ319 q ≡ M₄₃ₗ319 q′ → q ≡ q′
M₄₃ₗ319-inj fzero fzero refl = refl
M₄₃ₗ319-inj fzero (fsuc fzero) ()
M₄₃ₗ319-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ319-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ319-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ319-inj (fsuc fzero) fzero ()
M₄₃ₗ319-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ319-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ319-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ319-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ319-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ319-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ319-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ319-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ319-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ319-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ319-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ319-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ319-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ319-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ319-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ319-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ319-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ319-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ319-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ319 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ319 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ319 = line-bound≡ B₄₃ A₄₃ₗ319 6 refl

--   叶 320: 路径 (11, 9, 4, 3, 2), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ320 : Fin 1 → Fin 3 → Trit
A₄₃ₗ320 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ320 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ320 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₃ₗ320 fzero fzero = refl
orth₄₃ₗ320 fzero (fsuc fzero) = refl
hyp₄₃ₗ320 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ320 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ320 = line-bound≡ B₄₃ A₄₃ₗ320 9 refl

--   叶 321: 路径 (11, 9, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ321 : Fin 2 → Fin 1
s₄₃ₗ321 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 322: 路径 (11, 9, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ322 : Fin 2 → Fin 1
s₄₃ₗ322 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 323: 路径 (11, 9, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ323 : Fin 1 → Fin 1
s₄₃ₗ323 = (λ { fzero → fzero })

--   叶 324: 路径 (11, 9, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ324 : Fin 1 → Fin 1
s₄₃ₗ324 = (λ { fzero → fzero })

--   叶 325: 路径 (11, 9, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ325 : Fin 1 → Fin 3 → Trit
A₄₃ₗ325 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ325 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ325 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ325 fzero fzero = refl
orth₄₃ₗ325 fzero (fsuc fzero) = refl
hyp₄₃ₗ325 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ325 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ325 = line-bound≡ B₄₃ A₄₃ₗ325 9 refl

--   叶 326: 路径 (11, 9, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ326 : Fin 2 → Fin 1
s₄₃ₗ326 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 327: 路径 (11, 9, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ327 : Fin 2 → Fin 1
s₄₃ₗ327 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 328: 路径 (11, 9, 8, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ328 : Fin 2 → Fin 1
s₄₃ₗ328 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 329: 路径 (11, 9, 8, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ329 : Fin 1 → Fin 3 → Trit
A₄₃ₗ329 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ329 : Fin 5 → Fin 6
M₄₃ₗ329 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ329 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ329 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ329 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ329 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ329 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ329 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ329 q)) k)) ≡ T₀
orth₄₃ₗ329 fzero fzero = refl
orth₄₃ₗ329 fzero (fsuc fzero) = refl
orth₄₃ₗ329 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ329 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ329 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ329-inj : ∀ q q′ → M₄₃ₗ329 q ≡ M₄₃ₗ329 q′ → q ≡ q′
M₄₃ₗ329-inj fzero fzero refl = refl
M₄₃ₗ329-inj fzero (fsuc fzero) ()
M₄₃ₗ329-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ329-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ329-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ329-inj (fsuc fzero) fzero ()
M₄₃ₗ329-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ329-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ329-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ329-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ329-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ329-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ329-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ329-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ329-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ329-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ329-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ329-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ329-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ329-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ329-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ329-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ329-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ329-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ329-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ329 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ329 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ329 = line-bound≡ B₄₃ A₄₃ₗ329 6 refl

--   叶 330: 路径 (11, 9, 8, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ330 : Fin 1 → Fin 3 → Trit
A₄₃ₗ330 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ330 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ330 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ330 fzero fzero = refl
orth₄₃ₗ330 fzero (fsuc fzero) = refl
hyp₄₃ₗ330 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ330 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ330 = line-bound≡ B₄₃ A₄₃ₗ330 9 refl

--   叶 331: 路径 (11, 9, 8, 3), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ331 : Fin 1 → Fin 3 → Trit
A₄₃ₗ331 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ331 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ331 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ331 fzero fzero = refl
orth₄₃ₗ331 fzero (fsuc fzero) = refl
hyp₄₃ₗ331 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ331 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ331 = line-bound≡ B₄₃ A₄₃ₗ331 9 refl

--   叶 332: 路径 (11, 9, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ332 : Fin 2 → Fin 1
s₄₃ₗ332 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 333: 路径 (11, 9, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ333 : Fin 2 → Fin 1
s₄₃ₗ333 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 334: 路径 (11, 9, 8, 4, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ334 : Fin 2 → Fin 1
s₄₃ₗ334 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 335: 路径 (11, 9, 8, 4, 1, 1, 1), 选格 [0, 2, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ335 : Fin 1 → Fin 3 → Trit
A₄₃ₗ335 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ335 : Fin 5 → Fin 7
M₄₃ₗ335 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ335 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ335 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ335 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ335 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ335 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ335 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ335 q)) k)) ≡ T₀
orth₄₃ₗ335 fzero fzero = refl
orth₄₃ₗ335 fzero (fsuc fzero) = refl
orth₄₃ₗ335 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ335 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ335 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ335-inj : ∀ q q′ → M₄₃ₗ335 q ≡ M₄₃ₗ335 q′ → q ≡ q′
M₄₃ₗ335-inj fzero fzero refl = refl
M₄₃ₗ335-inj fzero (fsuc fzero) ()
M₄₃ₗ335-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ335-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ335-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ335-inj (fsuc fzero) fzero ()
M₄₃ₗ335-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ335-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ335-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ335-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ335-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ335-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ335-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ335-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ335-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ335-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ335-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ335-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ335-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ335-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ335-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ335-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ335-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ335-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ335-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ335 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ335 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ335 = line-bound≡ B₄₃ A₄₃ₗ335 6 refl

--   叶 336: 路径 (11, 9, 8, 4, 2), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ336 : Fin 1 → Fin 3 → Trit
A₄₃ₗ336 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ336 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ336 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₃ₗ336 fzero fzero = refl
orth₄₃ₗ336 fzero (fsuc fzero) = refl
hyp₄₃ₗ336 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ336 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ336 = line-bound≡ B₄₃ A₄₃ₗ336 9 refl

--   叶 337: 路径 (11, 9, 8, 4, 3), 选格 [2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ337 : Fin 1 → Fin 3 → Trit
A₄₃ₗ337 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ337 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ337 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ337 fzero fzero = refl
orth₄₃ₗ337 fzero (fsuc fzero) = refl
hyp₄₃ₗ337 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ337 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ337 = line-bound≡ B₄₃ A₄₃ₗ337 9 refl

--   叶 338: 路径 (11, 9, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ338 : Fin 2 → Fin 1
s₄₃ₗ338 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 339: 路径 (11, 9, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ339 : Fin 1 → Fin 1
s₄₃ₗ339 = (λ { fzero → fzero })

--   叶 340: 路径 (11, 9, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ340 : Fin 1 → Fin 1
s₄₃ₗ340 = (λ { fzero → fzero })

--   叶 341: 路径 (11, 9, 8, 7), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ341 : Fin 1 → Fin 3 → Trit
A₄₃ₗ341 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ341 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ341 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ341 fzero fzero = refl
orth₄₃ₗ341 fzero (fsuc fzero) = refl
hyp₄₃ₗ341 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ341 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ341 = line-bound≡ B₄₃ A₄₃ₗ341 9 refl

--   叶 342: 路径 (11, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ342 : Fin 2 → Fin 1
s₄₃ₗ342 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 343: 路径 (11, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₃ₗ343 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ9 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ343 fzero fzero = refl
orth₄₃ₗ343 fzero (fsuc fzero) = refl
orth₄₃ₗ343 (fsuc fzero) fzero = refl
orth₄₃ₗ343 (fsuc fzero) (fsuc fzero) = refl

--   叶 344: 路径 (11, 10, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ344 : Fin 2 → Fin 1
s₄₃ₗ344 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 345: 路径 (11, 10, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ345 : Fin 2 → Fin 1
s₄₃ₗ345 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 346: 路径 (11, 10, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ346 : Fin 2 → Fin 1
s₄₃ₗ346 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 347: 路径 (11, 10, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ347 : Fin 2 → Fin 1
s₄₃ₗ347 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 348: 路径 (11, 10, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ348 : Fin 1 → Fin 3 → Trit
A₄₃ₗ348 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ348 : Fin 5 → Fin 6
M₄₃ₗ348 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ348 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ348 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ348 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ348 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ348 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ348 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ348 q)) k)) ≡ T₀
orth₄₃ₗ348 fzero fzero = refl
orth₄₃ₗ348 fzero (fsuc fzero) = refl
orth₄₃ₗ348 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ348 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ348 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ348-inj : ∀ q q′ → M₄₃ₗ348 q ≡ M₄₃ₗ348 q′ → q ≡ q′
M₄₃ₗ348-inj fzero fzero refl = refl
M₄₃ₗ348-inj fzero (fsuc fzero) ()
M₄₃ₗ348-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ348-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ348-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ348-inj (fsuc fzero) fzero ()
M₄₃ₗ348-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ348-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ348-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ348-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ348-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ348-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ348-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ348-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ348-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ348-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ348-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ348-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ348-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ348-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ348-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ348-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ348-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ348-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ348-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ348 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ348 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ348 = line-bound≡ B₄₃ A₄₃ₗ348 6 refl

--   叶 349: 路径 (11, 10, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ349 : Fin 1 → Fin 3 → Trit
A₄₃ₗ349 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ349 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ349 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ349 fzero fzero = refl
orth₄₃ₗ349 fzero (fsuc fzero) = refl
hyp₄₃ₗ349 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ349 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ349 = line-bound≡ B₄₃ A₄₃ₗ349 9 refl

--   叶 350: 路径 (11, 10, 3), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ350 : Fin 1 → Fin 3 → Trit
A₄₃ₗ350 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ350 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ350 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ350 fzero fzero = refl
orth₄₃ₗ350 fzero (fsuc fzero) = refl
hyp₄₃ₗ350 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ350 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ350 = line-bound≡ B₄₃ A₄₃ₗ350 9 refl

--   叶 351: 路径 (11, 10, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ351 : Fin 2 → Fin 1
s₄₃ₗ351 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 352: 路径 (11, 10, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ352 : Fin 2 → Fin 1
s₄₃ₗ352 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 353: 路径 (11, 10, 4, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ353 : Fin 2 → Fin 1
s₄₃ₗ353 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 354: 路径 (11, 10, 4, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ354 : Fin 2 → Fin 1
s₄₃ₗ354 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 355: 路径 (11, 10, 4, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ355 : Fin 1 → Fin 3 → Trit
A₄₃ₗ355 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ355 : Fin 5 → Fin 7
M₄₃ₗ355 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ355 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ355 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ355 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ355 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ355 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ355 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ355 q)) k)) ≡ T₀
orth₄₃ₗ355 fzero fzero = refl
orth₄₃ₗ355 fzero (fsuc fzero) = refl
orth₄₃ₗ355 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ355 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ355 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ355-inj : ∀ q q′ → M₄₃ₗ355 q ≡ M₄₃ₗ355 q′ → q ≡ q′
M₄₃ₗ355-inj fzero fzero refl = refl
M₄₃ₗ355-inj fzero (fsuc fzero) ()
M₄₃ₗ355-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ355-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ355-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ355-inj (fsuc fzero) fzero ()
M₄₃ₗ355-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ355-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ355-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ355-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ355-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ355-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ355-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ355-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ355-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ355-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ355-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ355-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ355-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ355-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ355-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ355-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ355-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ355-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ355-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ355 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ355 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ355 = line-bound≡ B₄₃ A₄₃ₗ355 6 refl

--   叶 356: 路径 (11, 10, 4, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ356 : Fin 1 → Fin 3 → Trit
A₄₃ₗ356 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ356 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ356 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ356 fzero fzero = refl
orth₄₃ₗ356 fzero (fsuc fzero) = refl
hyp₄₃ₗ356 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ356 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ356 = line-bound≡ B₄₃ A₄₃ₗ356 9 refl

--   叶 357: 路径 (11, 10, 4, 3), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ357 : Fin 1 → Fin 3 → Trit
A₄₃ₗ357 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ357 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ357 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ357 fzero fzero = refl
orth₄₃ₗ357 fzero (fsuc fzero) = refl
hyp₄₃ₗ357 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ357 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ357 = line-bound≡ B₄₃ A₄₃ₗ357 9 refl

--   叶 358: 路径 (11, 10, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ358 : Fin 2 → Fin 1
s₄₃ₗ358 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 359: 路径 (11, 10, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ359 : Fin 1 → Fin 1
s₄₃ₗ359 = (λ { fzero → fzero })

--   叶 360: 路径 (11, 10, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ360 : Fin 1 → Fin 1
s₄₃ₗ360 = (λ { fzero → fzero })

--   叶 361: 路径 (11, 10, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ361 : Fin 1 → Fin 3 → Trit
A₄₃ₗ361 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ361 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ361 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ361 fzero fzero = refl
orth₄₃ₗ361 fzero (fsuc fzero) = refl
hyp₄₃ₗ361 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ361 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ361 = line-bound≡ B₄₃ A₄₃ₗ361 9 refl

--   叶 362: 路径 (11, 10, 8), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ362 : Fin 1 → Fin 3 → Trit
A₄₃ₗ362 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ362 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ362 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ362 fzero fzero = refl
orth₄₃ₗ362 fzero (fsuc fzero) = refl
hyp₄₃ₗ362 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ362 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ362 = line-bound≡ B₄₃ A₄₃ₗ362 9 refl

--   叶 363: 路径 (11, 10, 9), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ363 : Fin 1 → Fin 3 → Trit
A₄₃ₗ363 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ363 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ363 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ363 fzero fzero = refl
orth₄₃ₗ363 fzero (fsuc fzero) = refl
hyp₄₃ₗ363 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ363 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ363 = line-bound≡ B₄₃ A₄₃ₗ363 9 refl

--   叶 364: 路径 (11, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 12（flatten, 9）
orth₄₃ₗ364 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ10 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ364 fzero fzero = refl
orth₄₃ₗ364 fzero (fsuc fzero) = refl
orth₄₃ₗ364 (fsuc fzero) fzero = refl
orth₄₃ₗ364 (fsuc fzero) (fsuc fzero) = refl

--   叶 365: 路径 (11, 11), 选格 [0, 1], 平面, 块 11; 证书: 轨道 15（flatten, 9）
orth₄₃ₗ365 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ11 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ365 fzero fzero = refl
orth₄₃ₗ365 fzero (fsuc fzero) = refl
orth₄₃ₗ365 (fsuc fzero) fzero = refl
orth₄₃ₗ365 (fsuc fzero) (fsuc fzero) = refl

--   叶 366: 路径 (12, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ366 : Fin 2 → Fin 1
s₄₃ₗ366 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 367: 路径 (12, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ367 : Fin 2 → Fin 1
s₄₃ₗ367 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 368: 路径 (12, 1, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ368 : Fin 2 → Fin 1
s₄₃ₗ368 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 369: 路径 (12, 1, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ369 : Fin 2 → Fin 1
s₄₃ₗ369 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 370: 路径 (12, 1, 1, 1, 1), 选格 [0, 1, 2, 3, 4], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ370 : Fin 1 → Fin 3 → Trit
A₄₃ₗ370 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ370 : Fin 5 → Fin 5
M₄₃ₗ370 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ370 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ370 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ370 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ370 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ370 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ370 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ370 q)) k)) ≡ T₀
orth₄₃ₗ370 fzero fzero = refl
orth₄₃ₗ370 fzero (fsuc fzero) = refl
orth₄₃ₗ370 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ370 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ370 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ370-inj : ∀ q q′ → M₄₃ₗ370 q ≡ M₄₃ₗ370 q′ → q ≡ q′
M₄₃ₗ370-inj fzero fzero refl = refl
M₄₃ₗ370-inj fzero (fsuc fzero) ()
M₄₃ₗ370-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ370-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ370-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ370-inj (fsuc fzero) fzero ()
M₄₃ₗ370-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ370-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ370-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ370-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ370-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ370-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ370-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ370-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ370-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ370-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ370-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ370-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ370-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ370-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ370-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ370-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ370-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ370-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ370-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ370 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ370 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ370 = line-bound≡ B₄₃ A₄₃ₗ370 6 refl

--   叶 371: 路径 (12, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ371 : Fin 2 → Fin 1
s₄₃ₗ371 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 372: 路径 (12, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ372 : Fin 2 → Fin 1
s₄₃ₗ372 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 373: 路径 (12, 2, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ373 : Fin 2 → Fin 1
s₄₃ₗ373 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 374: 路径 (12, 2, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ374 : Fin 2 → Fin 1
s₄₃ₗ374 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 375: 路径 (12, 2, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ375 : Fin 1 → Fin 3 → Trit
A₄₃ₗ375 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ375 : Fin 5 → Fin 6
M₄₃ₗ375 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ375 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ375 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ375 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ375 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ375 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ375 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ375 q)) k)) ≡ T₀
orth₄₃ₗ375 fzero fzero = refl
orth₄₃ₗ375 fzero (fsuc fzero) = refl
orth₄₃ₗ375 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ375 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ375 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ375-inj : ∀ q q′ → M₄₃ₗ375 q ≡ M₄₃ₗ375 q′ → q ≡ q′
M₄₃ₗ375-inj fzero fzero refl = refl
M₄₃ₗ375-inj fzero (fsuc fzero) ()
M₄₃ₗ375-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ375-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ375-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ375-inj (fsuc fzero) fzero ()
M₄₃ₗ375-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ375-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ375-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ375-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ375-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ375-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ375-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ375-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ375-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ375-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ375-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ375-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ375-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ375-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ375-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ375-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ375-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ375-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ375-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ375 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ375 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ375 = line-bound≡ B₄₃ A₄₃ₗ375 6 refl

--   叶 376: 路径 (12, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ376 : Fin 2 → Fin 1
s₄₃ₗ376 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 377: 路径 (12, 3), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ377 : Fin 1 → Fin 3 → Trit
A₄₃ₗ377 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ377 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ377 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ377 fzero fzero = refl
orth₄₃ₗ377 fzero (fsuc fzero) = refl
hyp₄₃ₗ377 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ377 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ377 = line-bound≡ B₄₃ A₄₃ₗ377 9 refl

--   叶 378: 路径 (12, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ378 : Fin 2 → Fin 1
s₄₃ₗ378 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 379: 路径 (12, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ379 : Fin 2 → Fin 1
s₄₃ₗ379 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 380: 路径 (12, 4, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ380 : Fin 2 → Fin 1
s₄₃ₗ380 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 381: 路径 (12, 4, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ381 : Fin 2 → Fin 1
s₄₃ₗ381 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 382: 路径 (12, 4, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ382 : Fin 1 → Fin 3 → Trit
A₄₃ₗ382 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ382 : Fin 5 → Fin 6
M₄₃ₗ382 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ382 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ382 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ382 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ382 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ382 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ382 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ382 q)) k)) ≡ T₀
orth₄₃ₗ382 fzero fzero = refl
orth₄₃ₗ382 fzero (fsuc fzero) = refl
orth₄₃ₗ382 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ382 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ382 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ382-inj : ∀ q q′ → M₄₃ₗ382 q ≡ M₄₃ₗ382 q′ → q ≡ q′
M₄₃ₗ382-inj fzero fzero refl = refl
M₄₃ₗ382-inj fzero (fsuc fzero) ()
M₄₃ₗ382-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ382-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ382-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ382-inj (fsuc fzero) fzero ()
M₄₃ₗ382-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ382-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ382-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ382-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ382-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ382-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ382-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ382-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ382-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ382-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ382-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ382-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ382-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ382-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ382-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ382-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ382-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ382-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ382-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ382 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ382 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ382 = line-bound≡ B₄₃ A₄₃ₗ382 6 refl

--   叶 383: 路径 (12, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ383 : Fin 2 → Fin 1
s₄₃ₗ383 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 384: 路径 (12, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ384 : Fin 2 → Fin 1
s₄₃ₗ384 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 385: 路径 (12, 4, 2, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ385 : Fin 2 → Fin 1
s₄₃ₗ385 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 386: 路径 (12, 4, 2, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ386 : Fin 2 → Fin 1
s₄₃ₗ386 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 387: 路径 (12, 4, 2, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ387 : Fin 1 → Fin 3 → Trit
A₄₃ₗ387 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ387 : Fin 5 → Fin 7
M₄₃ₗ387 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ387 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ387 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ387 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ387 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ387 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ387 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ387 q)) k)) ≡ T₀
orth₄₃ₗ387 fzero fzero = refl
orth₄₃ₗ387 fzero (fsuc fzero) = refl
orth₄₃ₗ387 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ387 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ387 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ387-inj : ∀ q q′ → M₄₃ₗ387 q ≡ M₄₃ₗ387 q′ → q ≡ q′
M₄₃ₗ387-inj fzero fzero refl = refl
M₄₃ₗ387-inj fzero (fsuc fzero) ()
M₄₃ₗ387-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ387-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ387-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ387-inj (fsuc fzero) fzero ()
M₄₃ₗ387-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ387-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ387-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ387-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ387-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ387-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ387-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ387-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ387-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ387-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ387-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ387-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ387-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ387-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ387-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ387-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ387-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ387-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ387-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ387 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ387 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ387 = line-bound≡ B₄₃ A₄₃ₗ387 6 refl

--   叶 388: 路径 (12, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ388 : Fin 2 → Fin 1
s₄₃ₗ388 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 389: 路径 (12, 4, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ389 : Fin 1 → Fin 3 → Trit
A₄₃ₗ389 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ389 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ389 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ389 fzero fzero = refl
orth₄₃ₗ389 fzero (fsuc fzero) = refl
hyp₄₃ₗ389 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ389 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ389 = line-bound≡ B₄₃ A₄₃ₗ389 9 refl

--   叶 390: 路径 (12, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ390 : Fin 2 → Fin 1
s₄₃ₗ390 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 391: 路径 (12, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ391 : Fin 1 → Fin 1
s₄₃ₗ391 = (λ { fzero → fzero })

--   叶 392: 路径 (12, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ392 : Fin 1 → Fin 1
s₄₃ₗ392 = (λ { fzero → fzero })

--   叶 393: 路径 (12, 7), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ393 : Fin 1 → Fin 3 → Trit
A₄₃ₗ393 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ393 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ393 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ393 fzero fzero = refl
orth₄₃ₗ393 fzero (fsuc fzero) = refl
hyp₄₃ₗ393 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ393 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ393 = line-bound≡ B₄₃ A₄₃ₗ393 9 refl

--   叶 394: 路径 (12, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ394 : Fin 2 → Fin 1
s₄₃ₗ394 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 395: 路径 (12, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ395 : Fin 2 → Fin 1
s₄₃ₗ395 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 396: 路径 (12, 8, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ396 : Fin 2 → Fin 1
s₄₃ₗ396 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 397: 路径 (12, 8, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ397 : Fin 2 → Fin 1
s₄₃ₗ397 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 398: 路径 (12, 8, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ398 : Fin 1 → Fin 3 → Trit
A₄₃ₗ398 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ398 : Fin 5 → Fin 6
M₄₃ₗ398 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ398 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ398 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ398 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ398 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ398 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ398 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ398 q)) k)) ≡ T₀
orth₄₃ₗ398 fzero fzero = refl
orth₄₃ₗ398 fzero (fsuc fzero) = refl
orth₄₃ₗ398 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ398 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ398 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ398-inj : ∀ q q′ → M₄₃ₗ398 q ≡ M₄₃ₗ398 q′ → q ≡ q′
M₄₃ₗ398-inj fzero fzero refl = refl
M₄₃ₗ398-inj fzero (fsuc fzero) ()
M₄₃ₗ398-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ398-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ398-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ398-inj (fsuc fzero) fzero ()
M₄₃ₗ398-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ398-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ398-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ398-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ398-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ398-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ398-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ398-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ398-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ398-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ398-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ398-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ398-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ398-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ398-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ398-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ398-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ398-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ398-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ398 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ398 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ398 = line-bound≡ B₄₃ A₄₃ₗ398 6 refl

--   叶 399: 路径 (12, 8, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ399 : Fin 2 → Fin 1
s₄₃ₗ399 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 400: 路径 (12, 8, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ400 : Fin 2 → Fin 1
s₄₃ₗ400 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 401: 路径 (12, 8, 2, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ401 : Fin 2 → Fin 1
s₄₃ₗ401 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 402: 路径 (12, 8, 2, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ402 : Fin 2 → Fin 1
s₄₃ₗ402 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 403: 路径 (12, 8, 2, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ403 : Fin 1 → Fin 3 → Trit
A₄₃ₗ403 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ403 : Fin 5 → Fin 7
M₄₃ₗ403 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ403 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ403 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ403 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ403 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ403 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ403 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ403 q)) k)) ≡ T₀
orth₄₃ₗ403 fzero fzero = refl
orth₄₃ₗ403 fzero (fsuc fzero) = refl
orth₄₃ₗ403 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ403 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ403 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ403-inj : ∀ q q′ → M₄₃ₗ403 q ≡ M₄₃ₗ403 q′ → q ≡ q′
M₄₃ₗ403-inj fzero fzero refl = refl
M₄₃ₗ403-inj fzero (fsuc fzero) ()
M₄₃ₗ403-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ403-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ403-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ403-inj (fsuc fzero) fzero ()
M₄₃ₗ403-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ403-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ403-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ403-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ403-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ403-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ403-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ403-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ403-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ403-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ403-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ403-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ403-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ403-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ403-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ403-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ403-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ403-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ403-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ403 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ403 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ403 = line-bound≡ B₄₃ A₄₃ₗ403 6 refl

--   叶 404: 路径 (12, 8, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ404 : Fin 2 → Fin 1
s₄₃ₗ404 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 405: 路径 (12, 8, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ405 : Fin 1 → Fin 3 → Trit
A₄₃ₗ405 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ405 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ405 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ405 fzero fzero = refl
orth₄₃ₗ405 fzero (fsuc fzero) = refl
hyp₄₃ₗ405 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ405 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ405 = line-bound≡ B₄₃ A₄₃ₗ405 9 refl

--   叶 406: 路径 (12, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ406 : Fin 2 → Fin 1
s₄₃ₗ406 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 407: 路径 (12, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ407 : Fin 2 → Fin 1
s₄₃ₗ407 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 408: 路径 (12, 8, 4, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ408 : Fin 2 → Fin 1
s₄₃ₗ408 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 409: 路径 (12, 8, 4, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ409 : Fin 2 → Fin 1
s₄₃ₗ409 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 410: 路径 (12, 8, 4, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ410 : Fin 1 → Fin 3 → Trit
A₄₃ₗ410 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ410 : Fin 5 → Fin 7
M₄₃ₗ410 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ410 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ410 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ410 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ410 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ410 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ410 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ410 q)) k)) ≡ T₀
orth₄₃ₗ410 fzero fzero = refl
orth₄₃ₗ410 fzero (fsuc fzero) = refl
orth₄₃ₗ410 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ410 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ410 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ410-inj : ∀ q q′ → M₄₃ₗ410 q ≡ M₄₃ₗ410 q′ → q ≡ q′
M₄₃ₗ410-inj fzero fzero refl = refl
M₄₃ₗ410-inj fzero (fsuc fzero) ()
M₄₃ₗ410-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ410-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ410-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ410-inj (fsuc fzero) fzero ()
M₄₃ₗ410-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ410-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ410-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ410-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ410-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ410-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ410-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ410-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ410-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ410-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ410-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ410-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ410-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ410-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ410-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ410-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ410-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ410-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ410-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ410 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ410 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ410 = line-bound≡ B₄₃ A₄₃ₗ410 6 refl

--   叶 411: 路径 (12, 8, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ411 : Fin 2 → Fin 1
s₄₃ₗ411 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 412: 路径 (12, 8, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ412 : Fin 2 → Fin 1
s₄₃ₗ412 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 413: 路径 (12, 8, 4, 2, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ413 : Fin 2 → Fin 1
s₄₃ₗ413 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 414: 路径 (12, 8, 4, 2, 1, 1, 1, 0, 0), 选格 [7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ414 : Fin 2 → Fin 1
s₄₃ₗ414 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 415: 路径 (12, 8, 4, 2, 1, 1, 1, 1), 选格 [1, 4, 5, 6, 7], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ415 : Fin 1 → Fin 3 → Trit
A₄₃ₗ415 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ415 : Fin 5 → Fin 8
M₄₃ₗ415 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ415 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ415 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ415 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ415 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ415 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ415 c k) ⊗ (ω₄₃ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ415 q)) k)) ≡ T₀
orth₄₃ₗ415 fzero fzero = refl
orth₄₃ₗ415 fzero (fsuc fzero) = refl
orth₄₃ₗ415 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ415 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ415 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ415-inj : ∀ q q′ → M₄₃ₗ415 q ≡ M₄₃ₗ415 q′ → q ≡ q′
M₄₃ₗ415-inj fzero fzero refl = refl
M₄₃ₗ415-inj fzero (fsuc fzero) ()
M₄₃ₗ415-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ415-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ415-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ415-inj (fsuc fzero) fzero ()
M₄₃ₗ415-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ415-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ415-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ415-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ415-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ415-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ415-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ415-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ415-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ415-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ415-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ415-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ415-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ415-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ415-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ415-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ415-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ415-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ415-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ415 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ415 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ415 = line-bound≡ B₄₃ A₄₃ₗ415 6 refl

--   叶 416: 路径 (12, 8, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ416 : Fin 2 → Fin 1
s₄₃ₗ416 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 417: 路径 (12, 8, 4, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ417 : Fin 1 → Fin 3 → Trit
A₄₃ₗ417 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ417 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ417 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ417 fzero fzero = refl
orth₄₃ₗ417 fzero (fsuc fzero) = refl
hyp₄₃ₗ417 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ417 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ417 = line-bound≡ B₄₃ A₄₃ₗ417 9 refl

--   叶 418: 路径 (12, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ418 : Fin 2 → Fin 1
s₄₃ₗ418 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 419: 路径 (12, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ419 : Fin 1 → Fin 1
s₄₃ₗ419 = (λ { fzero → fzero })

--   叶 420: 路径 (12, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ420 : Fin 1 → Fin 1
s₄₃ₗ420 = (λ { fzero → fzero })

--   叶 421: 路径 (12, 8, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ421 : Fin 1 → Fin 3 → Trit
A₄₃ₗ421 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ421 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ421 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ421 fzero fzero = refl
orth₄₃ₗ421 fzero (fsuc fzero) = refl
hyp₄₃ₗ421 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ421 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ421 = line-bound≡ B₄₃ A₄₃ₗ421 9 refl

--   叶 422: 路径 (12, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ422 : Fin 2 → Fin 1
s₄₃ₗ422 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 423: 路径 (12, 9, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ423 : Fin 2 → Fin 1
s₄₃ₗ423 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 424: 路径 (12, 9, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ424 : Fin 2 → Fin 1
s₄₃ₗ424 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 425: 路径 (12, 9, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ425 : Fin 2 → Fin 1
s₄₃ₗ425 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 426: 路径 (12, 9, 1, 1, 1), 选格 [0, 1, 2, 3, 4], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ426 : Fin 1 → Fin 3 → Trit
A₄₃ₗ426 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ426 : Fin 5 → Fin 5
M₄₃ₗ426 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ426 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ426 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ426 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ426 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ426 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ426 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ426 q)) k)) ≡ T₀
orth₄₃ₗ426 fzero fzero = refl
orth₄₃ₗ426 fzero (fsuc fzero) = refl
orth₄₃ₗ426 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ426 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ426 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ426-inj : ∀ q q′ → M₄₃ₗ426 q ≡ M₄₃ₗ426 q′ → q ≡ q′
M₄₃ₗ426-inj fzero fzero refl = refl
M₄₃ₗ426-inj fzero (fsuc fzero) ()
M₄₃ₗ426-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ426-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ426-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ426-inj (fsuc fzero) fzero ()
M₄₃ₗ426-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ426-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ426-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ426-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ426-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ426-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ426-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ426-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ426-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ426-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ426-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ426-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ426-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ426-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ426-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ426-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ426-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ426-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ426-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ426 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ426 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ426 = line-bound≡ B₄₃ A₄₃ₗ426 6 refl

--   叶 427: 路径 (12, 9, 2), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ427 : Fin 1 → Fin 3 → Trit
A₄₃ₗ427 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ427 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ427 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ427 fzero fzero = refl
orth₄₃ₗ427 fzero (fsuc fzero) = refl
hyp₄₃ₗ427 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ427 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ427 = line-bound≡ B₄₃ A₄₃ₗ427 9 refl

--   叶 428: 路径 (12, 9, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ428 : Fin 1 → Fin 3 → Trit
A₄₃ₗ428 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ428 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ428 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ428 fzero fzero = refl
orth₄₃ₗ428 fzero (fsuc fzero) = refl
hyp₄₃ₗ428 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ428 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ428 = line-bound≡ B₄₃ A₄₃ₗ428 9 refl

--   叶 429: 路径 (12, 9, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ429 : Fin 2 → Fin 1
s₄₃ₗ429 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 430: 路径 (12, 9, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ430 : Fin 2 → Fin 1
s₄₃ₗ430 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 431: 路径 (12, 9, 4, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ431 : Fin 2 → Fin 1
s₄₃ₗ431 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 432: 路径 (12, 9, 4, 1, 1, 1), 选格 [0, 1, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ432 : Fin 1 → Fin 3 → Trit
A₄₃ₗ432 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ432 : Fin 5 → Fin 6
M₄₃ₗ432 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ432 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ432 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ432 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ432 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ432 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ432 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ432 q)) k)) ≡ T₀
orth₄₃ₗ432 fzero fzero = refl
orth₄₃ₗ432 fzero (fsuc fzero) = refl
orth₄₃ₗ432 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ432 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ432 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ432-inj : ∀ q q′ → M₄₃ₗ432 q ≡ M₄₃ₗ432 q′ → q ≡ q′
M₄₃ₗ432-inj fzero fzero refl = refl
M₄₃ₗ432-inj fzero (fsuc fzero) ()
M₄₃ₗ432-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ432-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ432-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ432-inj (fsuc fzero) fzero ()
M₄₃ₗ432-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ432-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ432-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ432-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ432-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ432-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ432-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ432-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ432-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ432-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ432-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ432-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ432-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ432-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ432-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ432-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ432-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ432-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ432-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ432 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ432 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ432 = line-bound≡ B₄₃ A₄₃ₗ432 6 refl

--   叶 433: 路径 (12, 9, 4, 2), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ433 : Fin 1 → Fin 3 → Trit
A₄₃ₗ433 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ433 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ433 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ433 fzero fzero = refl
orth₄₃ₗ433 fzero (fsuc fzero) = refl
hyp₄₃ₗ433 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ433 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ433 = line-bound≡ B₄₃ A₄₃ₗ433 9 refl

--   叶 434: 路径 (12, 9, 4, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ434 : Fin 1 → Fin 3 → Trit
A₄₃ₗ434 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ434 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ434 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ434 fzero fzero = refl
orth₄₃ₗ434 fzero (fsuc fzero) = refl
hyp₄₃ₗ434 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ434 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ434 = line-bound≡ B₄₃ A₄₃ₗ434 9 refl

--   叶 435: 路径 (12, 9, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ435 : Fin 2 → Fin 1
s₄₃ₗ435 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 436: 路径 (12, 9, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ436 : Fin 1 → Fin 1
s₄₃ₗ436 = (λ { fzero → fzero })

--   叶 437: 路径 (12, 9, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ437 : Fin 1 → Fin 1
s₄₃ₗ437 = (λ { fzero → fzero })

--   叶 438: 路径 (12, 9, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ438 : Fin 1 → Fin 3 → Trit
A₄₃ₗ438 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ438 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ438 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ438 fzero fzero = refl
orth₄₃ₗ438 fzero (fsuc fzero) = refl
hyp₄₃ₗ438 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ438 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ438 = line-bound≡ B₄₃ A₄₃ₗ438 9 refl

--   叶 439: 路径 (12, 9, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ439 : Fin 2 → Fin 1
s₄₃ₗ439 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 440: 路径 (12, 9, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ440 : Fin 2 → Fin 1
s₄₃ₗ440 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 441: 路径 (12, 9, 8, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ441 : Fin 2 → Fin 1
s₄₃ₗ441 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 442: 路径 (12, 9, 8, 1, 1, 1), 选格 [0, 1, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ442 : Fin 1 → Fin 3 → Trit
A₄₃ₗ442 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ442 : Fin 5 → Fin 6
M₄₃ₗ442 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ442 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ442 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ442 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ442 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ442 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ442 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ442 q)) k)) ≡ T₀
orth₄₃ₗ442 fzero fzero = refl
orth₄₃ₗ442 fzero (fsuc fzero) = refl
orth₄₃ₗ442 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ442 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ442 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ442-inj : ∀ q q′ → M₄₃ₗ442 q ≡ M₄₃ₗ442 q′ → q ≡ q′
M₄₃ₗ442-inj fzero fzero refl = refl
M₄₃ₗ442-inj fzero (fsuc fzero) ()
M₄₃ₗ442-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ442-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ442-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ442-inj (fsuc fzero) fzero ()
M₄₃ₗ442-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ442-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ442-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ442-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ442-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ442-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ442-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ442-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ442-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ442-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ442-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ442-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ442-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ442-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ442-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ442-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ442-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ442-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ442-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ442 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ442 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ442 = line-bound≡ B₄₃ A₄₃ₗ442 6 refl

--   叶 443: 路径 (12, 9, 8, 2), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ443 : Fin 1 → Fin 3 → Trit
A₄₃ₗ443 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ443 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ443 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ443 fzero fzero = refl
orth₄₃ₗ443 fzero (fsuc fzero) = refl
hyp₄₃ₗ443 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ443 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ443 = line-bound≡ B₄₃ A₄₃ₗ443 9 refl

--   叶 444: 路径 (12, 9, 8, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ444 : Fin 1 → Fin 3 → Trit
A₄₃ₗ444 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ444 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ444 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ444 fzero fzero = refl
orth₄₃ₗ444 fzero (fsuc fzero) = refl
hyp₄₃ₗ444 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ444 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ444 = line-bound≡ B₄₃ A₄₃ₗ444 9 refl

--   叶 445: 路径 (12, 9, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ445 : Fin 2 → Fin 1
s₄₃ₗ445 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 446: 路径 (12, 9, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ446 : Fin 2 → Fin 1
s₄₃ₗ446 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 447: 路径 (12, 9, 8, 4, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ447 : Fin 2 → Fin 1
s₄₃ₗ447 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 448: 路径 (12, 9, 8, 4, 1, 1, 1), 选格 [0, 1, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ448 : Fin 1 → Fin 3 → Trit
A₄₃ₗ448 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ448 : Fin 5 → Fin 7
M₄₃ₗ448 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ448 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ448 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ448 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ448 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ448 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ448 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ448 q)) k)) ≡ T₀
orth₄₃ₗ448 fzero fzero = refl
orth₄₃ₗ448 fzero (fsuc fzero) = refl
orth₄₃ₗ448 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ448 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ448 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ448-inj : ∀ q q′ → M₄₃ₗ448 q ≡ M₄₃ₗ448 q′ → q ≡ q′
M₄₃ₗ448-inj fzero fzero refl = refl
M₄₃ₗ448-inj fzero (fsuc fzero) ()
M₄₃ₗ448-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ448-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ448-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ448-inj (fsuc fzero) fzero ()
M₄₃ₗ448-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ448-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ448-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ448-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ448-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ448-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ448-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ448-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ448-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ448-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ448-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ448-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ448-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ448-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ448-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ448-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ448-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ448-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ448-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ448 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ448 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ448 = line-bound≡ B₄₃ A₄₃ₗ448 6 refl

--   叶 449: 路径 (12, 9, 8, 4, 2), 选格 [1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ449 : Fin 1 → Fin 3 → Trit
A₄₃ₗ449 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ449 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ449 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ449 fzero fzero = refl
orth₄₃ₗ449 fzero (fsuc fzero) = refl
hyp₄₃ₗ449 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ449 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ449 = line-bound≡ B₄₃ A₄₃ₗ449 9 refl

--   叶 450: 路径 (12, 9, 8, 4, 3), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ450 : Fin 1 → Fin 3 → Trit
A₄₃ₗ450 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ450 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ450 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₃ₗ450 fzero fzero = refl
orth₄₃ₗ450 fzero (fsuc fzero) = refl
hyp₄₃ₗ450 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ450 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ450 = line-bound≡ B₄₃ A₄₃ₗ450 9 refl

--   叶 451: 路径 (12, 9, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ451 : Fin 2 → Fin 1
s₄₃ₗ451 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 452: 路径 (12, 9, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ452 : Fin 1 → Fin 1
s₄₃ₗ452 = (λ { fzero → fzero })

--   叶 453: 路径 (12, 9, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ453 : Fin 1 → Fin 1
s₄₃ₗ453 = (λ { fzero → fzero })

--   叶 454: 路径 (12, 9, 8, 7), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ454 : Fin 1 → Fin 3 → Trit
A₄₃ₗ454 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ454 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ454 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ454 fzero fzero = refl
orth₄₃ₗ454 fzero (fsuc fzero) = refl
hyp₄₃ₗ454 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ454 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ454 = line-bound≡ B₄₃ A₄₃ₗ454 9 refl

--   叶 455: 路径 (12, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ455 : Fin 2 → Fin 1
s₄₃ₗ455 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 456: 路径 (12, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₃ₗ456 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ9 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ456 fzero fzero = refl
orth₄₃ₗ456 fzero (fsuc fzero) = refl
orth₄₃ₗ456 (fsuc fzero) fzero = refl
orth₄₃ₗ456 (fsuc fzero) (fsuc fzero) = refl

--   叶 457: 路径 (12, 10, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ457 : Fin 2 → Fin 1
s₄₃ₗ457 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 458: 路径 (12, 10, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ458 : Fin 2 → Fin 1
s₄₃ₗ458 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 459: 路径 (12, 10, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ459 : Fin 2 → Fin 1
s₄₃ₗ459 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 460: 路径 (12, 10, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ460 : Fin 2 → Fin 1
s₄₃ₗ460 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 461: 路径 (12, 10, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ461 : Fin 1 → Fin 3 → Trit
A₄₃ₗ461 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ461 : Fin 5 → Fin 6
M₄₃ₗ461 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ461 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ461 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ461 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ461 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ461 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ461 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ461 q)) k)) ≡ T₀
orth₄₃ₗ461 fzero fzero = refl
orth₄₃ₗ461 fzero (fsuc fzero) = refl
orth₄₃ₗ461 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ461 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ461 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ461-inj : ∀ q q′ → M₄₃ₗ461 q ≡ M₄₃ₗ461 q′ → q ≡ q′
M₄₃ₗ461-inj fzero fzero refl = refl
M₄₃ₗ461-inj fzero (fsuc fzero) ()
M₄₃ₗ461-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ461-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ461-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ461-inj (fsuc fzero) fzero ()
M₄₃ₗ461-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ461-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ461-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ461-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ461-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ461-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ461-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ461-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ461-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ461-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ461-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ461-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ461-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ461-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ461-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ461-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ461-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ461-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ461-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ461 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ461 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ461 = line-bound≡ B₄₃ A₄₃ₗ461 6 refl

--   叶 462: 路径 (12, 10, 2), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ462 : Fin 1 → Fin 3 → Trit
A₄₃ₗ462 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ462 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ462 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ462 fzero fzero = refl
orth₄₃ₗ462 fzero (fsuc fzero) = refl
hyp₄₃ₗ462 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ462 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ462 = line-bound≡ B₄₃ A₄₃ₗ462 9 refl

--   叶 463: 路径 (12, 10, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ463 : Fin 1 → Fin 3 → Trit
A₄₃ₗ463 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ463 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ463 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ463 fzero fzero = refl
orth₄₃ₗ463 fzero (fsuc fzero) = refl
hyp₄₃ₗ463 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ463 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ463 = line-bound≡ B₄₃ A₄₃ₗ463 9 refl

--   叶 464: 路径 (12, 10, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ464 : Fin 2 → Fin 1
s₄₃ₗ464 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 465: 路径 (12, 10, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ465 : Fin 2 → Fin 1
s₄₃ₗ465 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 466: 路径 (12, 10, 4, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ466 : Fin 2 → Fin 1
s₄₃ₗ466 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 467: 路径 (12, 10, 4, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ467 : Fin 2 → Fin 1
s₄₃ₗ467 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 468: 路径 (12, 10, 4, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ468 : Fin 1 → Fin 3 → Trit
A₄₃ₗ468 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ468 : Fin 5 → Fin 7
M₄₃ₗ468 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ468 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ468 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ468 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ468 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ468 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ468 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ468 q)) k)) ≡ T₀
orth₄₃ₗ468 fzero fzero = refl
orth₄₃ₗ468 fzero (fsuc fzero) = refl
orth₄₃ₗ468 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ468 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ468 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ468-inj : ∀ q q′ → M₄₃ₗ468 q ≡ M₄₃ₗ468 q′ → q ≡ q′
M₄₃ₗ468-inj fzero fzero refl = refl
M₄₃ₗ468-inj fzero (fsuc fzero) ()
M₄₃ₗ468-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ468-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ468-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ468-inj (fsuc fzero) fzero ()
M₄₃ₗ468-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ468-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ468-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ468-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ468-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ468-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ468-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ468-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ468-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ468-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ468-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ468-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ468-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ468-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ468-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ468-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ468-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ468-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ468-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ468 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ468 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ468 = line-bound≡ B₄₃ A₄₃ₗ468 6 refl

--   叶 469: 路径 (12, 10, 4, 2), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ469 : Fin 1 → Fin 3 → Trit
A₄₃ₗ469 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ469 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ469 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ469 fzero fzero = refl
orth₄₃ₗ469 fzero (fsuc fzero) = refl
hyp₄₃ₗ469 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ469 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ469 = line-bound≡ B₄₃ A₄₃ₗ469 9 refl

--   叶 470: 路径 (12, 10, 4, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ470 : Fin 1 → Fin 3 → Trit
A₄₃ₗ470 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ470 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ470 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ470 fzero fzero = refl
orth₄₃ₗ470 fzero (fsuc fzero) = refl
hyp₄₃ₗ470 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ470 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ470 = line-bound≡ B₄₃ A₄₃ₗ470 9 refl

--   叶 471: 路径 (12, 10, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ471 : Fin 2 → Fin 1
s₄₃ₗ471 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 472: 路径 (12, 10, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ472 : Fin 1 → Fin 1
s₄₃ₗ472 = (λ { fzero → fzero })

--   叶 473: 路径 (12, 10, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ473 : Fin 1 → Fin 1
s₄₃ₗ473 = (λ { fzero → fzero })

--   叶 474: 路径 (12, 10, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ474 : Fin 1 → Fin 3 → Trit
A₄₃ₗ474 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ474 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ474 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ474 fzero fzero = refl
orth₄₃ₗ474 fzero (fsuc fzero) = refl
hyp₄₃ₗ474 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ474 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ474 = line-bound≡ B₄₃ A₄₃ₗ474 9 refl

--   叶 475: 路径 (12, 10, 8), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ475 : Fin 1 → Fin 3 → Trit
A₄₃ₗ475 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ475 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ475 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ475 fzero fzero = refl
orth₄₃ₗ475 fzero (fsuc fzero) = refl
hyp₄₃ₗ475 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ475 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ475 = line-bound≡ B₄₃ A₄₃ₗ475 9 refl

--   叶 476: 路径 (12, 10, 9), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ476 : Fin 1 → Fin 3 → Trit
A₄₃ₗ476 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ476 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ476 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ476 fzero fzero = refl
orth₄₃ₗ476 fzero (fsuc fzero) = refl
hyp₄₃ₗ476 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ476 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ476 = line-bound≡ B₄₃ A₄₃ₗ476 9 refl

--   叶 477: 路径 (12, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 12（flatten, 9）
orth₄₃ₗ477 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ10 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ477 fzero fzero = refl
orth₄₃ₗ477 fzero (fsuc fzero) = refl
orth₄₃ₗ477 (fsuc fzero) fzero = refl
orth₄₃ₗ477 (fsuc fzero) (fsuc fzero) = refl

--   叶 478: 路径 (12, 11, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ478 : Fin 2 → Fin 1
s₄₃ₗ478 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 479: 路径 (12, 11, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ479 : Fin 2 → Fin 1
s₄₃ₗ479 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 480: 路径 (12, 11, 1, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ480 : Fin 2 → Fin 1
s₄₃ₗ480 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 481: 路径 (12, 11, 1, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ481 : Fin 2 → Fin 1
s₄₃ₗ481 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 482: 路径 (12, 11, 1, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ482 : Fin 1 → Fin 3 → Trit
A₄₃ₗ482 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ482 : Fin 5 → Fin 6
M₄₃ₗ482 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ482 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ482 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ482 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ482 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ482 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ482 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ482 q)) k)) ≡ T₀
orth₄₃ₗ482 fzero fzero = refl
orth₄₃ₗ482 fzero (fsuc fzero) = refl
orth₄₃ₗ482 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ482 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ482 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ482-inj : ∀ q q′ → M₄₃ₗ482 q ≡ M₄₃ₗ482 q′ → q ≡ q′
M₄₃ₗ482-inj fzero fzero refl = refl
M₄₃ₗ482-inj fzero (fsuc fzero) ()
M₄₃ₗ482-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ482-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ482-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ482-inj (fsuc fzero) fzero ()
M₄₃ₗ482-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ482-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ482-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ482-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ482-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ482-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ482-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ482-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ482-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ482-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ482-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ482-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ482-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ482-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ482-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ482-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ482-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ482-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ482-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ482 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ482 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ482 = line-bound≡ B₄₃ A₄₃ₗ482 6 refl

--   叶 483: 路径 (12, 11, 2), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ483 : Fin 1 → Fin 3 → Trit
A₄₃ₗ483 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ483 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ483 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ483 fzero fzero = refl
orth₄₃ₗ483 fzero (fsuc fzero) = refl
hyp₄₃ₗ483 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ483 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ483 = line-bound≡ B₄₃ A₄₃ₗ483 9 refl

--   叶 484: 路径 (12, 11, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ484 : Fin 1 → Fin 3 → Trit
A₄₃ₗ484 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ484 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ484 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ484 fzero fzero = refl
orth₄₃ₗ484 fzero (fsuc fzero) = refl
hyp₄₃ₗ484 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ484 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ484 = line-bound≡ B₄₃ A₄₃ₗ484 9 refl

--   叶 485: 路径 (12, 11, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ485 : Fin 2 → Fin 1
s₄₃ₗ485 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 486: 路径 (12, 11, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ486 : Fin 2 → Fin 1
s₄₃ₗ486 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 487: 路径 (12, 11, 4, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ487 : Fin 2 → Fin 1
s₄₃ₗ487 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 488: 路径 (12, 11, 4, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ488 : Fin 2 → Fin 1
s₄₃ₗ488 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 489: 路径 (12, 11, 4, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ489 : Fin 1 → Fin 3 → Trit
A₄₃ₗ489 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ489 : Fin 5 → Fin 7
M₄₃ₗ489 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ489 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ489 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ489 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ489 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ489 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ489 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ489 q)) k)) ≡ T₀
orth₄₃ₗ489 fzero fzero = refl
orth₄₃ₗ489 fzero (fsuc fzero) = refl
orth₄₃ₗ489 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ489 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ489 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ489-inj : ∀ q q′ → M₄₃ₗ489 q ≡ M₄₃ₗ489 q′ → q ≡ q′
M₄₃ₗ489-inj fzero fzero refl = refl
M₄₃ₗ489-inj fzero (fsuc fzero) ()
M₄₃ₗ489-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ489-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ489-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ489-inj (fsuc fzero) fzero ()
M₄₃ₗ489-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ489-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ489-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ489-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ489-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ489-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ489-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ489-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ489-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ489-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ489-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ489-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ489-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ489-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ489-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ489-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ489-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ489-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ489-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ489 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ489 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ489 = line-bound≡ B₄₃ A₄₃ₗ489 6 refl

--   叶 490: 路径 (12, 11, 4, 2), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ490 : Fin 1 → Fin 3 → Trit
A₄₃ₗ490 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ490 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ490 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ490 fzero fzero = refl
orth₄₃ₗ490 fzero (fsuc fzero) = refl
hyp₄₃ₗ490 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ490 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ490 = line-bound≡ B₄₃ A₄₃ₗ490 9 refl

--   叶 491: 路径 (12, 11, 4, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ491 : Fin 1 → Fin 3 → Trit
A₄₃ₗ491 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ491 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ491 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ491 fzero fzero = refl
orth₄₃ₗ491 fzero (fsuc fzero) = refl
hyp₄₃ₗ491 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ491 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ491 = line-bound≡ B₄₃ A₄₃ₗ491 9 refl

--   叶 492: 路径 (12, 11, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ492 : Fin 2 → Fin 1
s₄₃ₗ492 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 493: 路径 (12, 11, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ493 : Fin 1 → Fin 1
s₄₃ₗ493 = (λ { fzero → fzero })

--   叶 494: 路径 (12, 11, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ494 : Fin 1 → Fin 1
s₄₃ₗ494 = (λ { fzero → fzero })

--   叶 495: 路径 (12, 11, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ495 : Fin 1 → Fin 3 → Trit
A₄₃ₗ495 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ495 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ495 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ495 fzero fzero = refl
orth₄₃ₗ495 fzero (fsuc fzero) = refl
hyp₄₃ₗ495 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ495 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ495 = line-bound≡ B₄₃ A₄₃ₗ495 9 refl

--   叶 496: 路径 (12, 11, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ496 : Fin 2 → Fin 1
s₄₃ₗ496 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 497: 路径 (12, 11, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ497 : Fin 2 → Fin 1
s₄₃ₗ497 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 498: 路径 (12, 11, 8, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ498 : Fin 2 → Fin 1
s₄₃ₗ498 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 499: 路径 (12, 11, 8, 1, 1, 1), 选格 [1, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ499 : Fin 1 → Fin 3 → Trit
A₄₃ₗ499 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ499 : Fin 5 → Fin 6
M₄₃ₗ499 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ499 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ499 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ499 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ499 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ499 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ499 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ499 q)) k)) ≡ T₀
orth₄₃ₗ499 fzero fzero = refl
orth₄₃ₗ499 fzero (fsuc fzero) = refl
orth₄₃ₗ499 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ499 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ499 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ499-inj : ∀ q q′ → M₄₃ₗ499 q ≡ M₄₃ₗ499 q′ → q ≡ q′
M₄₃ₗ499-inj fzero fzero refl = refl
M₄₃ₗ499-inj fzero (fsuc fzero) ()
M₄₃ₗ499-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ499-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ499-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ499-inj (fsuc fzero) fzero ()
M₄₃ₗ499-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ499-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ499-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ499-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ499-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ499-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ499-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ499-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ499-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ499-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ499-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ499-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ499-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ499-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ499-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ499-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ499-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ499-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ499-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ499 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ499 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ499 = line-bound≡ B₄₃ A₄₃ₗ499 6 refl

--   叶 500: 路径 (12, 11, 8, 2), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ500 : Fin 1 → Fin 3 → Trit
A₄₃ₗ500 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ500 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ500 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ500 fzero fzero = refl
orth₄₃ₗ500 fzero (fsuc fzero) = refl
hyp₄₃ₗ500 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ500 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ500 = line-bound≡ B₄₃ A₄₃ₗ500 9 refl

--   叶 501: 路径 (12, 11, 8, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ501 : Fin 1 → Fin 3 → Trit
A₄₃ₗ501 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ501 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ501 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ501 fzero fzero = refl
orth₄₃ₗ501 fzero (fsuc fzero) = refl
hyp₄₃ₗ501 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ501 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ501 = line-bound≡ B₄₃ A₄₃ₗ501 9 refl

--   叶 502: 路径 (12, 11, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ502 : Fin 2 → Fin 1
s₄₃ₗ502 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 503: 路径 (12, 11, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ503 : Fin 2 → Fin 1
s₄₃ₗ503 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 504: 路径 (12, 11, 8, 4, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ504 : Fin 2 → Fin 1
s₄₃ₗ504 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 505: 路径 (12, 11, 8, 4, 1, 1, 1), 选格 [1, 2, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ505 : Fin 1 → Fin 3 → Trit
A₄₃ₗ505 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ505 : Fin 5 → Fin 7
M₄₃ₗ505 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ505 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ505 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ505 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ505 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ505 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ505 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ505 q)) k)) ≡ T₀
orth₄₃ₗ505 fzero fzero = refl
orth₄₃ₗ505 fzero (fsuc fzero) = refl
orth₄₃ₗ505 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ505 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ505 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ505-inj : ∀ q q′ → M₄₃ₗ505 q ≡ M₄₃ₗ505 q′ → q ≡ q′
M₄₃ₗ505-inj fzero fzero refl = refl
M₄₃ₗ505-inj fzero (fsuc fzero) ()
M₄₃ₗ505-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ505-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ505-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ505-inj (fsuc fzero) fzero ()
M₄₃ₗ505-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ505-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ505-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ505-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ505-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ505-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ505-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ505-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ505-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ505-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ505-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ505-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ505-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ505-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ505-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ505-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ505-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ505-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ505-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ505 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ505 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ505 = line-bound≡ B₄₃ A₄₃ₗ505 6 refl

--   叶 506: 路径 (12, 11, 8, 4, 2), 选格 [1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ506 : Fin 1 → Fin 3 → Trit
A₄₃ₗ506 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ506 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ506 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ506 fzero fzero = refl
orth₄₃ₗ506 fzero (fsuc fzero) = refl
hyp₄₃ₗ506 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ506 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ506 = line-bound≡ B₄₃ A₄₃ₗ506 9 refl

--   叶 507: 路径 (12, 11, 8, 4, 3), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ507 : Fin 1 → Fin 3 → Trit
A₄₃ₗ507 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ507 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ507 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₃ₗ507 fzero fzero = refl
orth₄₃ₗ507 fzero (fsuc fzero) = refl
hyp₄₃ₗ507 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ507 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ507 = line-bound≡ B₄₃ A₄₃ₗ507 9 refl

--   叶 508: 路径 (12, 11, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ508 : Fin 2 → Fin 1
s₄₃ₗ508 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 509: 路径 (12, 11, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ509 : Fin 1 → Fin 1
s₄₃ₗ509 = (λ { fzero → fzero })

--   叶 510: 路径 (12, 11, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ510 : Fin 1 → Fin 1
s₄₃ₗ510 = (λ { fzero → fzero })

--   叶 511: 路径 (12, 11, 8, 7), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ511 : Fin 1 → Fin 3 → Trit
A₄₃ₗ511 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ511 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ511 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ511 fzero fzero = refl
orth₄₃ₗ511 fzero (fsuc fzero) = refl
hyp₄₃ₗ511 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ511 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ511 = line-bound≡ B₄₃ A₄₃ₗ511 9 refl

--   叶 512: 路径 (12, 11, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ512 : Fin 2 → Fin 1
s₄₃ₗ512 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 513: 路径 (12, 11, 9, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ513 : Fin 2 → Fin 1
s₄₃ₗ513 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 514: 路径 (12, 11, 9, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ514 : Fin 2 → Fin 1
s₄₃ₗ514 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 515: 路径 (12, 11, 9, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ515 : Fin 2 → Fin 1
s₄₃ₗ515 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 516: 路径 (12, 11, 9, 1, 1, 1), 选格 [0, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ516 : Fin 1 → Fin 3 → Trit
A₄₃ₗ516 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ516 : Fin 5 → Fin 6
M₄₃ₗ516 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₃ₗ516 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ516 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ516 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ516 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ516 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ516 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ516 q)) k)) ≡ T₀
orth₄₃ₗ516 fzero fzero = refl
orth₄₃ₗ516 fzero (fsuc fzero) = refl
orth₄₃ₗ516 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ516 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ516 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ516-inj : ∀ q q′ → M₄₃ₗ516 q ≡ M₄₃ₗ516 q′ → q ≡ q′
M₄₃ₗ516-inj fzero fzero refl = refl
M₄₃ₗ516-inj fzero (fsuc fzero) ()
M₄₃ₗ516-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ516-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ516-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ516-inj (fsuc fzero) fzero ()
M₄₃ₗ516-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ516-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ516-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ516-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ516-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ516-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ516-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ516-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ516-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ516-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ516-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ516-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ516-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ516-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ516-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ516-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ516-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ516-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ516-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ516 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ516 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ516 = line-bound≡ B₄₃ A₄₃ₗ516 6 refl

--   叶 517: 路径 (12, 11, 9, 2), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ517 : Fin 1 → Fin 3 → Trit
A₄₃ₗ517 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ517 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ517 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ517 fzero fzero = refl
orth₄₃ₗ517 fzero (fsuc fzero) = refl
hyp₄₃ₗ517 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ517 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ517 = line-bound≡ B₄₃ A₄₃ₗ517 9 refl

--   叶 518: 路径 (12, 11, 9, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ518 : Fin 1 → Fin 3 → Trit
A₄₃ₗ518 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ518 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ518 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ518 fzero fzero = refl
orth₄₃ₗ518 fzero (fsuc fzero) = refl
hyp₄₃ₗ518 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ518 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ518 = line-bound≡ B₄₃ A₄₃ₗ518 9 refl

--   叶 519: 路径 (12, 11, 9, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ519 : Fin 2 → Fin 1
s₄₃ₗ519 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 520: 路径 (12, 11, 9, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ520 : Fin 2 → Fin 1
s₄₃ₗ520 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 521: 路径 (12, 11, 9, 4, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ521 : Fin 2 → Fin 1
s₄₃ₗ521 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 522: 路径 (12, 11, 9, 4, 1, 1, 1), 选格 [0, 2, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ522 : Fin 1 → Fin 3 → Trit
A₄₃ₗ522 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ522 : Fin 5 → Fin 7
M₄₃ₗ522 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ522 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ522 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ522 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ522 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ522 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ522 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ522 q)) k)) ≡ T₀
orth₄₃ₗ522 fzero fzero = refl
orth₄₃ₗ522 fzero (fsuc fzero) = refl
orth₄₃ₗ522 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ522 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ522 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ522-inj : ∀ q q′ → M₄₃ₗ522 q ≡ M₄₃ₗ522 q′ → q ≡ q′
M₄₃ₗ522-inj fzero fzero refl = refl
M₄₃ₗ522-inj fzero (fsuc fzero) ()
M₄₃ₗ522-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ522-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ522-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ522-inj (fsuc fzero) fzero ()
M₄₃ₗ522-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ522-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ522-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ522-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ522-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ522-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ522-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ522-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ522-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ522-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ522-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ522-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ522-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ522-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ522-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ522-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ522-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ522-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ522-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ522 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ522 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ522 = line-bound≡ B₄₃ A₄₃ₗ522 6 refl

--   叶 523: 路径 (12, 11, 9, 4, 2), 选格 [1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ523 : Fin 1 → Fin 3 → Trit
A₄₃ₗ523 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ523 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ523 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ523 fzero fzero = refl
orth₄₃ₗ523 fzero (fsuc fzero) = refl
hyp₄₃ₗ523 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ523 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ523 = line-bound≡ B₄₃ A₄₃ₗ523 9 refl

--   叶 524: 路径 (12, 11, 9, 4, 3), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ524 : Fin 1 → Fin 3 → Trit
A₄₃ₗ524 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ524 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ524 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₃ₗ524 fzero fzero = refl
orth₄₃ₗ524 fzero (fsuc fzero) = refl
hyp₄₃ₗ524 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ524 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ524 = line-bound≡ B₄₃ A₄₃ₗ524 9 refl

--   叶 525: 路径 (12, 11, 9, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ525 : Fin 2 → Fin 1
s₄₃ₗ525 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 526: 路径 (12, 11, 9, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ526 : Fin 1 → Fin 1
s₄₃ₗ526 = (λ { fzero → fzero })

--   叶 527: 路径 (12, 11, 9, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ527 : Fin 1 → Fin 1
s₄₃ₗ527 = (λ { fzero → fzero })

--   叶 528: 路径 (12, 11, 9, 7), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ528 : Fin 1 → Fin 3 → Trit
A₄₃ₗ528 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ528 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ528 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ528 fzero fzero = refl
orth₄₃ₗ528 fzero (fsuc fzero) = refl
hyp₄₃ₗ528 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ528 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ528 = line-bound≡ B₄₃ A₄₃ₗ528 9 refl

--   叶 529: 路径 (12, 11, 9, 8, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ529 : Fin 2 → Fin 1
s₄₃ₗ529 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 530: 路径 (12, 11, 9, 8, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ530 : Fin 2 → Fin 1
s₄₃ₗ530 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 531: 路径 (12, 11, 9, 8, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ531 : Fin 2 → Fin 1
s₄₃ₗ531 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 532: 路径 (12, 11, 9, 8, 1, 1, 1), 选格 [0, 2, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ532 : Fin 1 → Fin 3 → Trit
A₄₃ₗ532 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ532 : Fin 5 → Fin 7
M₄₃ₗ532 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ532 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ532 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ532 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ532 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ532 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ532 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ532 q)) k)) ≡ T₀
orth₄₃ₗ532 fzero fzero = refl
orth₄₃ₗ532 fzero (fsuc fzero) = refl
orth₄₃ₗ532 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ532 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ532 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ532-inj : ∀ q q′ → M₄₃ₗ532 q ≡ M₄₃ₗ532 q′ → q ≡ q′
M₄₃ₗ532-inj fzero fzero refl = refl
M₄₃ₗ532-inj fzero (fsuc fzero) ()
M₄₃ₗ532-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ532-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ532-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ532-inj (fsuc fzero) fzero ()
M₄₃ₗ532-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ532-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ532-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ532-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ532-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ532-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ532-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ532-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ532-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ532-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ532-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ532-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ532-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ532-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ532-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ532-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ532-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ532-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ532-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ532 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ532 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ532 = line-bound≡ B₄₃ A₄₃ₗ532 6 refl

--   叶 533: 路径 (12, 11, 9, 8, 2), 选格 [1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ533 : Fin 1 → Fin 3 → Trit
A₄₃ₗ533 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ533 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ533 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ533 fzero fzero = refl
orth₄₃ₗ533 fzero (fsuc fzero) = refl
hyp₄₃ₗ533 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ533 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ533 = line-bound≡ B₄₃ A₄₃ₗ533 9 refl

--   叶 534: 路径 (12, 11, 9, 8, 3), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ534 : Fin 1 → Fin 3 → Trit
A₄₃ₗ534 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ534 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ534 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₃ₗ534 fzero fzero = refl
orth₄₃ₗ534 fzero (fsuc fzero) = refl
hyp₄₃ₗ534 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ534 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ534 = line-bound≡ B₄₃ A₄₃ₗ534 9 refl

--   叶 535: 路径 (12, 11, 9, 8, 4, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ535 : Fin 2 → Fin 1
s₄₃ₗ535 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 536: 路径 (12, 11, 9, 8, 4, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ536 : Fin 2 → Fin 1
s₄₃ₗ536 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 537: 路径 (12, 11, 9, 8, 4, 1, 1, 0, 0), 选格 [7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ537 : Fin 2 → Fin 1
s₄₃ₗ537 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 538: 路径 (12, 11, 9, 8, 4, 1, 1, 1), 选格 [1, 3, 5, 6, 7], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ538 : Fin 1 → Fin 3 → Trit
A₄₃ₗ538 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ538 : Fin 5 → Fin 8
M₄₃ₗ538 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ538 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₃ₗ538 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ538 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ538 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ538 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ538 c k) ⊗ (ω₄₃ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ538 q)) k)) ≡ T₀
orth₄₃ₗ538 fzero fzero = refl
orth₄₃ₗ538 fzero (fsuc fzero) = refl
orth₄₃ₗ538 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ538 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ538 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ538-inj : ∀ q q′ → M₄₃ₗ538 q ≡ M₄₃ₗ538 q′ → q ≡ q′
M₄₃ₗ538-inj fzero fzero refl = refl
M₄₃ₗ538-inj fzero (fsuc fzero) ()
M₄₃ₗ538-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ538-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ538-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ538-inj (fsuc fzero) fzero ()
M₄₃ₗ538-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ538-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ538-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ538-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ538-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ538-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ538-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ538-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ538-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ538-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ538-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ538-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ538-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ538-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ538-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ538-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ538-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ538-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ538-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ538 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ538 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ538 = line-bound≡ B₄₃ A₄₃ₗ538 6 refl

--   叶 539: 路径 (12, 11, 9, 8, 4, 2), 选格 [1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ539 : Fin 1 → Fin 3 → Trit
A₄₃ₗ539 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ539 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ539 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₃ₗ539 fzero fzero = refl
orth₄₃ₗ539 fzero (fsuc fzero) = refl
hyp₄₃ₗ539 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ539 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ539 = line-bound≡ B₄₃ A₄₃ₗ539 9 refl

--   叶 540: 路径 (12, 11, 9, 8, 4, 3), 选格 [3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ540 : Fin 1 → Fin 3 → Trit
A₄₃ₗ540 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ540 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ540 c k) ⊗ (ω₄₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ540 fzero fzero = refl
orth₄₃ₗ540 fzero (fsuc fzero) = refl
hyp₄₃ₗ540 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ540 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ540 = line-bound≡ B₄₃ A₄₃ₗ540 9 refl

--   叶 541: 路径 (12, 11, 9, 8, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ541 : Fin 2 → Fin 1
s₄₃ₗ541 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 542: 路径 (12, 11, 9, 8, 5), 选格 [4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ542 : Fin 1 → Fin 1
s₄₃ₗ542 = (λ { fzero → fzero })

--   叶 543: 路径 (12, 11, 9, 8, 6), 选格 [4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ543 : Fin 1 → Fin 1
s₄₃ₗ543 = (λ { fzero → fzero })

--   叶 544: 路径 (12, 11, 9, 8, 7), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ544 : Fin 1 → Fin 3 → Trit
A₄₃ₗ544 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ544 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ544 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₃ₗ544 fzero fzero = refl
orth₄₃ₗ544 fzero (fsuc fzero) = refl
hyp₄₃ₗ544 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ544 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ544 = line-bound≡ B₄₃ A₄₃ₗ544 9 refl

--   叶 545: 路径 (12, 11, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ545 : Fin 2 → Fin 1
s₄₃ₗ545 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 546: 路径 (12, 11, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₃ₗ546 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ9 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ546 fzero fzero = refl
orth₄₃ₗ546 fzero (fsuc fzero) = refl
orth₄₃ₗ546 (fsuc fzero) fzero = refl
orth₄₃ₗ546 (fsuc fzero) (fsuc fzero) = refl

--   叶 547: 路径 (12, 11, 10, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ547 : Fin 2 → Fin 1
s₄₃ₗ547 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 548: 路径 (12, 11, 10, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ548 : Fin 2 → Fin 1
s₄₃ₗ548 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 549: 路径 (12, 11, 10, 1, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ549 : Fin 2 → Fin 1
s₄₃ₗ549 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 550: 路径 (12, 11, 10, 1, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ550 : Fin 2 → Fin 1
s₄₃ₗ550 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 551: 路径 (12, 11, 10, 1, 1, 1, 1), 选格 [0, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ551 : Fin 1 → Fin 3 → Trit
A₄₃ₗ551 fzero = vec₃ T₁ T₁ T₀
M₄₃ₗ551 : Fin 5 → Fin 7
M₄₃ₗ551 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ551 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ551 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ551 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ551 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ551 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ551 c k) ⊗ (ω₄₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ551 q)) k)) ≡ T₀
orth₄₃ₗ551 fzero fzero = refl
orth₄₃ₗ551 fzero (fsuc fzero) = refl
orth₄₃ₗ551 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ551 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ551 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ551-inj : ∀ q q′ → M₄₃ₗ551 q ≡ M₄₃ₗ551 q′ → q ≡ q′
M₄₃ₗ551-inj fzero fzero refl = refl
M₄₃ₗ551-inj fzero (fsuc fzero) ()
M₄₃ₗ551-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ551-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ551-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ551-inj (fsuc fzero) fzero ()
M₄₃ₗ551-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ551-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ551-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ551-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ551-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ551-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ551-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ551-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ551-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ551-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ551-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ551-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ551-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ551-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ551-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ551-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ551-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ551-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ551-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ551 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ551 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ551 = line-bound≡ B₄₃ A₄₃ₗ551 6 refl

--   叶 552: 路径 (12, 11, 10, 2), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ552 : Fin 1 → Fin 3 → Trit
A₄₃ₗ552 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ552 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ552 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₃ₗ552 fzero fzero = refl
orth₄₃ₗ552 fzero (fsuc fzero) = refl
hyp₄₃ₗ552 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ552 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ552 = line-bound≡ B₄₃ A₄₃ₗ552 9 refl

--   叶 553: 路径 (12, 11, 10, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ553 : Fin 1 → Fin 3 → Trit
A₄₃ₗ553 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ553 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ553 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ553 fzero fzero = refl
orth₄₃ₗ553 fzero (fsuc fzero) = refl
hyp₄₃ₗ553 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ553 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ553 = line-bound≡ B₄₃ A₄₃ₗ553 9 refl

--   叶 554: 路径 (12, 11, 10, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ554 : Fin 2 → Fin 1
s₄₃ₗ554 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 555: 路径 (12, 11, 10, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ555 : Fin 2 → Fin 1
s₄₃ₗ555 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 556: 路径 (12, 11, 10, 4, 1, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ556 : Fin 2 → Fin 1
s₄₃ₗ556 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 557: 路径 (12, 11, 10, 4, 1, 1, 1, 0, 0), 选格 [7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ557 : Fin 2 → Fin 1
s₄₃ₗ557 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 558: 路径 (12, 11, 10, 4, 1, 1, 1, 1), 选格 [1, 4, 5, 6, 7], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₃ₗ558 : Fin 1 → Fin 3 → Trit
A₄₃ₗ558 fzero = vec₃ T₂ T₁ T₀
M₄₃ₗ558 : Fin 5 → Fin 8
M₄₃ₗ558 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₃ₗ558 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₄₃ₗ558 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₄₃ₗ558 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₄₃ₗ558 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
orth₄₃ₗ558 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₄₃ₗ558 c k) ⊗ (ω₄₃ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₃ₗ558 q)) k)) ≡ T₀
orth₄₃ₗ558 fzero fzero = refl
orth₄₃ₗ558 fzero (fsuc fzero) = refl
orth₄₃ₗ558 fzero (fsuc (fsuc fzero)) = refl
orth₄₃ₗ558 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₃ₗ558 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
M₄₃ₗ558-inj : ∀ q q′ → M₄₃ₗ558 q ≡ M₄₃ₗ558 q′ → q ≡ q′
M₄₃ₗ558-inj fzero fzero refl = refl
M₄₃ₗ558-inj fzero (fsuc fzero) ()
M₄₃ₗ558-inj fzero (fsuc (fsuc fzero)) ()
M₄₃ₗ558-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ558-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ558-inj (fsuc fzero) fzero ()
M₄₃ₗ558-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₃ₗ558-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₃ₗ558-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ558-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ558-inj (fsuc (fsuc fzero)) fzero ()
M₄₃ₗ558-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₃ₗ558-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₃ₗ558-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ558-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ558-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₃ₗ558-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₃ₗ558-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₃ₗ558-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₃ₗ558-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₃ₗ558-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₃ₗ558-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₃ₗ558-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₃ₗ558-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₃ₗ558-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
hyp₄₃ₗ558 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ558 c k) ⊗ (T₄₃ k y z))) r → 6 ≤ r
hyp₄₃ₗ558 = line-bound≡ B₄₃ A₄₃ₗ558 6 refl

--   叶 559: 路径 (12, 11, 10, 4, 2), 选格 [1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ559 : Fin 1 → Fin 3 → Trit
A₄₃ₗ559 fzero = vec₃ T₁ T₁ T₁
orth₄₃ₗ559 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ559 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ559 fzero fzero = refl
orth₄₃ₗ559 fzero (fsuc fzero) = refl
hyp₄₃ₗ559 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ559 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ559 = line-bound≡ B₄₃ A₄₃ₗ559 9 refl

--   叶 560: 路径 (12, 11, 10, 4, 3), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ560 : Fin 1 → Fin 3 → Trit
A₄₃ₗ560 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ560 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ560 c k) ⊗ (ω₄₃ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₃ₗ560 fzero fzero = refl
orth₄₃ₗ560 fzero (fsuc fzero) = refl
hyp₄₃ₗ560 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ560 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ560 = line-bound≡ B₄₃ A₄₃ₗ560 9 refl

--   叶 561: 路径 (12, 11, 10, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₃ₗ561 : Fin 2 → Fin 1
s₄₃ₗ561 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 562: 路径 (12, 11, 10, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ562 : Fin 1 → Fin 1
s₄₃ₗ562 = (λ { fzero → fzero })

--   叶 563: 路径 (12, 11, 10, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₃ₗ563 : Fin 1 → Fin 1
s₄₃ₗ563 = (λ { fzero → fzero })

--   叶 564: 路径 (12, 11, 10, 7), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ564 : Fin 1 → Fin 3 → Trit
A₄₃ₗ564 fzero = vec₃ T₂ T₁ T₁
orth₄₃ₗ564 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ564 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₃ₗ564 fzero fzero = refl
orth₄₃ₗ564 fzero (fsuc fzero) = refl
hyp₄₃ₗ564 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ564 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ564 = line-bound≡ B₄₃ A₄₃ₗ564 9 refl

--   叶 565: 路径 (12, 11, 10, 8), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ565 : Fin 1 → Fin 3 → Trit
A₄₃ₗ565 fzero = vec₃ T₂ T₂ T₁
orth₄₃ₗ565 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ565 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ565 fzero fzero = refl
orth₄₃ₗ565 fzero (fsuc fzero) = refl
hyp₄₃ₗ565 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ565 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ565 = line-bound≡ B₄₃ A₄₃ₗ565 9 refl

--   叶 566: 路径 (12, 11, 10, 9), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₃ₗ566 : Fin 1 → Fin 3 → Trit
A₄₃ₗ566 fzero = vec₃ T₁ T₂ T₁
orth₄₃ₗ566 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₃ₗ566 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ566 fzero fzero = refl
orth₄₃ₗ566 fzero (fsuc fzero) = refl
hyp₄₃ₗ566 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₃ₗ566 c k) ⊗ (T₄₃ k y z))) r → 9 ≤ r
hyp₄₃ₗ566 = line-bound≡ B₄₃ A₄₃ₗ566 9 refl

--   叶 567: 路径 (12, 11, 10, 10), 选格 [2, 3], 平面, 块 10; 证书: 轨道 12（flatten, 9）
orth₄₃ₗ567 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ10 c k) ⊗ (ω₄₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ567 fzero fzero = refl
orth₄₃ₗ567 fzero (fsuc fzero) = refl
orth₄₃ₗ567 (fsuc fzero) fzero = refl
orth₄₃ₗ567 (fsuc fzero) (fsuc fzero) = refl

--   叶 568: 路径 (12, 11, 11), 选格 [1, 2], 平面, 块 11; 证书: 轨道 15（flatten, 9）
orth₄₃ₗ568 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ11 c k) ⊗ (ω₄₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ568 fzero fzero = refl
orth₄₃ₗ568 fzero (fsuc fzero) = refl
orth₄₃ₗ568 (fsuc fzero) fzero = refl
orth₄₃ₗ568 (fsuc fzero) (fsuc fzero) = refl

--   叶 569: 路径 (12, 12), 选格 [0, 1], 平面, 块 12; 证书: 轨道 15（flatten, 9）
orth₄₃ₗ569 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₃ₚ12 c k) ⊗ (ω₄₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₃ₗ569 fzero fzero = refl
orth₄₃ₗ569 fzero (fsuc fzero) = refl
orth₄₃ₗ569 (fsuc fzero) fzero = refl
orth₄₃ₗ569 (fsuc fzero) (fsuc fzero) = refl

-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）
tree₄₃ : BT 13 11 3 ω₄₃ (Pos 3) (Out 3) T₄₃ zero ε 13
tree₄₃ = node (s≤s (s≤s z≤n))
  (λ {
    fzero h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
      )
  ; (fsuc fzero) h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ1 (M₄₃ₗ5) (M₄₃ₗ5-inj) s₄₃ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ4 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ3 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc fzero)) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₃ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ1 (M₄₃ₗ11) (M₄₃ₗ11-inj) s₄₃ₗ11 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ9 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ8 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc fzero))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₃ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ26 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ1 (M₄₃ₗ24) (M₄₃ₗ24-inj) s₄₃ₗ24 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ23 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ22 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ20 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ1 (M₄₃ₗ18) (M₄₃ₗ18-inj) s₄₃ₗ18 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ17 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ15 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ13 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ54 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ53 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ52 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ1 (M₄₃ₗ51) (M₄₃ₗ51-inj) s₄₃ₗ51 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ50 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ47 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ46 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ1 (M₄₃ₗ45) (M₄₃ₗ45-inj) s₄₃ₗ45 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ43 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ42 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ41 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ40 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ1 (M₄₃ₗ38) (M₄₃ₗ38-inj) s₄₃ₗ38 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ37 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ33 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ1 (M₄₃ₗ32) (M₄₃ₗ32-inj) s₄₃ₗ32 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ31 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ27 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) h → (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ55 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) h → (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ56 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₃ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ76 9 hyp₄₃ₚ7 ≤-refl
       , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ75 (λ { fzero → refl }) ≤-refl)
       , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ74 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ73 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₃ₗ72 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ72 9 hyp₄₃ₗ72 ≤-refl
          , leaf 1 2 A₄₃ₗ71 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ71 9 hyp₄₃ₗ71 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ1 (M₄₃ₗ70) (M₄₃ₗ70-inj) s₄₃ₗ70 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ69 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ68 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ67 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ65 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₃ₗ64 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ64 9 hyp₄₃ₗ64 ≤-refl
       , leaf 1 2 A₄₃ₗ63 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ63 9 hyp₄₃ₗ63 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ1 (M₄₃ₗ62) (M₄₃ₗ62-inj) s₄₃ₗ62 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ59 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ58 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₃ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ122 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₃ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ121 9 hyp₄₃ₚ7 ≤-refl
          , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ120 (λ { fzero → refl }) ≤-refl)
          , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ119 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ118 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ117 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ117 9 hyp₄₃ₗ117 ≤-refl
             , leaf 1 2 A₄₃ₗ116 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ116 9 hyp₄₃ₗ116 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ115 (M₄₃ₗ115) (M₄₃ₗ115-inj) orth₄₃ₗ115 6 hyp₄₃ₗ115 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ114 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ113 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ112 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ111 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ110 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ110 9 hyp₄₃ₗ110 ≤-refl
          , leaf 1 2 A₄₃ₗ109 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ109 9 hyp₄₃ₗ109 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ108 (M₄₃ₗ108) (M₄₃ₗ108-inj) orth₄₃ₗ108 6 hyp₄₃ₗ108 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ107 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ106 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ104 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ103 (λ { fzero → refl }) ≤-refl)
       , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ102 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ101 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₃ₗ100 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ100 9 hyp₄₃ₗ100 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ99 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ98 (M₄₃ₗ98) (M₄₃ₗ98-inj) orth₄₃ₗ98 6 hyp₄₃ₗ98 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ97 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ96 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ93 (M₄₃ₗ93) (M₄₃ₗ93-inj) orth₄₃ₗ93 6 hyp₄₃ₗ93 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ92 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ91 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ90 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ89 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₃ₗ88 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ88 9 hyp₄₃ₗ88 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ87 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ86 (M₄₃ₗ86) (M₄₃ₗ86-inj) orth₄₃ₗ86 6 hyp₄₃ₗ86 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ85 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ83 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ82 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 5 A₄₃ₗ81 (M₄₃ₗ81) (M₄₃ₗ81-inj) orth₄₃ₗ81 6 hyp₄₃ₗ81 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ78 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ77 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₃ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ206 9 hyp₄₃ₚ9 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ205 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₄₃ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ204 9 hyp₄₃ₚ7 ≤-refl
             , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ203 (λ { fzero → refl }) ≤-refl)
             , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ202 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ201 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 1 2 A₄₃ₗ200 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ200 9 hyp₄₃ₗ200 ≤-refl
                , leaf 1 2 A₄₃ₗ199 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₃ₗ199 9 hyp₄₃ₗ199 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (leaf 1 5 A₄₃ₗ198 (M₄₃ₗ198) (M₄₃ₗ198-inj) orth₄₃ₗ198 6 hyp₄₃ₗ198 ≤-refl
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ197 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ196 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ195 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ194 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , leaf 1 2 A₄₃ₗ193 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ193 9 hyp₄₃ₗ193 ≤-refl
             , leaf 1 2 A₄₃ₗ192 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ192 9 hyp₄₃ₗ192 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ191 (M₄₃ₗ191) (M₄₃ₗ191-inj) orth₄₃ₗ191 6 hyp₄₃ₗ191 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ190 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ189 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ188 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ186 (λ { fzero → refl }) ≤-refl)
          , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ185 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ184 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ183 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ183 9 hyp₄₃ₗ183 ≤-refl
             , leaf 1 2 A₄₃ₗ182 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ182 9 hyp₄₃ₗ182 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ181 (M₄₃ₗ181) (M₄₃ₗ181-inj) orth₄₃ₗ181 6 hyp₄₃ₗ181 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ180 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ179 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ178 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ177 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ176 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ176 9 hyp₄₃ₗ176 ≤-refl
          , leaf 1 2 A₄₃ₗ175 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ175 9 hyp₄₃ₗ175 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ174 (M₄₃ₗ174) (M₄₃ₗ174-inj) orth₄₃ₗ174 6 hyp₄₃ₗ174 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ173 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ172 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ171 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ170 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₃ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ169 9 hyp₄₃ₚ7 ≤-refl
          , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ168 (λ { fzero → refl }) ≤-refl)
          , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ167 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ166 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ165 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ165 9 hyp₄₃ₗ165 ≤-refl
             , leaf 1 2 A₄₃ₗ164 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ164 9 hyp₄₃ₗ164 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ163 (M₄₃ₗ163) (M₄₃ₗ163-inj) orth₄₃ₗ163 6 hyp₄₃ₗ163 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ162 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ161 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ160 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ159 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ158 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ158 9 hyp₄₃ₗ158 ≤-refl
          , leaf 1 2 A₄₃ₗ157 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ157 9 hyp₄₃ₗ157 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ156 (M₄₃ₗ156) (M₄₃ₗ156-inj) orth₄₃ₗ156 6 hyp₄₃ₗ156 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ155 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ154 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ153 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ152 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ151 (λ { fzero → refl }) ≤-refl)
       , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ150 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ149 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ148 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ147 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ147 9 hyp₄₃ₗ147 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ146 (M₄₃ₗ146) (M₄₃ₗ146-inj) orth₄₃ₗ146 6 hyp₄₃ₗ146 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ145 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ144 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ143 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ142 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ141 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ141 9 hyp₄₃ₗ141 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ140 (M₄₃ₗ140) (M₄₃ₗ140-inj) orth₄₃ₗ140 6 hyp₄₃ₗ140 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ139 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ138 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ137 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ136 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₃ₗ134 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ134 9 hyp₄₃ₗ134 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ133 (M₄₃ₗ133) (M₄₃ₗ133-inj) orth₄₃ₗ133 6 hyp₄₃ₗ133 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ132 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ131 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ130 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ129 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₃ₗ128 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ128 9 hyp₄₃ₗ128 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 5 A₄₃ₗ127 (M₄₃ₗ127) (M₄₃ₗ127-inj) orth₄₃ₗ127 6 hyp₄₃ₗ127 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ126 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ125 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ124 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₃ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ248 9 hyp₄₃ₚ10 ≤-refl
       , leaf 1 2 A₄₃ₗ247 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ247 9 hyp₄₃ₗ247 ≤-refl
       , leaf 1 2 A₄₃ₗ246 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ246 9 hyp₄₃ₗ246 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₃ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ245 9 hyp₄₃ₚ7 ≤-refl
          , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ244 (λ { fzero → refl }) ≤-refl)
          , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ243 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ242 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ241 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ241 9 hyp₄₃ₗ241 ≤-refl
             , leaf 1 2 A₄₃ₗ240 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ240 9 hyp₄₃ₗ240 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ1 (M₄₃ₗ239) (M₄₃ₗ239-inj) s₄₃ₗ239 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ238 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ237 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ236 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ235 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ234 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ233 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ233 9 hyp₄₃ₗ233 ≤-refl
          , leaf 1 2 A₄₃ₗ232 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ232 9 hyp₄₃ₗ232 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ1 (M₄₃ₗ231) (M₄₃ₗ231-inj) s₄₃ₗ231 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ230 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ229 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ228 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ227 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ226 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ225 (λ { fzero → refl }) ≤-refl)
       , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ224 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ223 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₃ₗ222 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ222 9 hyp₄₃ₗ222 ≤-refl
          , leaf 1 2 A₄₃ₗ221 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ221 9 hyp₄₃ₗ221 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ1 (M₄₃ₗ220) (M₄₃ₗ220-inj) s₄₃ₗ220 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ219 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ218 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ217 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ216 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ215 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₃ₗ214 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ214 9 hyp₄₃ₗ214 ≤-refl
       , leaf 1 2 A₄₃ₗ213 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ213 9 hyp₄₃ₗ213 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ1 (M₄₃ₗ212) (M₄₃ₗ212-inj) s₄₃ₗ212 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ211 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ210 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ209 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ208 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ207 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₃ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ365 9 hyp₄₃ₚ11 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₃ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ364 9 hyp₄₃ₚ10 ≤-refl
          , leaf 1 2 A₄₃ₗ363 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ363 9 hyp₄₃ₗ363 ≤-refl
          , leaf 1 2 A₄₃ₗ362 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ362 9 hyp₄₃ₗ362 ≤-refl
          , leaf 1 2 A₄₃ₗ361 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ361 9 hyp₄₃ₗ361 ≤-refl
          , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ360 (λ { fzero → refl }) ≤-refl)
          , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ359 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ358 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ357 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ357 9 hyp₄₃ₗ357 ≤-refl
             , leaf 1 2 A₄₃ₗ356 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ356 9 hyp₄₃ₗ356 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ355 (M₄₃ₗ355) (M₄₃ₗ355-inj) orth₄₃ₗ355 6 hyp₄₃ₗ355 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ354 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ353 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ352 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ351 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ350 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ350 9 hyp₄₃ₗ350 ≤-refl
          , leaf 1 2 A₄₃ₗ349 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ349 9 hyp₄₃ₗ349 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ348 (M₄₃ₗ348) (M₄₃ₗ348-inj) orth₄₃ₗ348 6 hyp₄₃ₗ348 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ347 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ346 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ345 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ344 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₃ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ343 9 hyp₄₃ₚ9 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ342 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ341 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ341 9 hyp₄₃ₗ341 ≤-refl
             , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ340 (λ { fzero → refl }) ≤-refl)
             , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ339 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ338 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 1 2 A₄₃ₗ337 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ337 9 hyp₄₃ₗ337 ≤-refl
                , leaf 1 2 A₄₃ₗ336 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₃ₗ336 9 hyp₄₃ₗ336 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ335 (M₄₃ₗ335) (M₄₃ₗ335-inj) orth₄₃ₗ335 6 hyp₄₃ₗ335 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ334 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ333 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ332 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , leaf 1 2 A₄₃ₗ331 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ331 9 hyp₄₃ₗ331 ≤-refl
             , leaf 1 2 A₄₃ₗ330 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ330 9 hyp₄₃ₗ330 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ329 (M₄₃ₗ329) (M₄₃ₗ329-inj) orth₄₃ₗ329 6 hyp₄₃ₗ329 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ328 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ327 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ326 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ325 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ325 9 hyp₄₃ₗ325 ≤-refl
          , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ324 (λ { fzero → refl }) ≤-refl)
          , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ323 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ322 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ321 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 1 2 A₄₃ₗ320 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₃ₗ320 9 hyp₄₃ₗ320 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (leaf 1 5 A₄₃ₗ319 (M₄₃ₗ319) (M₄₃ₗ319-inj) orth₄₃ₗ319 6 hyp₄₃ₗ319 ≤-refl
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ318 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ317 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ316 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ315 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , leaf 1 2 A₄₃ₗ314 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ314 9 hyp₄₃ₗ314 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ313 (M₄₃ₗ313) (M₄₃ₗ313-inj) orth₄₃ₗ313 6 hyp₄₃ₗ313 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ312 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ311 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ310 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ309 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ308 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ307 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ307 9 hyp₄₃ₗ307 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ306 (M₄₃ₗ306) (M₄₃ₗ306-inj) orth₄₃ₗ306 6 hyp₄₃ₗ306 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ305 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ304 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ303 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ302 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ301 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ301 9 hyp₄₃ₗ301 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ300 (M₄₃ₗ300) (M₄₃ₗ300-inj) orth₄₃ₗ300 6 hyp₄₃ₗ300 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ299 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ298 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ297 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ296 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ295 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₃ₗ294 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ294 9 hyp₄₃ₗ294 ≤-refl
          , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ293 (λ { fzero → refl }) ≤-refl)
          , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ292 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ291 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ290 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ290 9 hyp₄₃ₗ290 ≤-refl
             , leaf 1 2 A₄₃ₗ289 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ289 9 hyp₄₃ₗ289 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ288 (M₄₃ₗ288) (M₄₃ₗ288-inj) orth₄₃ₗ288 6 hyp₄₃ₗ288 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ287 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ286 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ285 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ284 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ284 9 hyp₄₃ₗ284 ≤-refl
          , leaf 1 2 A₄₃ₗ283 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ283 9 hyp₄₃ₗ283 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 5 A₄₃ₗ282 (M₄₃ₗ282) (M₄₃ₗ282-inj) orth₄₃ₗ282 6 hyp₄₃ₗ282 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ281 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ280 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ279 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₃ₗ278 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ278 9 hyp₄₃ₗ278 ≤-refl
       , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ277 (λ { fzero → refl }) ≤-refl)
       , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ276 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ275 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ274 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ273 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ273 9 hyp₄₃ₗ273 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ272 (M₄₃ₗ272) (M₄₃ₗ272-inj) orth₄₃ₗ272 6 hyp₄₃ₗ272 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ271 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ270 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ269 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ268 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ267 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ267 9 hyp₄₃ₗ267 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ266 (M₄₃ₗ266) (M₄₃ₗ266-inj) orth₄₃ₗ266 6 hyp₄₃ₗ266 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ265 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ264 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ263 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ262 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ261 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₃ₗ260 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ260 9 hyp₄₃ₗ260 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ259 (M₄₃ₗ259) (M₄₃ₗ259-inj) orth₄₃ₗ259 6 hyp₄₃ₗ259 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ258 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ257 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ256 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ255 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₃ₗ254 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ254 9 hyp₄₃ₗ254 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 5 A₄₃ₗ253 (M₄₃ₗ253) (M₄₃ₗ253-inj) orth₄₃ₗ253 6 hyp₄₃ₗ253 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ252 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ251 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ250 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ249 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₃ₚ12 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ569 9 hyp₄₃ₚ12 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₃ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ568 9 hyp₄₃ₚ11 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₄₃ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ567 9 hyp₄₃ₚ10 ≤-refl
             , leaf 1 2 A₄₃ₗ566 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ566 9 hyp₄₃ₗ566 ≤-refl
             , leaf 1 2 A₄₃ₗ565 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ565 9 hyp₄₃ₗ565 ≤-refl
             , leaf 1 2 A₄₃ₗ564 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ564 9 hyp₄₃ₗ564 ≤-refl
             , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ563 (λ { fzero → refl }) ≤-refl)
             , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ562 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ561 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 1 2 A₄₃ₗ560 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₃ₗ560 9 hyp₄₃ₗ560 ≤-refl
                , leaf 1 2 A₄₃ₗ559 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ559 9 hyp₄₃ₗ559 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (leaf 1 5 A₄₃ₗ558 (M₄₃ₗ558) (M₄₃ₗ558-inj) orth₄₃ₗ558 6 hyp₄₃ₗ558 ≤-refl
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ557 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ556 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ555 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ554 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , leaf 1 2 A₄₃ₗ553 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ553 9 hyp₄₃ₗ553 ≤-refl
             , leaf 1 2 A₄₃ₗ552 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ552 9 hyp₄₃ₗ552 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ551 (M₄₃ₗ551) (M₄₃ₗ551-inj) orth₄₃ₗ551 6 hyp₄₃ₗ551 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ550 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ549 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ548 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ547 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₄₃ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ546 9 hyp₄₃ₚ9 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ545 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 1 2 A₄₃ₗ544 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₃ₗ544 9 hyp₄₃ₗ544 ≤-refl
                , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ543 (λ { fzero → refl }) ≤-refl)
                , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ542 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ541 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , leaf 1 2 A₄₃ₗ540 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ540 9 hyp₄₃ₗ540 ≤-refl
                   , leaf 1 2 A₄₃ₗ539 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₃ₗ539 9 hyp₄₃ₗ539 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (leaf 1 5 A₄₃ₗ538 (M₄₃ₗ538) (M₄₃ₗ538-inj) orth₄₃ₗ538 6 hyp₄₃ₗ538 ≤-refl
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ537 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ536 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ535 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , leaf 1 2 A₄₃ₗ534 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₃ₗ534 9 hyp₄₃ₗ534 ≤-refl
                , leaf 1 2 A₄₃ₗ533 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ533 9 hyp₄₃ₗ533 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ532 (M₄₃ₗ532) (M₄₃ₗ532-inj) orth₄₃ₗ532 6 hyp₄₃ₗ532 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ531 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ530 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ529 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , leaf 1 2 A₄₃ₗ528 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ528 9 hyp₄₃ₗ528 ≤-refl
             , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ527 (λ { fzero → refl }) ≤-refl)
             , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ526 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ525 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 1 2 A₄₃ₗ524 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₃ₗ524 9 hyp₄₃ₗ524 ≤-refl
                , leaf 1 2 A₄₃ₗ523 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ523 9 hyp₄₃ₗ523 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ522 (M₄₃ₗ522) (M₄₃ₗ522-inj) orth₄₃ₗ522 6 hyp₄₃ₗ522 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ521 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ520 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ519 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , leaf 1 2 A₄₃ₗ518 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ518 9 hyp₄₃ₗ518 ≤-refl
             , leaf 1 2 A₄₃ₗ517 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ517 9 hyp₄₃ₗ517 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ516 (M₄₃ₗ516) (M₄₃ₗ516-inj) orth₄₃ₗ516 6 hyp₄₃ₗ516 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ515 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ514 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ513 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ512 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ511 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ511 9 hyp₄₃ₗ511 ≤-refl
             , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ510 (λ { fzero → refl }) ≤-refl)
             , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ509 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ508 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 1 2 A₄₃ₗ507 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₃ₗ507 9 hyp₄₃ₗ507 ≤-refl
                , leaf 1 2 A₄₃ₗ506 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ506 9 hyp₄₃ₗ506 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ505 (M₄₃ₗ505) (M₄₃ₗ505-inj) orth₄₃ₗ505 6 hyp₄₃ₗ505 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ504 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ503 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ502 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , leaf 1 2 A₄₃ₗ501 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ501 9 hyp₄₃ₗ501 ≤-refl
             , leaf 1 2 A₄₃ₗ500 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ500 9 hyp₄₃ₗ500 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ499 (M₄₃ₗ499) (M₄₃ₗ499-inj) orth₄₃ₗ499 6 hyp₄₃ₗ499 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ498 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ497 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ496 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ495 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ495 9 hyp₄₃ₗ495 ≤-refl
          , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ494 (λ { fzero → refl }) ≤-refl)
          , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ493 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ492 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ491 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ491 9 hyp₄₃ₗ491 ≤-refl
             , leaf 1 2 A₄₃ₗ490 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ490 9 hyp₄₃ₗ490 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ489 (M₄₃ₗ489) (M₄₃ₗ489-inj) orth₄₃ₗ489 6 hyp₄₃ₗ489 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ488 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ487 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ486 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ485 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ484 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ484 9 hyp₄₃ₗ484 ≤-refl
          , leaf 1 2 A₄₃ₗ483 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ483 9 hyp₄₃ₗ483 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ482 (M₄₃ₗ482) (M₄₃ₗ482-inj) orth₄₃ₗ482 6 hyp₄₃ₗ482 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ481 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ480 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ479 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ478 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₃ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ477 9 hyp₄₃ₚ10 ≤-refl
          , leaf 1 2 A₄₃ₗ476 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ476 9 hyp₄₃ₗ476 ≤-refl
          , leaf 1 2 A₄₃ₗ475 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ475 9 hyp₄₃ₗ475 ≤-refl
          , leaf 1 2 A₄₃ₗ474 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ474 9 hyp₄₃ₗ474 ≤-refl
          , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ473 (λ { fzero → refl }) ≤-refl)
          , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ472 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ471 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ470 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ470 9 hyp₄₃ₗ470 ≤-refl
             , leaf 1 2 A₄₃ₗ469 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ469 9 hyp₄₃ₗ469 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ468 (M₄₃ₗ468) (M₄₃ₗ468-inj) orth₄₃ₗ468 6 hyp₄₃ₗ468 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ467 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ466 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ465 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ464 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ463 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ463 9 hyp₄₃ₗ463 ≤-refl
          , leaf 1 2 A₄₃ₗ462 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ462 9 hyp₄₃ₗ462 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ461 (M₄₃ₗ461) (M₄₃ₗ461-inj) orth₄₃ₗ461 6 hyp₄₃ₗ461 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ460 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ459 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ458 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ457 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₃ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ456 9 hyp₄₃ₚ9 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ455 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ454 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ454 9 hyp₄₃ₗ454 ≤-refl
             , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ453 (λ { fzero → refl }) ≤-refl)
             , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ452 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ451 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 1 2 A₄₃ₗ450 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₃ₗ450 9 hyp₄₃ₗ450 ≤-refl
                , leaf 1 2 A₄₃ₗ449 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ449 9 hyp₄₃ₗ449 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ448 (M₄₃ₗ448) (M₄₃ₗ448-inj) orth₄₃ₗ448 6 hyp₄₃ₗ448 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ447 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ446 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ445 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , leaf 1 2 A₄₃ₗ444 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ444 9 hyp₄₃ₗ444 ≤-refl
             , leaf 1 2 A₄₃ₗ443 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ443 9 hyp₄₃ₗ443 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ442 (M₄₃ₗ442) (M₄₃ₗ442-inj) orth₄₃ₗ442 6 hyp₄₃ₗ442 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ441 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ440 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ439 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ438 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ438 9 hyp₄₃ₗ438 ≤-refl
          , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ437 (λ { fzero → refl }) ≤-refl)
          , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ436 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ435 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ434 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ434 9 hyp₄₃ₗ434 ≤-refl
             , leaf 1 2 A₄₃ₗ433 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ433 9 hyp₄₃ₗ433 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ432 (M₄₃ₗ432) (M₄₃ₗ432-inj) orth₄₃ₗ432 6 hyp₄₃ₗ432 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ431 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ430 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ429 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ428 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ428 9 hyp₄₃ₗ428 ≤-refl
          , leaf 1 2 A₄₃ₗ427 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ427 9 hyp₄₃ₗ427 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 5 A₄₃ₗ426 (M₄₃ₗ426) (M₄₃ₗ426-inj) orth₄₃ₗ426 6 hyp₄₃ₗ426 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ425 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ424 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ423 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ422 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₃ₗ421 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ421 9 hyp₄₃ₗ421 ≤-refl
          , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ420 (λ { fzero → refl }) ≤-refl)
          , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ419 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ418 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₃ₗ417 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₃ₗ417 9 hyp₄₃ₗ417 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ416 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (leaf 1 5 A₄₃ₗ415 (M₄₃ₗ415) (M₄₃ₗ415-inj) orth₄₃ₗ415 6 hyp₄₃ₗ415 ≤-refl
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ414 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ413 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ412 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ411 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ410 (M₄₃ₗ410) (M₄₃ₗ410-inj) orth₄₃ₗ410 6 hyp₄₃ₗ410 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ409 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ408 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ407 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ406 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₃ₗ405 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ405 9 hyp₄₃ₗ405 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ404 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ403 (M₄₃ₗ403) (M₄₃ₗ403-inj) orth₄₃ₗ403 6 hyp₄₃ₗ403 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ402 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ401 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ400 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ399 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ398 (M₄₃ₗ398) (M₄₃ₗ398-inj) orth₄₃ₗ398 6 hyp₄₃ₗ398 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ397 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ396 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ395 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ394 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₃ₗ393 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ393 9 hyp₄₃ₗ393 ≤-refl
       , (lf₄₃ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ392 (λ { fzero → refl }) ≤-refl)
       , (lf₄₃ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₃ₗ391 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ390 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₃ₗ389 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₃ₗ389 9 hyp₄₃ₗ389 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ388 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 5 A₄₃ₗ387 (M₄₃ₗ387) (M₄₃ₗ387-inj) orth₄₃ₗ387 6 hyp₄₃ₗ387 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ386 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ385 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ384 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ383 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ382 (M₄₃ₗ382) (M₄₃ₗ382-inj) orth₄₃ₗ382 6 hyp₄₃ₗ382 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ381 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ380 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ379 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ378 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₃ₗ377 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₃ₗ377 9 hyp₄₃ₗ377 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ376 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 5 A₄₃ₗ375 (M₄₃ₗ375) (M₄₃ₗ375-inj) orth₄₃ₗ375 6 hyp₄₃ₗ375 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ374 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ373 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ372 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ371 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 5 A₄₃ₗ370 (M₄₃ₗ370) (M₄₃ₗ370-inj) orth₄₃ₗ370 6 hyp₄₃ₗ370 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ369 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ368 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ367 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₃ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₃ₗ366 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  })

-- ★★ 轨道 43 上的张量至少 11 项
V₄₃-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₃) r → 11 ≤ r
V₄₃-bound r ρ = bt-sound ω₄₃ (Pos 3) (Out 3) T₄₃ fzero cov₄₃ tree₄₃ r (rank-ix B₄₃ ρ)
