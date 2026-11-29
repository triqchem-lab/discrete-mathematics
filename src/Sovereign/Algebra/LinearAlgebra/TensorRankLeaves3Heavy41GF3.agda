{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy41GF3
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 41, 界 11）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: 668 片叶子（直线 93、平面 575）、512 个内部节点、13 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 1 个）;
--   树里有叶子只选路径的一部分（一般 mask）; mask 的格数分布 {1: 64, 2: 604}; 9 个块用共用的正交性表, 其余逐片写。
--   目标平面: 轨道 7（flatten, 9）; 轨道 11（backtracking, 10）; 轨道 15（flatten, 9）。
--   模块的组织: 668 片叶子, 不超过 1000, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V₄₁-bound 都在这里。
--   理由是编译的峰值内存: 叶子少的条目一个模块就够了, 峰值不大（读数见 PROVEN §三十九）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V₄₁-bound: 轨道 41 上的张量至少 11 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（6362 行）, 不打算手读; 要读的话从 V₄₁-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy41GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₅; V₁₅-bound)

--------------------------------------------------------------------------------
-- §1 轨道 41: 002010000; 002000100; 000000021, 界 11
--------------------------------------------------------------------------------

B₄₁ : Fin 3 → Mat₃
B₄₁ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₄₁ (fsuc fzero) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₄₁ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

T₄₁ : Fin 3 → Pos 3 → Out 3 → Trit
T₄₁ = ix B₄₁

-- 十三条候选限制到 V 上的泛函
ω₄₁ : Fin 13 → Fin 3 → Trit
ω₄₁ fzero = vec₃ T₂ T₂ T₀
ω₄₁ (fsuc fzero) = vec₃ T₁ T₀ T₀
ω₄₁ (fsuc (fsuc fzero)) = vec₃ T₀ T₂ T₀
ω₄₁ (fsuc (fsuc (fsuc fzero))) = vec₃ T₂ T₁ T₀
ω₄₁ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₀ T₀ T₂
ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₂ T₂ T₂
ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₁ T₁ T₂
ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₁ T₀ T₂
ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₀ T₂ T₂
ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₂ T₁ T₂
ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₂ T₀ T₂
ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₁ T₂ T₂
ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₀ T₁ T₂

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₄₁ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₄₁ i k))))
go₄₁ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₄₁ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₂ (ω₄₁ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₄₁ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₁ (ω₄₁ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₄₁ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₂ (ω₄₁ (fsuc (fsuc fzero))) refl refl refl k))
go₄₁ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₂ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₄₁ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₁ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₄₁ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₁ (ω₄₁ (fsuc (fsuc fzero))) refl refl refl k))
go₄₁ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₂ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₄₁ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₁ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₄₁ T₁ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₁ (ω₄₁ (fsuc fzero)) refl refl refl k))
go₄₁ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₂ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₄₁ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₁ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₄₁ T₁ T₁ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₂ (ω₄₁ fzero) refl refl refl k))
go₄₁ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₂ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₄₁ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₁ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₄₁ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₂ (ω₄₁ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₄₁ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₂ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₄₁ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₁ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₄₁ T₂ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₂ (ω₄₁ (fsuc fzero)) refl refl refl k))
go₄₁ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₂ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₄₁ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₁ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₄₁ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₁ (ω₄₁ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₄₁ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₂ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₄₁ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₁ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₄₁ T₂ T₂ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₁ (ω₄₁ fzero) refl refl refl k))
go₄₁ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₂ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₄₁ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₁ (ω₄₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))

cov₄₁ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₄₁ i k))))
cov₄₁ a (k , hk) = go₄₁ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200202022（无转置）
L₄₁ₚ0 : Mat₃
L₄₁ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₁ₚ0 : Mat₃
R₄₁ₚ0 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₁ₚ0 : Mat₃
L̂₄₁ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₁ₚ0 : Mat₃
R̂₄₁ₚ0 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₁ₚ0 : Fin 2 → Mat₃
C₄₁ₚ0 k = (mm₃ L₄₁ₚ0 (mm₃ (B₇ k) R₄₁ₚ0))
A₄₁ₚ0 : Fin 2 → Fin 3 → Trit
A₄₁ₚ0 fzero = vec₃ T₁ T₂ T₁
A₄₁ₚ0 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₄₁ₚ0 : ∀ k i j → sumFin (λ l → (A₄₁ₚ0 k l) ⊗ (B₄₁ l i j)) ≡ (C₄₁ₚ0 k i j)
eqA₄₁ₚ0 fzero fzero fzero = refl
eqA₄₁ₚ0 fzero fzero (fsuc fzero) = refl
eqA₄₁ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ0 fzero (fsuc fzero) fzero = refl
eqA₄₁ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ0 (fsuc fzero) fzero fzero = refl
eqA₄₁ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₁ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₁ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₄₁ₚ0 (C₄₁ₚ0 k)) R̂₄₁ₚ0) i j ≡ (B₇ k i j)
eqB₄₁ₚ0 fzero fzero fzero = refl
eqB₄₁ₚ0 fzero fzero (fsuc fzero) = refl
eqB₄₁ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ0 fzero (fsuc fzero) fzero = refl
eqB₄₁ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ0 (fsuc fzero) fzero fzero = refl
eqB₄₁ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₁ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₁ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₁ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₚ0 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₚ0 {r} ρ = V₇-bound r (transport-mat C₄₁ₚ0 L̂₄₁ₚ0 R̂₄₁ₚ0 B₇ eqB₄₁ₚ0 (to-basis C₄₁ₚ0 (leaf-coef B₄₁ A₄₁ₚ0 C₄₁ₚ0 eqA₄₁ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 256 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₁ₚ0 : Fin 1 → Fin 13
Sel₄₁ₚ0 fzero = fzero
o₄₁ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₁ₚ0 q ≡ i)) → sumFin (λ k → (A₄₁ₚ0 c k) ⊗ (ω₄₁ i k)) ≡ T₀
o₄₁ₚ0 fzero .(Sel₄₁ₚ0 fzero) (fzero , refl) = refl
o₄₁ₚ0 (fsuc fzero) .(Sel₄₁ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₁ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₁ₚ0 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₁ (Pos 3) (Out 3) T₄₁ (suc j) p b
lf₄₁ₚ0 pos pos-inj s pick h =
  leaf′ A₄₁ₚ0 pos pos-inj (λ q → Sel₄₁ₚ0 (s q)) pick (λ c q → o₄₁ₚ0 c (Sel₄₁ₚ0 (s q)) (s q , refl)) 9 hyp₄₁ₚ0 h

--   块 1: 目标轨道 7（flatten, 界 9）, 见证 q_l = 010100001, q_t = 000000000, s_r = 200220022（无转置）
L₄₁ₚ1 : Mat₃
L₄₁ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₁ₚ1 : Mat₃
R₄₁ₚ1 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₁ₚ1 : Mat₃
L̂₄₁ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₁ₚ1 : Mat₃
R̂₄₁ₚ1 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₁ₚ1 : Fin 2 → Mat₃
C₄₁ₚ1 k = (mm₃ L₄₁ₚ1 (mm₃ (B₇ k) R₄₁ₚ1))
A₄₁ₚ1 : Fin 2 → Fin 3 → Trit
A₄₁ₚ1 fzero = vec₃ T₀ T₂ T₂
A₄₁ₚ1 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₄₁ₚ1 : ∀ k i j → sumFin (λ l → (A₄₁ₚ1 k l) ⊗ (B₄₁ l i j)) ≡ (C₄₁ₚ1 k i j)
eqA₄₁ₚ1 fzero fzero fzero = refl
eqA₄₁ₚ1 fzero fzero (fsuc fzero) = refl
eqA₄₁ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ1 fzero (fsuc fzero) fzero = refl
eqA₄₁ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ1 (fsuc fzero) fzero fzero = refl
eqA₄₁ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₁ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₁ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₄₁ₚ1 (C₄₁ₚ1 k)) R̂₄₁ₚ1) i j ≡ (B₇ k i j)
eqB₄₁ₚ1 fzero fzero fzero = refl
eqB₄₁ₚ1 fzero fzero (fsuc fzero) = refl
eqB₄₁ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ1 fzero (fsuc fzero) fzero = refl
eqB₄₁ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ1 (fsuc fzero) fzero fzero = refl
eqB₄₁ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₁ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₁ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₁ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₚ1 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₚ1 {r} ρ = V₇-bound r (transport-mat C₄₁ₚ1 L̂₄₁ₚ1 R̂₄₁ₚ1 B₇ eqB₄₁ₚ1 (to-basis C₄₁ₚ1 (leaf-coef B₄₁ A₄₁ₚ1 C₄₁ₚ1 eqA₄₁ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 128 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₁ₚ1 : Fin 1 → Fin 13
Sel₄₁ₚ1 fzero = (fsuc fzero)
o₄₁ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₁ₚ1 q ≡ i)) → sumFin (λ k → (A₄₁ₚ1 c k) ⊗ (ω₄₁ i k)) ≡ T₀
o₄₁ₚ1 fzero .(Sel₄₁ₚ1 fzero) (fzero , refl) = refl
o₄₁ₚ1 (fsuc fzero) .(Sel₄₁ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₁ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₁ₚ1 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₁ (Pos 3) (Out 3) T₄₁ (suc j) p b
lf₄₁ₚ1 pos pos-inj s pick h =
  leaf′ A₄₁ₚ1 pos pos-inj (λ q → Sel₄₁ₚ1 (s q)) pick (λ c q → o₄₁ₚ1 c (Sel₄₁ₚ1 (s q)) (s q , refl)) 9 hyp₄₁ₚ1 h

--   块 2: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100010021, q_t = 100000000, s_r = 220222020（有转置）
L₄₁ₚ2 : Mat₃
L₄₁ₚ2 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₁ₚ2 : Mat₃
R₄₁ₚ2 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₁ₚ2 : Mat₃
L̂₄₁ₚ2 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₁ₚ2 : Mat₃
R̂₄₁ₚ2 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₁ₚ2 : Fin 2 → Mat₃
C₄₁ₚ2 k = (tr₃ (mm₃ L₄₁ₚ2 (mm₃ (B₇ k) R₄₁ₚ2)))
A₄₁ₚ2 : Fin 2 → Fin 3 → Trit
A₄₁ₚ2 fzero = vec₃ T₁ T₀ T₁
A₄₁ₚ2 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₄₁ₚ2 : ∀ k i j → sumFin (λ l → (A₄₁ₚ2 k l) ⊗ (B₄₁ l i j)) ≡ (C₄₁ₚ2 k i j)
eqA₄₁ₚ2 fzero fzero fzero = refl
eqA₄₁ₚ2 fzero fzero (fsuc fzero) = refl
eqA₄₁ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ2 fzero (fsuc fzero) fzero = refl
eqA₄₁ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ2 (fsuc fzero) fzero fzero = refl
eqA₄₁ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₁ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₁ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₄₁ₚ2 (tr₃ (C₄₁ₚ2 k))) R̂₄₁ₚ2) i j ≡ (B₇ k i j)
eqB₄₁ₚ2 fzero fzero fzero = refl
eqB₄₁ₚ2 fzero fzero (fsuc fzero) = refl
eqB₄₁ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ2 fzero (fsuc fzero) fzero = refl
eqB₄₁ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ2 (fsuc fzero) fzero fzero = refl
eqB₄₁ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₁ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₁ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₁ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₚ2 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₚ2 {r} ρ = V₇-bound r (transport-matᵀ C₄₁ₚ2 L̂₄₁ₚ2 R̂₄₁ₚ2 B₇ eqB₄₁ₚ2 (to-basis C₄₁ₚ2 (leaf-coef B₄₁ A₄₁ₚ2 C₄₁ₚ2 eqA₄₁ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 64 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₁ₚ2 : Fin 1 → Fin 13
Sel₄₁ₚ2 fzero = (fsuc (fsuc fzero))
o₄₁ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₁ₚ2 q ≡ i)) → sumFin (λ k → (A₄₁ₚ2 c k) ⊗ (ω₄₁ i k)) ≡ T₀
o₄₁ₚ2 fzero .(Sel₄₁ₚ2 fzero) (fzero , refl) = refl
o₄₁ₚ2 (fsuc fzero) .(Sel₄₁ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₁ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₁ₚ2 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₁ (Pos 3) (Out 3) T₄₁ (suc j) p b
lf₄₁ₚ2 pos pos-inj s pick h =
  leaf′ A₄₁ₚ2 pos pos-inj (λ q → Sel₄₁ₚ2 (s q)) pick (λ c q → o₄₁ₚ2 c (Sel₄₁ₚ2 (s q)) (s q , refl)) 9 hyp₄₁ₚ2 h

--   块 3: 目标轨道 11（backtracking, 界 10）, 见证 q_l = 100110001, q_t = 000000000, s_r = 100011202（无转置）
L₄₁ₚ3 : Mat₃
L₄₁ₚ3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₁ₚ3 : Mat₃
R₄₁ₚ3 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₁ₚ3 : Mat₃
L̂₄₁ₚ3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₁ₚ3 : Mat₃
R̂₄₁ₚ3 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₁ₚ3 : Fin 2 → Mat₃
C₄₁ₚ3 k = (mm₃ L₄₁ₚ3 (mm₃ (B₁₁ k) R₄₁ₚ3))
A₄₁ₚ3 : Fin 2 → Fin 3 → Trit
A₄₁ₚ3 fzero = vec₃ T₁ T₁ T₂
A₄₁ₚ3 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₄₁ₚ3 : ∀ k i j → sumFin (λ l → (A₄₁ₚ3 k l) ⊗ (B₄₁ l i j)) ≡ (C₄₁ₚ3 k i j)
eqA₄₁ₚ3 fzero fzero fzero = refl
eqA₄₁ₚ3 fzero fzero (fsuc fzero) = refl
eqA₄₁ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ3 fzero (fsuc fzero) fzero = refl
eqA₄₁ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ3 (fsuc fzero) fzero fzero = refl
eqA₄₁ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₁ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₁ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₄₁ₚ3 (C₄₁ₚ3 k)) R̂₄₁ₚ3) i j ≡ (B₁₁ k i j)
eqB₄₁ₚ3 fzero fzero fzero = refl
eqB₄₁ₚ3 fzero fzero (fsuc fzero) = refl
eqB₄₁ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ3 fzero (fsuc fzero) fzero = refl
eqB₄₁ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ3 (fsuc fzero) fzero fzero = refl
eqB₄₁ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₁ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₁ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₁ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₚ3 c k) ⊗ (T₄₁ k y z))) r → 10 ≤ r
hyp₄₁ₚ3 {r} ρ = V₁₁-bound r (transport-mat C₄₁ₚ3 L̂₄₁ₚ3 R̂₄₁ₚ3 B₁₁ eqB₄₁ₚ3 (to-basis C₄₁ₚ3 (leaf-coef B₄₁ A₄₁ₚ3 C₄₁ₚ3 eqA₄₁ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 64 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₁ₚ3 : Fin 1 → Fin 13
Sel₄₁ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₄₁ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₁ₚ3 q ≡ i)) → sumFin (λ k → (A₄₁ₚ3 c k) ⊗ (ω₄₁ i k)) ≡ T₀
o₄₁ₚ3 fzero .(Sel₄₁ₚ3 fzero) (fzero , refl) = refl
o₄₁ₚ3 (fsuc fzero) .(Sel₄₁ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₁ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₁ₚ3 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₄₁ (Pos 3) (Out 3) T₄₁ (suc j) p b
lf₄₁ₚ3 pos pos-inj s pick h =
  leaf′ A₄₁ₚ3 pos pos-inj (λ q → Sel₄₁ₚ3 (s q)) pick (λ c q → o₄₁ₚ3 c (Sel₄₁ₚ3 (s q)) (s q , refl)) 10 hyp₄₁ₚ3 h

--   块 4: 目标轨道 15（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020002（无转置）
L₄₁ₚ4 : Mat₃
L₄₁ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₁ₚ4 : Mat₃
R₄₁ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₁ₚ4 : Mat₃
L̂₄₁ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₁ₚ4 : Mat₃
R̂₄₁ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₁ₚ4 : Fin 2 → Mat₃
C₄₁ₚ4 k = (mm₃ L₄₁ₚ4 (mm₃ (B₁₅ k) R₄₁ₚ4))
A₄₁ₚ4 : Fin 2 → Fin 3 → Trit
A₄₁ₚ4 fzero = vec₃ T₂ T₀ T₀
A₄₁ₚ4 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₄₁ₚ4 : ∀ k i j → sumFin (λ l → (A₄₁ₚ4 k l) ⊗ (B₄₁ l i j)) ≡ (C₄₁ₚ4 k i j)
eqA₄₁ₚ4 fzero fzero fzero = refl
eqA₄₁ₚ4 fzero fzero (fsuc fzero) = refl
eqA₄₁ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ4 fzero (fsuc fzero) fzero = refl
eqA₄₁ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ4 (fsuc fzero) fzero fzero = refl
eqA₄₁ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₁ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₁ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₄₁ₚ4 (C₄₁ₚ4 k)) R̂₄₁ₚ4) i j ≡ (B₁₅ k i j)
eqB₄₁ₚ4 fzero fzero fzero = refl
eqB₄₁ₚ4 fzero fzero (fsuc fzero) = refl
eqB₄₁ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ4 fzero (fsuc fzero) fzero = refl
eqB₄₁ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ4 (fsuc fzero) fzero fzero = refl
eqB₄₁ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₁ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₁ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₁ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₚ4 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₚ4 {r} ρ = V₁₅-bound r (transport-mat C₄₁ₚ4 L̂₄₁ₚ4 R̂₄₁ₚ4 B₁₅ eqB₄₁ₚ4 (to-basis C₄₁ₚ4 (leaf-coef B₄₁ A₄₁ₚ4 C₄₁ₚ4 eqA₄₁ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₁ₚ4 : Fin 1 → Fin 13
Sel₄₁ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₄₁ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₁ₚ4 q ≡ i)) → sumFin (λ k → (A₄₁ₚ4 c k) ⊗ (ω₄₁ i k)) ≡ T₀
o₄₁ₚ4 fzero .(Sel₄₁ₚ4 fzero) (fzero , refl) = refl
o₄₁ₚ4 (fsuc fzero) .(Sel₄₁ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₁ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₁ₚ4 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₁ (Pos 3) (Out 3) T₄₁ (suc j) p b
lf₄₁ₚ4 pos pos-inj s pick h =
  leaf′ A₄₁ₚ4 pos pos-inj (λ q → Sel₄₁ₚ4 (s q)) pick (λ c q → o₄₁ₚ4 c (Sel₄₁ₚ4 (s q)) (s q , refl)) 9 hyp₄₁ₚ4 h

--   块 5: 目标轨道 15（flatten, 界 9）, 见证 q_l = 011101001, q_t = 000000000, s_r = 200002120（无转置）
L₄₁ₚ5 : Mat₃
L₄₁ₚ5 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₁ₚ5 : Mat₃
R₄₁ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₁ₚ5 : Mat₃
L̂₄₁ₚ5 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₁ₚ5 : Mat₃
R̂₄₁ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₁ₚ5 : Fin 2 → Mat₃
C₄₁ₚ5 k = (mm₃ L₄₁ₚ5 (mm₃ (B₁₅ k) R₄₁ₚ5))
A₄₁ₚ5 : Fin 2 → Fin 3 → Trit
A₄₁ₚ5 fzero = vec₃ T₁ T₀ T₂
A₄₁ₚ5 (fsuc fzero) = vec₃ T₁ T₂ T₀
eqA₄₁ₚ5 : ∀ k i j → sumFin (λ l → (A₄₁ₚ5 k l) ⊗ (B₄₁ l i j)) ≡ (C₄₁ₚ5 k i j)
eqA₄₁ₚ5 fzero fzero fzero = refl
eqA₄₁ₚ5 fzero fzero (fsuc fzero) = refl
eqA₄₁ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ5 fzero (fsuc fzero) fzero = refl
eqA₄₁ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ5 (fsuc fzero) fzero fzero = refl
eqA₄₁ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₁ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₁ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₄₁ₚ5 (C₄₁ₚ5 k)) R̂₄₁ₚ5) i j ≡ (B₁₅ k i j)
eqB₄₁ₚ5 fzero fzero fzero = refl
eqB₄₁ₚ5 fzero fzero (fsuc fzero) = refl
eqB₄₁ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ5 fzero (fsuc fzero) fzero = refl
eqB₄₁ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ5 (fsuc fzero) fzero fzero = refl
eqB₄₁ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₁ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₁ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₁ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₚ5 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₚ5 {r} ρ = V₁₅-bound r (transport-mat C₄₁ₚ5 L̂₄₁ₚ5 R̂₄₁ₚ5 B₁₅ eqB₄₁ₚ5 (to-basis C₄₁ₚ5 (leaf-coef B₄₁ A₄₁ₚ5 C₄₁ₚ5 eqA₄₁ₚ5 ρ)))

--   这一块的叶子用到的候选编号（升序）[5], 叶子 12 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₁ₚ5 : Fin 1 → Fin 13
Sel₄₁ₚ5 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
o₄₁ₚ5 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₁ₚ5 q ≡ i)) → sumFin (λ k → (A₄₁ₚ5 c k) ⊗ (ω₄₁ i k)) ≡ T₀
o₄₁ₚ5 fzero .(Sel₄₁ₚ5 fzero) (fzero , refl) = refl
o₄₁ₚ5 (fsuc fzero) .(Sel₄₁ₚ5 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₁ₚ5 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₁ₚ5 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₁ (Pos 3) (Out 3) T₄₁ (suc j) p b
lf₄₁ₚ5 pos pos-inj s pick h =
  leaf′ A₄₁ₚ5 pos pos-inj (λ q → Sel₄₁ₚ5 (s q)) pick (λ c q → o₄₁ₚ5 c (Sel₄₁ₚ5 (s q)) (s q , refl)) 9 hyp₄₁ₚ5 h

--   块 6: 目标轨道 15（flatten, 界 9）, 见证 q_l = 021201001, q_t = 000000000, s_r = 100002220（无转置）
L₄₁ₚ6 : Mat₃
L₄₁ₚ6 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₁ₚ6 : Mat₃
R₄₁ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₁ₚ6 : Mat₃
L̂₄₁ₚ6 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₁ₚ6 : Mat₃
R̂₄₁ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₁ₚ6 : Fin 2 → Mat₃
C₄₁ₚ6 k = (mm₃ L₄₁ₚ6 (mm₃ (B₁₅ k) R₄₁ₚ6))
A₄₁ₚ6 : Fin 2 → Fin 3 → Trit
A₄₁ₚ6 fzero = vec₃ T₂ T₀ T₂
A₄₁ₚ6 (fsuc fzero) = vec₃ T₂ T₁ T₀
eqA₄₁ₚ6 : ∀ k i j → sumFin (λ l → (A₄₁ₚ6 k l) ⊗ (B₄₁ l i j)) ≡ (C₄₁ₚ6 k i j)
eqA₄₁ₚ6 fzero fzero fzero = refl
eqA₄₁ₚ6 fzero fzero (fsuc fzero) = refl
eqA₄₁ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ6 fzero (fsuc fzero) fzero = refl
eqA₄₁ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ6 (fsuc fzero) fzero fzero = refl
eqA₄₁ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₁ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₁ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₄₁ₚ6 (C₄₁ₚ6 k)) R̂₄₁ₚ6) i j ≡ (B₁₅ k i j)
eqB₄₁ₚ6 fzero fzero fzero = refl
eqB₄₁ₚ6 fzero fzero (fsuc fzero) = refl
eqB₄₁ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ6 fzero (fsuc fzero) fzero = refl
eqB₄₁ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ6 (fsuc fzero) fzero fzero = refl
eqB₄₁ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₁ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₁ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₁ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₚ6 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₚ6 {r} ρ = V₁₅-bound r (transport-mat C₄₁ₚ6 L̂₄₁ₚ6 R̂₄₁ₚ6 B₁₅ eqB₄₁ₚ6 (to-basis C₄₁ₚ6 (leaf-coef B₄₁ A₄₁ₚ6 C₄₁ₚ6 eqA₄₁ₚ6 ρ)))

--   这一块的叶子用到的候选编号（升序）[6], 叶子 9 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₁ₚ6 : Fin 1 → Fin 13
Sel₄₁ₚ6 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
o₄₁ₚ6 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₁ₚ6 q ≡ i)) → sumFin (λ k → (A₄₁ₚ6 c k) ⊗ (ω₄₁ i k)) ≡ T₀
o₄₁ₚ6 fzero .(Sel₄₁ₚ6 fzero) (fzero , refl) = refl
o₄₁ₚ6 (fsuc fzero) .(Sel₄₁ₚ6 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₁ₚ6 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₁ₚ6 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₁ (Pos 3) (Out 3) T₄₁ (suc j) p b
lf₄₁ₚ6 pos pos-inj s pick h =
  leaf′ A₄₁ₚ6 pos pos-inj (λ q → Sel₄₁ₚ6 (s q)) pick (λ c q → o₄₁ₚ6 c (Sel₄₁ₚ6 (s q)) (s q , refl)) 9 hyp₄₁ₚ6 h

--   块 7: 目标轨道 15（flatten, 界 9）, 见证 q_l = 021201001, q_t = 000000000, s_r = 100202020（无转置）
L₄₁ₚ7 : Mat₃
L₄₁ₚ7 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₁ₚ7 : Mat₃
R₄₁ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₁ₚ7 : Mat₃
L̂₄₁ₚ7 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₁ₚ7 : Mat₃
R̂₄₁ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₁ₚ7 : Fin 2 → Mat₃
C₄₁ₚ7 k = (mm₃ L₄₁ₚ7 (mm₃ (B₁₅ k) R₄₁ₚ7))
A₄₁ₚ7 : Fin 2 → Fin 3 → Trit
A₄₁ₚ7 fzero = vec₃ T₂ T₀ T₂
A₄₁ₚ7 (fsuc fzero) = vec₃ T₂ T₁ T₂
eqA₄₁ₚ7 : ∀ k i j → sumFin (λ l → (A₄₁ₚ7 k l) ⊗ (B₄₁ l i j)) ≡ (C₄₁ₚ7 k i j)
eqA₄₁ₚ7 fzero fzero fzero = refl
eqA₄₁ₚ7 fzero fzero (fsuc fzero) = refl
eqA₄₁ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ7 fzero (fsuc fzero) fzero = refl
eqA₄₁ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ7 (fsuc fzero) fzero fzero = refl
eqA₄₁ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₁ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₁ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₄₁ₚ7 (C₄₁ₚ7 k)) R̂₄₁ₚ7) i j ≡ (B₁₅ k i j)
eqB₄₁ₚ7 fzero fzero fzero = refl
eqB₄₁ₚ7 fzero fzero (fsuc fzero) = refl
eqB₄₁ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ7 fzero (fsuc fzero) fzero = refl
eqB₄₁ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ7 (fsuc fzero) fzero fzero = refl
eqB₄₁ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₁ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₁ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₁ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₚ7 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₚ7 {r} ρ = V₁₅-bound r (transport-mat C₄₁ₚ7 L̂₄₁ₚ7 R̂₄₁ₚ7 B₁₅ eqB₄₁ₚ7 (to-basis C₄₁ₚ7 (leaf-coef B₄₁ A₄₁ₚ7 C₄₁ₚ7 eqA₄₁ₚ7 ρ)))

--   这一块的叶子用到的候选编号（升序）[7], 叶子 9 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₁ₚ7 : Fin 1 → Fin 13
Sel₄₁ₚ7 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
o₄₁ₚ7 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₁ₚ7 q ≡ i)) → sumFin (λ k → (A₄₁ₚ7 c k) ⊗ (ω₄₁ i k)) ≡ T₀
o₄₁ₚ7 fzero .(Sel₄₁ₚ7 fzero) (fzero , refl) = refl
o₄₁ₚ7 (fsuc fzero) .(Sel₄₁ₚ7 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₁ₚ7 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₁ₚ7 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₁ (Pos 3) (Out 3) T₄₁ (suc j) p b
lf₄₁ₚ7 pos pos-inj s pick h =
  leaf′ A₄₁ₚ7 pos pos-inj (λ q → Sel₄₁ₚ7 (s q)) pick (λ c q → o₄₁ₚ7 c (Sel₄₁ₚ7 (s q)) (s q , refl)) 9 hyp₄₁ₚ7 h

--   块 8: 目标轨道 15（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200120202（无转置）
L₄₁ₚ8 : Mat₃
L₄₁ₚ8 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₁ₚ8 : Mat₃
R₄₁ₚ8 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₁ₚ8 : Mat₃
L̂₄₁ₚ8 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₁ₚ8 : Mat₃
R̂₄₁ₚ8 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₁ₚ8 : Fin 2 → Mat₃
C₄₁ₚ8 k = (mm₃ L₄₁ₚ8 (mm₃ (B₁₅ k) R₄₁ₚ8))
A₄₁ₚ8 : Fin 2 → Fin 3 → Trit
A₄₁ₚ8 fzero = vec₃ T₂ T₀ T₀
A₄₁ₚ8 (fsuc fzero) = vec₃ T₀ T₂ T₁
eqA₄₁ₚ8 : ∀ k i j → sumFin (λ l → (A₄₁ₚ8 k l) ⊗ (B₄₁ l i j)) ≡ (C₄₁ₚ8 k i j)
eqA₄₁ₚ8 fzero fzero fzero = refl
eqA₄₁ₚ8 fzero fzero (fsuc fzero) = refl
eqA₄₁ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ8 fzero (fsuc fzero) fzero = refl
eqA₄₁ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ8 (fsuc fzero) fzero fzero = refl
eqA₄₁ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₁ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₁ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₄₁ₚ8 (C₄₁ₚ8 k)) R̂₄₁ₚ8) i j ≡ (B₁₅ k i j)
eqB₄₁ₚ8 fzero fzero fzero = refl
eqB₄₁ₚ8 fzero fzero (fsuc fzero) = refl
eqB₄₁ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ8 fzero (fsuc fzero) fzero = refl
eqB₄₁ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ8 (fsuc fzero) fzero fzero = refl
eqB₄₁ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₁ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₁ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₁ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₚ8 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₚ8 {r} ρ = V₁₅-bound r (transport-mat C₄₁ₚ8 L̂₄₁ₚ8 R̂₄₁ₚ8 B₁₅ eqB₄₁ₚ8 (to-basis C₄₁ₚ8 (leaf-coef B₄₁ A₄₁ₚ8 C₄₁ₚ8 eqA₄₁ₚ8 ρ)))

--   这一块的叶子用到的候选编号（升序）[8], 叶子 6 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₁ₚ8 : Fin 1 → Fin 13
Sel₄₁ₚ8 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
o₄₁ₚ8 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₁ₚ8 q ≡ i)) → sumFin (λ k → (A₄₁ₚ8 c k) ⊗ (ω₄₁ i k)) ≡ T₀
o₄₁ₚ8 fzero .(Sel₄₁ₚ8 fzero) (fzero , refl) = refl
o₄₁ₚ8 (fsuc fzero) .(Sel₄₁ₚ8 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₁ₚ8 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₁ₚ8 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₁ (Pos 3) (Out 3) T₄₁ (suc j) p b
lf₄₁ₚ8 pos pos-inj s pick h =
  leaf′ A₄₁ₚ8 pos pos-inj (λ q → Sel₄₁ₚ8 (s q)) pick (λ c q → o₄₁ₚ8 c (Sel₄₁ₚ8 (s q)) (s q , refl)) 9 hyp₄₁ₚ8 h

--   块 9: 目标轨道 15（flatten, 界 9）, 见证 q_l = 011101001, q_t = 000000000, s_r = 200202220（无转置）
L₄₁ₚ9 : Mat₃
L₄₁ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₁ₚ9 : Mat₃
R₄₁ₚ9 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₁ₚ9 : Mat₃
L̂₄₁ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₁ₚ9 : Mat₃
R̂₄₁ₚ9 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₁ₚ9 : Fin 2 → Mat₃
C₄₁ₚ9 k = (mm₃ L₄₁ₚ9 (mm₃ (B₁₅ k) R₄₁ₚ9))
A₄₁ₚ9 : Fin 2 → Fin 3 → Trit
A₄₁ₚ9 fzero = vec₃ T₁ T₀ T₂
A₄₁ₚ9 (fsuc fzero) = vec₃ T₁ T₂ T₁
eqA₄₁ₚ9 : ∀ k i j → sumFin (λ l → (A₄₁ₚ9 k l) ⊗ (B₄₁ l i j)) ≡ (C₄₁ₚ9 k i j)
eqA₄₁ₚ9 fzero fzero fzero = refl
eqA₄₁ₚ9 fzero fzero (fsuc fzero) = refl
eqA₄₁ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ9 fzero (fsuc fzero) fzero = refl
eqA₄₁ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ9 (fsuc fzero) fzero fzero = refl
eqA₄₁ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₁ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₁ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₄₁ₚ9 (C₄₁ₚ9 k)) R̂₄₁ₚ9) i j ≡ (B₁₅ k i j)
eqB₄₁ₚ9 fzero fzero fzero = refl
eqB₄₁ₚ9 fzero fzero (fsuc fzero) = refl
eqB₄₁ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ9 fzero (fsuc fzero) fzero = refl
eqB₄₁ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ9 (fsuc fzero) fzero fzero = refl
eqB₄₁ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₁ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₁ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₁ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₚ9 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₚ9 {r} ρ = V₁₅-bound r (transport-mat C₄₁ₚ9 L̂₄₁ₚ9 R̂₄₁ₚ9 B₁₅ eqB₄₁ₚ9 (to-basis C₄₁ₚ9 (leaf-coef B₄₁ A₄₁ₚ9 C₄₁ₚ9 eqA₄₁ₚ9 ρ)))


--   块 10: 目标轨道 15（flatten, 界 9）, 见证 q_l = 011101001, q_t = 000000000, s_r = 200102020（无转置）
L₄₁ₚ10 : Mat₃
L₄₁ₚ10 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₁ₚ10 : Mat₃
R₄₁ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₁ₚ10 : Mat₃
L̂₄₁ₚ10 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₁ₚ10 : Mat₃
R̂₄₁ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₁ₚ10 : Fin 2 → Mat₃
C₄₁ₚ10 k = (mm₃ L₄₁ₚ10 (mm₃ (B₁₅ k) R₄₁ₚ10))
A₄₁ₚ10 : Fin 2 → Fin 3 → Trit
A₄₁ₚ10 fzero = vec₃ T₁ T₀ T₂
A₄₁ₚ10 (fsuc fzero) = vec₃ T₁ T₂ T₂
eqA₄₁ₚ10 : ∀ k i j → sumFin (λ l → (A₄₁ₚ10 k l) ⊗ (B₄₁ l i j)) ≡ (C₄₁ₚ10 k i j)
eqA₄₁ₚ10 fzero fzero fzero = refl
eqA₄₁ₚ10 fzero fzero (fsuc fzero) = refl
eqA₄₁ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ10 fzero (fsuc fzero) fzero = refl
eqA₄₁ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ10 (fsuc fzero) fzero fzero = refl
eqA₄₁ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₁ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₁ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₄₁ₚ10 (C₄₁ₚ10 k)) R̂₄₁ₚ10) i j ≡ (B₁₅ k i j)
eqB₄₁ₚ10 fzero fzero fzero = refl
eqB₄₁ₚ10 fzero fzero (fsuc fzero) = refl
eqB₄₁ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ10 fzero (fsuc fzero) fzero = refl
eqB₄₁ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ10 (fsuc fzero) fzero fzero = refl
eqB₄₁ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₁ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₁ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₁ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₚ10 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₚ10 {r} ρ = V₁₅-bound r (transport-mat C₄₁ₚ10 L̂₄₁ₚ10 R̂₄₁ₚ10 B₁₅ eqB₄₁ₚ10 (to-basis C₄₁ₚ10 (leaf-coef B₄₁ A₄₁ₚ10 C₄₁ₚ10 eqA₄₁ₚ10 ρ)))


--   块 11: 目标轨道 15（flatten, 界 9）, 见证 q_l = 021201001, q_t = 000000000, s_r = 100102120（无转置）
L₄₁ₚ11 : Mat₃
L₄₁ₚ11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₁ₚ11 : Mat₃
R₄₁ₚ11 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₁ₚ11 : Mat₃
L̂₄₁ₚ11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₁ₚ11 : Mat₃
R̂₄₁ₚ11 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₁ₚ11 : Fin 2 → Mat₃
C₄₁ₚ11 k = (mm₃ L₄₁ₚ11 (mm₃ (B₁₅ k) R₄₁ₚ11))
A₄₁ₚ11 : Fin 2 → Fin 3 → Trit
A₄₁ₚ11 fzero = vec₃ T₂ T₀ T₂
A₄₁ₚ11 (fsuc fzero) = vec₃ T₂ T₁ T₁
eqA₄₁ₚ11 : ∀ k i j → sumFin (λ l → (A₄₁ₚ11 k l) ⊗ (B₄₁ l i j)) ≡ (C₄₁ₚ11 k i j)
eqA₄₁ₚ11 fzero fzero fzero = refl
eqA₄₁ₚ11 fzero fzero (fsuc fzero) = refl
eqA₄₁ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ11 fzero (fsuc fzero) fzero = refl
eqA₄₁ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ11 (fsuc fzero) fzero fzero = refl
eqA₄₁ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₁ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₁ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₄₁ₚ11 (C₄₁ₚ11 k)) R̂₄₁ₚ11) i j ≡ (B₁₅ k i j)
eqB₄₁ₚ11 fzero fzero fzero = refl
eqB₄₁ₚ11 fzero fzero (fsuc fzero) = refl
eqB₄₁ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ11 fzero (fsuc fzero) fzero = refl
eqB₄₁ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ11 (fsuc fzero) fzero fzero = refl
eqB₄₁ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₁ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₁ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₁ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₚ11 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₚ11 {r} ρ = V₁₅-bound r (transport-mat C₄₁ₚ11 L̂₄₁ₚ11 R̂₄₁ₚ11 B₁₅ eqB₄₁ₚ11 (to-basis C₄₁ₚ11 (leaf-coef B₄₁ A₄₁ₚ11 C₄₁ₚ11 eqA₄₁ₚ11 ρ)))


--   块 12: 目标轨道 15（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200220102（无转置）
L₄₁ₚ12 : Mat₃
L₄₁ₚ12 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₁ₚ12 : Mat₃
R₄₁ₚ12 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₁ₚ12 : Mat₃
L̂₄₁ₚ12 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₁ₚ12 : Mat₃
R̂₄₁ₚ12 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₁ₚ12 : Fin 2 → Mat₃
C₄₁ₚ12 k = (mm₃ L₄₁ₚ12 (mm₃ (B₁₅ k) R₄₁ₚ12))
A₄₁ₚ12 : Fin 2 → Fin 3 → Trit
A₄₁ₚ12 fzero = vec₃ T₂ T₀ T₀
A₄₁ₚ12 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₄₁ₚ12 : ∀ k i j → sumFin (λ l → (A₄₁ₚ12 k l) ⊗ (B₄₁ l i j)) ≡ (C₄₁ₚ12 k i j)
eqA₄₁ₚ12 fzero fzero fzero = refl
eqA₄₁ₚ12 fzero fzero (fsuc fzero) = refl
eqA₄₁ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ12 fzero (fsuc fzero) fzero = refl
eqA₄₁ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ12 (fsuc fzero) fzero fzero = refl
eqA₄₁ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₁ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₁ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₁ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₁ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₁ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₁ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₄₁ₚ12 (C₄₁ₚ12 k)) R̂₄₁ₚ12) i j ≡ (B₁₅ k i j)
eqB₄₁ₚ12 fzero fzero fzero = refl
eqB₄₁ₚ12 fzero fzero (fsuc fzero) = refl
eqB₄₁ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ12 fzero (fsuc fzero) fzero = refl
eqB₄₁ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ12 (fsuc fzero) fzero fzero = refl
eqB₄₁ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₁ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₁ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₁ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₁ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₁ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₁ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₁ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₚ12 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₚ12 {r} ρ = V₁₅-bound r (transport-mat C₄₁ₚ12 L̂₄₁ₚ12 R̂₄₁ₚ12 B₁₅ eqB₄₁ₚ12 (to-basis C₄₁ₚ12 (leaf-coef B₄₁ A₄₁ₚ12 C₄₁ₚ12 eqA₄₁ₚ12 ρ)))


-- 叶子（668 片: 直线 93、平面 575）: 路径、mask 选中的格（证书从最早的一格数起; 内核的 path-nth 从最新数起, 所以格取 n−1−格）
--   叶 0: 路径 (0, 0), 选格 [0, 1], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ0 : Fin 2 → Fin 1
s₄₁ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1: 路径 (1, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ1 : Fin 2 → Fin 1
s₄₁ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2: 路径 (1, 1), 选格 [0, 1], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ2 : Fin 2 → Fin 1
s₄₁ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 3: 路径 (2, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ3 : Fin 2 → Fin 1
s₄₁ₗ3 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 4: 路径 (2, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ4 : Fin 2 → Fin 1
s₄₁ₗ4 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 5: 路径 (2, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ5 : Fin 2 → Fin 1
s₄₁ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 6: 路径 (2, 2), 选格 [0, 1], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ6 : Fin 2 → Fin 1
s₄₁ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 7: 路径 (3), 选格 [0], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ7 : Fin 1 → Fin 1
s₄₁ₗ7 = (λ { fzero → fzero })

--   叶 8: 路径 (4, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ8 : Fin 2 → Fin 1
s₄₁ₗ8 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 9: 路径 (4, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ9 : Fin 2 → Fin 1
s₄₁ₗ9 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 10: 路径 (4, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ10 : Fin 2 → Fin 1
s₄₁ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 11: 路径 (4, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ11 : Fin 2 → Fin 1
s₄₁ₗ11 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 12: 路径 (4, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ12 : Fin 2 → Fin 1
s₄₁ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 13: 路径 (4, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ13 : Fin 2 → Fin 1
s₄₁ₗ13 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 14: 路径 (4, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ14 : Fin 2 → Fin 1
s₄₁ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 15: 路径 (4, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ15 : Fin 1 → Fin 1
s₄₁ₗ15 = (λ { fzero → fzero })

--   叶 16: 路径 (4, 4), 选格 [0, 1], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ16 : Fin 2 → Fin 1
s₄₁ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 17: 路径 (5, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ17 : Fin 2 → Fin 1
s₄₁ₗ17 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 18: 路径 (5, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ18 : Fin 2 → Fin 1
s₄₁ₗ18 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 19: 路径 (5, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ19 : Fin 2 → Fin 1
s₄₁ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 20: 路径 (5, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ20 : Fin 2 → Fin 1
s₄₁ₗ20 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 21: 路径 (5, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ21 : Fin 2 → Fin 1
s₄₁ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 22: 路径 (5, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ22 : Fin 2 → Fin 1
s₄₁ₗ22 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 23: 路径 (5, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ23 : Fin 2 → Fin 1
s₄₁ₗ23 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 24: 路径 (5, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ24 : Fin 1 → Fin 1
s₄₁ₗ24 = (λ { fzero → fzero })

--   叶 25: 路径 (5, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ25 : Fin 2 → Fin 1
s₄₁ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 26: 路径 (5, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ26 : Fin 2 → Fin 1
s₄₁ₗ26 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 27: 路径 (5, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ27 : Fin 2 → Fin 1
s₄₁ₗ27 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 28: 路径 (5, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ28 : Fin 2 → Fin 1
s₄₁ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 29: 路径 (5, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ29 : Fin 2 → Fin 1
s₄₁ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 30: 路径 (5, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ30 : Fin 2 → Fin 1
s₄₁ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 31: 路径 (5, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ31 : Fin 2 → Fin 1
s₄₁ₗ31 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 32: 路径 (5, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ32 : Fin 1 → Fin 1
s₄₁ₗ32 = (λ { fzero → fzero })

--   叶 33: 路径 (5, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ33 : Fin 2 → Fin 1
s₄₁ₗ33 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 34: 路径 (5, 5), 选格 [0, 1], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ34 : Fin 2 → Fin 1
s₄₁ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 35: 路径 (6, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ35 : Fin 2 → Fin 1
s₄₁ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 36: 路径 (6, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ36 : Fin 2 → Fin 1
s₄₁ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 37: 路径 (6, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ37 : Fin 2 → Fin 1
s₄₁ₗ37 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 38: 路径 (6, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ38 : Fin 2 → Fin 1
s₄₁ₗ38 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 39: 路径 (6, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ39 : Fin 2 → Fin 1
s₄₁ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 40: 路径 (6, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ40 : Fin 2 → Fin 1
s₄₁ₗ40 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 41: 路径 (6, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ41 : Fin 2 → Fin 1
s₄₁ₗ41 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 42: 路径 (6, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ42 : Fin 1 → Fin 1
s₄₁ₗ42 = (λ { fzero → fzero })

--   叶 43: 路径 (6, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ43 : Fin 2 → Fin 1
s₄₁ₗ43 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 44: 路径 (6, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ44 : Fin 2 → Fin 1
s₄₁ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 45: 路径 (6, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ45 : Fin 2 → Fin 1
s₄₁ₗ45 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 46: 路径 (6, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ46 : Fin 2 → Fin 1
s₄₁ₗ46 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 47: 路径 (6, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ47 : Fin 2 → Fin 1
s₄₁ₗ47 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 48: 路径 (6, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ48 : Fin 2 → Fin 1
s₄₁ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 49: 路径 (6, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ49 : Fin 2 → Fin 1
s₄₁ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 50: 路径 (6, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ50 : Fin 1 → Fin 1
s₄₁ₗ50 = (λ { fzero → fzero })

--   叶 51: 路径 (6, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ51 : Fin 2 → Fin 1
s₄₁ₗ51 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 52: 路径 (6, 5, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ52 : Fin 2 → Fin 1
s₄₁ₗ52 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 53: 路径 (6, 5, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ53 : Fin 2 → Fin 1
s₄₁ₗ53 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 54: 路径 (6, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ54 : Fin 2 → Fin 1
s₄₁ₗ54 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 55: 路径 (6, 5, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ55 : Fin 2 → Fin 1
s₄₁ₗ55 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 56: 路径 (6, 5, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ56 : Fin 2 → Fin 1
s₄₁ₗ56 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 57: 路径 (6, 5, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ57 : Fin 2 → Fin 1
s₄₁ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 58: 路径 (6, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ58 : Fin 2 → Fin 1
s₄₁ₗ58 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 59: 路径 (6, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ59 : Fin 1 → Fin 1
s₄₁ₗ59 = (λ { fzero → fzero })

--   叶 60: 路径 (6, 5, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ60 : Fin 2 → Fin 1
s₄₁ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 61: 路径 (6, 5, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ61 : Fin 2 → Fin 1
s₄₁ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 62: 路径 (6, 5, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ62 : Fin 2 → Fin 1
s₄₁ₗ62 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 63: 路径 (6, 5, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ63 : Fin 2 → Fin 1
s₄₁ₗ63 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 64: 路径 (6, 5, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ64 : Fin 2 → Fin 1
s₄₁ₗ64 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 65: 路径 (6, 5, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ65 : Fin 2 → Fin 1
s₄₁ₗ65 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 66: 路径 (6, 5, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ66 : Fin 2 → Fin 1
s₄₁ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 67: 路径 (6, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ67 : Fin 1 → Fin 1
s₄₁ₗ67 = (λ { fzero → fzero })

--   叶 68: 路径 (6, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ68 : Fin 2 → Fin 1
s₄₁ₗ68 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 69: 路径 (6, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ69 : Fin 2 → Fin 1
s₄₁ₗ69 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 70: 路径 (6, 6), 选格 [0, 1], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ70 : Fin 2 → Fin 1
s₄₁ₗ70 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 71: 路径 (7, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ71 : Fin 2 → Fin 1
s₄₁ₗ71 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 72: 路径 (7, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ72 : Fin 2 → Fin 1
s₄₁ₗ72 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 73: 路径 (7, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ73 : Fin 2 → Fin 1
s₄₁ₗ73 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 74: 路径 (7, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ74 : Fin 2 → Fin 1
s₄₁ₗ74 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 75: 路径 (7, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ75 : Fin 2 → Fin 1
s₄₁ₗ75 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 76: 路径 (7, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ76 : Fin 2 → Fin 1
s₄₁ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 77: 路径 (7, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ77 : Fin 2 → Fin 1
s₄₁ₗ77 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 78: 路径 (7, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ78 : Fin 1 → Fin 1
s₄₁ₗ78 = (λ { fzero → fzero })

--   叶 79: 路径 (7, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ79 : Fin 2 → Fin 1
s₄₁ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 80: 路径 (7, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ80 : Fin 2 → Fin 1
s₄₁ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 81: 路径 (7, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ81 : Fin 2 → Fin 1
s₄₁ₗ81 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 82: 路径 (7, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ82 : Fin 2 → Fin 1
s₄₁ₗ82 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 83: 路径 (7, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ83 : Fin 2 → Fin 1
s₄₁ₗ83 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 84: 路径 (7, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ84 : Fin 2 → Fin 1
s₄₁ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 85: 路径 (7, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ85 : Fin 2 → Fin 1
s₄₁ₗ85 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 86: 路径 (7, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ86 : Fin 1 → Fin 1
s₄₁ₗ86 = (λ { fzero → fzero })

--   叶 87: 路径 (7, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ87 : Fin 2 → Fin 1
s₄₁ₗ87 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 88: 路径 (7, 5), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ88 : Fin 1 → Fin 3 → Trit
A₄₁ₗ88 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ88 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ88 c k) ⊗ (ω₄₁ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ88 fzero fzero = refl
orth₄₁ₗ88 fzero (fsuc fzero) = refl
hyp₄₁ₗ88 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ88 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ88 = line-bound≡ B₄₁ A₄₁ₗ88 9 refl

--   叶 89: 路径 (7, 6, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ89 : Fin 2 → Fin 1
s₄₁ₗ89 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 90: 路径 (7, 6, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ90 : Fin 2 → Fin 1
s₄₁ₗ90 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 91: 路径 (7, 6, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ91 : Fin 2 → Fin 1
s₄₁ₗ91 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 92: 路径 (7, 6, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ92 : Fin 2 → Fin 1
s₄₁ₗ92 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 93: 路径 (7, 6, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ93 : Fin 2 → Fin 1
s₄₁ₗ93 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 94: 路径 (7, 6, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ94 : Fin 2 → Fin 1
s₄₁ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 95: 路径 (7, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ95 : Fin 2 → Fin 1
s₄₁ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 96: 路径 (7, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ96 : Fin 1 → Fin 1
s₄₁ₗ96 = (λ { fzero → fzero })

--   叶 97: 路径 (7, 6, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ97 : Fin 2 → Fin 1
s₄₁ₗ97 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 98: 路径 (7, 6, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ98 : Fin 2 → Fin 1
s₄₁ₗ98 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 99: 路径 (7, 6, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ99 : Fin 2 → Fin 1
s₄₁ₗ99 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 100: 路径 (7, 6, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ100 : Fin 2 → Fin 1
s₄₁ₗ100 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 101: 路径 (7, 6, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ101 : Fin 2 → Fin 1
s₄₁ₗ101 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 102: 路径 (7, 6, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ102 : Fin 2 → Fin 1
s₄₁ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 103: 路径 (7, 6, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ103 : Fin 2 → Fin 1
s₄₁ₗ103 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 104: 路径 (7, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ104 : Fin 1 → Fin 1
s₄₁ₗ104 = (λ { fzero → fzero })

--   叶 105: 路径 (7, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ105 : Fin 2 → Fin 1
s₄₁ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 106: 路径 (7, 6, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ106 : Fin 1 → Fin 3 → Trit
A₄₁ₗ106 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ106 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ106 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ106 fzero fzero = refl
orth₄₁ₗ106 fzero (fsuc fzero) = refl
hyp₄₁ₗ106 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ106 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ106 = line-bound≡ B₄₁ A₄₁ₗ106 9 refl

--   叶 107: 路径 (7, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ107 : Fin 2 → Fin 1
s₄₁ₗ107 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 108: 路径 (7, 7), 选格 [0, 1], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ108 : Fin 2 → Fin 1
s₄₁ₗ108 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 109: 路径 (8, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ109 : Fin 2 → Fin 1
s₄₁ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 110: 路径 (8, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ110 : Fin 2 → Fin 1
s₄₁ₗ110 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 111: 路径 (8, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ111 : Fin 2 → Fin 1
s₄₁ₗ111 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 112: 路径 (8, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ112 : Fin 2 → Fin 1
s₄₁ₗ112 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 113: 路径 (8, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ113 : Fin 2 → Fin 1
s₄₁ₗ113 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 114: 路径 (8, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ114 : Fin 2 → Fin 1
s₄₁ₗ114 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 115: 路径 (8, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ115 : Fin 2 → Fin 1
s₄₁ₗ115 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 116: 路径 (8, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ116 : Fin 1 → Fin 1
s₄₁ₗ116 = (λ { fzero → fzero })

--   叶 117: 路径 (8, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ117 : Fin 2 → Fin 1
s₄₁ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 118: 路径 (8, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ118 : Fin 2 → Fin 1
s₄₁ₗ118 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 119: 路径 (8, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ119 : Fin 2 → Fin 1
s₄₁ₗ119 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 120: 路径 (8, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ120 : Fin 2 → Fin 1
s₄₁ₗ120 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 121: 路径 (8, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ121 : Fin 2 → Fin 1
s₄₁ₗ121 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 122: 路径 (8, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ122 : Fin 2 → Fin 1
s₄₁ₗ122 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 123: 路径 (8, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ123 : Fin 2 → Fin 1
s₄₁ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 124: 路径 (8, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ124 : Fin 1 → Fin 1
s₄₁ₗ124 = (λ { fzero → fzero })

--   叶 125: 路径 (8, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ125 : Fin 2 → Fin 1
s₄₁ₗ125 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 126: 路径 (8, 5, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ126 : Fin 2 → Fin 1
s₄₁ₗ126 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 127: 路径 (8, 5, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ127 : Fin 2 → Fin 1
s₄₁ₗ127 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 128: 路径 (8, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ128 : Fin 2 → Fin 1
s₄₁ₗ128 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 129: 路径 (8, 5, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ129 : Fin 2 → Fin 1
s₄₁ₗ129 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 130: 路径 (8, 5, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ130 : Fin 2 → Fin 1
s₄₁ₗ130 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 131: 路径 (8, 5, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ131 : Fin 2 → Fin 1
s₄₁ₗ131 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 132: 路径 (8, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ132 : Fin 2 → Fin 1
s₄₁ₗ132 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 133: 路径 (8, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ133 : Fin 1 → Fin 1
s₄₁ₗ133 = (λ { fzero → fzero })

--   叶 134: 路径 (8, 5, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ134 : Fin 2 → Fin 1
s₄₁ₗ134 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 135: 路径 (8, 5, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ135 : Fin 2 → Fin 1
s₄₁ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 136: 路径 (8, 5, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ136 : Fin 2 → Fin 1
s₄₁ₗ136 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 137: 路径 (8, 5, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ137 : Fin 2 → Fin 1
s₄₁ₗ137 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 138: 路径 (8, 5, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ138 : Fin 2 → Fin 1
s₄₁ₗ138 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 139: 路径 (8, 5, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ139 : Fin 2 → Fin 1
s₄₁ₗ139 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 140: 路径 (8, 5, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ140 : Fin 2 → Fin 1
s₄₁ₗ140 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 141: 路径 (8, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ141 : Fin 1 → Fin 1
s₄₁ₗ141 = (λ { fzero → fzero })

--   叶 142: 路径 (8, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ142 : Fin 2 → Fin 1
s₄₁ₗ142 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 143: 路径 (8, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ143 : Fin 2 → Fin 1
s₄₁ₗ143 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 144: 路径 (8, 6), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ144 : Fin 1 → Fin 3 → Trit
A₄₁ₗ144 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ144 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ144 c k) ⊗ (ω₄₁ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ144 fzero fzero = refl
orth₄₁ₗ144 fzero (fsuc fzero) = refl
hyp₄₁ₗ144 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ144 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ144 = line-bound≡ B₄₁ A₄₁ₗ144 9 refl

--   叶 145: 路径 (8, 7, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ145 : Fin 2 → Fin 1
s₄₁ₗ145 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 146: 路径 (8, 7, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ146 : Fin 2 → Fin 1
s₄₁ₗ146 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 147: 路径 (8, 7, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ147 : Fin 2 → Fin 1
s₄₁ₗ147 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 148: 路径 (8, 7, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ148 : Fin 2 → Fin 1
s₄₁ₗ148 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 149: 路径 (8, 7, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ149 : Fin 2 → Fin 1
s₄₁ₗ149 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 150: 路径 (8, 7, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ150 : Fin 2 → Fin 1
s₄₁ₗ150 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 151: 路径 (8, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ151 : Fin 2 → Fin 1
s₄₁ₗ151 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 152: 路径 (8, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ152 : Fin 1 → Fin 1
s₄₁ₗ152 = (λ { fzero → fzero })

--   叶 153: 路径 (8, 7, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ153 : Fin 2 → Fin 1
s₄₁ₗ153 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 154: 路径 (8, 7, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ154 : Fin 2 → Fin 1
s₄₁ₗ154 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 155: 路径 (8, 7, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ155 : Fin 2 → Fin 1
s₄₁ₗ155 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 156: 路径 (8, 7, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ156 : Fin 2 → Fin 1
s₄₁ₗ156 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 157: 路径 (8, 7, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ157 : Fin 2 → Fin 1
s₄₁ₗ157 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 158: 路径 (8, 7, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ158 : Fin 2 → Fin 1
s₄₁ₗ158 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 159: 路径 (8, 7, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ159 : Fin 2 → Fin 1
s₄₁ₗ159 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 160: 路径 (8, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ160 : Fin 1 → Fin 1
s₄₁ₗ160 = (λ { fzero → fzero })

--   叶 161: 路径 (8, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ161 : Fin 2 → Fin 1
s₄₁ₗ161 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 162: 路径 (8, 7, 5), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ162 : Fin 1 → Fin 3 → Trit
A₄₁ₗ162 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ162 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ162 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ162 fzero fzero = refl
orth₄₁ₗ162 fzero (fsuc fzero) = refl
hyp₄₁ₗ162 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ162 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ162 = line-bound≡ B₄₁ A₄₁ₗ162 9 refl

--   叶 163: 路径 (8, 7, 6), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ163 : Fin 1 → Fin 3 → Trit
A₄₁ₗ163 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ163 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ163 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ163 fzero fzero = refl
orth₄₁ₗ163 fzero (fsuc fzero) = refl
hyp₄₁ₗ163 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ163 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ163 = line-bound≡ B₄₁ A₄₁ₗ163 9 refl

--   叶 164: 路径 (8, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ164 : Fin 2 → Fin 1
s₄₁ₗ164 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 165: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ165 : Fin 2 → Fin 1
s₄₁ₗ165 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 166: 路径 (9, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ166 : Fin 2 → Fin 1
s₄₁ₗ166 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 167: 路径 (9, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ167 : Fin 2 → Fin 1
s₄₁ₗ167 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 168: 路径 (9, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ168 : Fin 2 → Fin 1
s₄₁ₗ168 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 169: 路径 (9, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ169 : Fin 2 → Fin 1
s₄₁ₗ169 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 170: 路径 (9, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ170 : Fin 2 → Fin 1
s₄₁ₗ170 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 171: 路径 (9, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ171 : Fin 2 → Fin 1
s₄₁ₗ171 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 172: 路径 (9, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ172 : Fin 2 → Fin 1
s₄₁ₗ172 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 173: 路径 (9, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ173 : Fin 1 → Fin 1
s₄₁ₗ173 = (λ { fzero → fzero })

--   叶 174: 路径 (9, 4), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ174 : Fin 1 → Fin 3 → Trit
A₄₁ₗ174 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ174 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ174 c k) ⊗ (ω₄₁ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ174 fzero fzero = refl
orth₄₁ₗ174 fzero (fsuc fzero) = refl
hyp₄₁ₗ174 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ174 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ174 = line-bound≡ B₄₁ A₄₁ₗ174 9 refl

--   叶 175: 路径 (9, 5, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ175 : Fin 2 → Fin 1
s₄₁ₗ175 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 176: 路径 (9, 5, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ176 : Fin 2 → Fin 1
s₄₁ₗ176 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 177: 路径 (9, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ177 : Fin 2 → Fin 1
s₄₁ₗ177 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 178: 路径 (9, 5, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ178 : Fin 2 → Fin 1
s₄₁ₗ178 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 179: 路径 (9, 5, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ179 : Fin 2 → Fin 1
s₄₁ₗ179 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 180: 路径 (9, 5, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ180 : Fin 2 → Fin 1
s₄₁ₗ180 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 181: 路径 (9, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ181 : Fin 2 → Fin 1
s₄₁ₗ181 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 182: 路径 (9, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ182 : Fin 1 → Fin 1
s₄₁ₗ182 = (λ { fzero → fzero })

--   叶 183: 路径 (9, 5, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ183 : Fin 1 → Fin 3 → Trit
A₄₁ₗ183 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ183 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ183 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ183 fzero fzero = refl
orth₄₁ₗ183 fzero (fsuc fzero) = refl
hyp₄₁ₗ183 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ183 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ183 = line-bound≡ B₄₁ A₄₁ₗ183 9 refl

--   叶 184: 路径 (9, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ184 : Fin 2 → Fin 1
s₄₁ₗ184 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 185: 路径 (9, 6, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ185 : Fin 2 → Fin 1
s₄₁ₗ185 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 186: 路径 (9, 6, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ186 : Fin 2 → Fin 1
s₄₁ₗ186 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 187: 路径 (9, 6, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ187 : Fin 2 → Fin 1
s₄₁ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 188: 路径 (9, 6, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ188 : Fin 2 → Fin 1
s₄₁ₗ188 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 189: 路径 (9, 6, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ189 : Fin 2 → Fin 1
s₄₁ₗ189 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 190: 路径 (9, 6, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ190 : Fin 2 → Fin 1
s₄₁ₗ190 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 191: 路径 (9, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ191 : Fin 2 → Fin 1
s₄₁ₗ191 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 192: 路径 (9, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ192 : Fin 1 → Fin 1
s₄₁ₗ192 = (λ { fzero → fzero })

--   叶 193: 路径 (9, 6, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ193 : Fin 1 → Fin 3 → Trit
A₄₁ₗ193 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ193 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ193 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ193 fzero fzero = refl
orth₄₁ₗ193 fzero (fsuc fzero) = refl
hyp₄₁ₗ193 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ193 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ193 = line-bound≡ B₄₁ A₄₁ₗ193 9 refl

--   叶 194: 路径 (9, 6, 5, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ194 : Fin 2 → Fin 1
s₄₁ₗ194 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 195: 路径 (9, 6, 5, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ195 : Fin 2 → Fin 1
s₄₁ₗ195 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 196: 路径 (9, 6, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ196 : Fin 2 → Fin 1
s₄₁ₗ196 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 197: 路径 (9, 6, 5, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ197 : Fin 2 → Fin 1
s₄₁ₗ197 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 198: 路径 (9, 6, 5, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ198 : Fin 2 → Fin 1
s₄₁ₗ198 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 199: 路径 (9, 6, 5, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ199 : Fin 2 → Fin 1
s₄₁ₗ199 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 200: 路径 (9, 6, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ200 : Fin 2 → Fin 1
s₄₁ₗ200 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 201: 路径 (9, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ201 : Fin 1 → Fin 1
s₄₁ₗ201 = (λ { fzero → fzero })

--   叶 202: 路径 (9, 6, 5, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ202 : Fin 1 → Fin 3 → Trit
A₄₁ₗ202 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ202 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ202 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ202 fzero fzero = refl
orth₄₁ₗ202 fzero (fsuc fzero) = refl
hyp₄₁ₗ202 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ202 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ202 = line-bound≡ B₄₁ A₄₁ₗ202 9 refl

--   叶 203: 路径 (9, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ203 : Fin 2 → Fin 1
s₄₁ₗ203 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 204: 路径 (9, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ204 : Fin 2 → Fin 1
s₄₁ₗ204 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 205: 路径 (9, 7, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ205 : Fin 2 → Fin 1
s₄₁ₗ205 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 206: 路径 (9, 7, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ206 : Fin 2 → Fin 1
s₄₁ₗ206 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 207: 路径 (9, 7, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ207 : Fin 2 → Fin 1
s₄₁ₗ207 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 208: 路径 (9, 7, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ208 : Fin 2 → Fin 1
s₄₁ₗ208 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 209: 路径 (9, 7, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ209 : Fin 2 → Fin 1
s₄₁ₗ209 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 210: 路径 (9, 7, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ210 : Fin 2 → Fin 1
s₄₁ₗ210 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 211: 路径 (9, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ211 : Fin 2 → Fin 1
s₄₁ₗ211 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 212: 路径 (9, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ212 : Fin 1 → Fin 1
s₄₁ₗ212 = (λ { fzero → fzero })

--   叶 213: 路径 (9, 7, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ213 : Fin 1 → Fin 3 → Trit
A₄₁ₗ213 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ213 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ213 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ213 fzero fzero = refl
orth₄₁ₗ213 fzero (fsuc fzero) = refl
hyp₄₁ₗ213 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ213 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ213 = line-bound≡ B₄₁ A₄₁ₗ213 9 refl

--   叶 214: 路径 (9, 7, 5), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ214 : Fin 1 → Fin 3 → Trit
A₄₁ₗ214 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ214 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ214 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ214 fzero fzero = refl
orth₄₁ₗ214 fzero (fsuc fzero) = refl
hyp₄₁ₗ214 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ214 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ214 = line-bound≡ B₄₁ A₄₁ₗ214 9 refl

--   叶 215: 路径 (9, 7, 6, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ215 : Fin 2 → Fin 1
s₄₁ₗ215 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 216: 路径 (9, 7, 6, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ216 : Fin 2 → Fin 1
s₄₁ₗ216 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 217: 路径 (9, 7, 6, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ217 : Fin 2 → Fin 1
s₄₁ₗ217 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 218: 路径 (9, 7, 6, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ218 : Fin 2 → Fin 1
s₄₁ₗ218 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 219: 路径 (9, 7, 6, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ219 : Fin 2 → Fin 1
s₄₁ₗ219 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 220: 路径 (9, 7, 6, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ220 : Fin 2 → Fin 1
s₄₁ₗ220 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 221: 路径 (9, 7, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ221 : Fin 2 → Fin 1
s₄₁ₗ221 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 222: 路径 (9, 7, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ222 : Fin 1 → Fin 1
s₄₁ₗ222 = (λ { fzero → fzero })

--   叶 223: 路径 (9, 7, 6, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ223 : Fin 1 → Fin 3 → Trit
A₄₁ₗ223 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ223 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ223 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ223 fzero fzero = refl
orth₄₁ₗ223 fzero (fsuc fzero) = refl
hyp₄₁ₗ223 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ223 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ223 = line-bound≡ B₄₁ A₄₁ₗ223 9 refl

--   叶 224: 路径 (9, 7, 6, 5), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ224 : Fin 1 → Fin 3 → Trit
A₄₁ₗ224 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ224 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ224 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ224 fzero fzero = refl
orth₄₁ₗ224 fzero (fsuc fzero) = refl
hyp₄₁ₗ224 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ224 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ224 = line-bound≡ B₄₁ A₄₁ₗ224 9 refl

--   叶 225: 路径 (9, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ225 : Fin 2 → Fin 1
s₄₁ₗ225 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 226: 路径 (9, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ226 : Fin 2 → Fin 1
s₄₁ₗ226 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 227: 路径 (9, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ227 : Fin 2 → Fin 1
s₄₁ₗ227 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 228: 路径 (9, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ228 : Fin 2 → Fin 1
s₄₁ₗ228 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 229: 路径 (9, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ229 : Fin 2 → Fin 1
s₄₁ₗ229 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 230: 路径 (9, 8, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ230 : Fin 2 → Fin 1
s₄₁ₗ230 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 231: 路径 (9, 8, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ231 : Fin 2 → Fin 1
s₄₁ₗ231 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 232: 路径 (9, 8, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ232 : Fin 2 → Fin 1
s₄₁ₗ232 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 233: 路径 (9, 8, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ233 : Fin 2 → Fin 1
s₄₁ₗ233 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 234: 路径 (9, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ234 : Fin 1 → Fin 1
s₄₁ₗ234 = (λ { fzero → fzero })

--   叶 235: 路径 (9, 8, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ235 : Fin 1 → Fin 3 → Trit
A₄₁ₗ235 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ235 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ235 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ235 fzero fzero = refl
orth₄₁ₗ235 fzero (fsuc fzero) = refl
hyp₄₁ₗ235 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ235 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ235 = line-bound≡ B₄₁ A₄₁ₗ235 9 refl

--   叶 236: 路径 (9, 8, 5, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ236 : Fin 2 → Fin 1
s₄₁ₗ236 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 237: 路径 (9, 8, 5, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ237 : Fin 2 → Fin 1
s₄₁ₗ237 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 238: 路径 (9, 8, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ238 : Fin 2 → Fin 1
s₄₁ₗ238 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 239: 路径 (9, 8, 5, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ239 : Fin 2 → Fin 1
s₄₁ₗ239 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 240: 路径 (9, 8, 5, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ240 : Fin 2 → Fin 1
s₄₁ₗ240 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 241: 路径 (9, 8, 5, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ241 : Fin 2 → Fin 1
s₄₁ₗ241 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 242: 路径 (9, 8, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ242 : Fin 2 → Fin 1
s₄₁ₗ242 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 243: 路径 (9, 8, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ243 : Fin 1 → Fin 1
s₄₁ₗ243 = (λ { fzero → fzero })

--   叶 244: 路径 (9, 8, 5, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ244 : Fin 1 → Fin 3 → Trit
A₄₁ₗ244 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ244 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ244 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ244 fzero fzero = refl
orth₄₁ₗ244 fzero (fsuc fzero) = refl
hyp₄₁ₗ244 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ244 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ244 = line-bound≡ B₄₁ A₄₁ₗ244 9 refl

--   叶 245: 路径 (9, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ245 : Fin 2 → Fin 1
s₄₁ₗ245 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 246: 路径 (9, 8, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ246 : Fin 1 → Fin 3 → Trit
A₄₁ₗ246 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ246 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ246 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ246 fzero fzero = refl
orth₄₁ₗ246 fzero (fsuc fzero) = refl
hyp₄₁ₗ246 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ246 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ246 = line-bound≡ B₄₁ A₄₁ₗ246 9 refl

--   叶 247: 路径 (9, 8, 7, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ247 : Fin 2 → Fin 1
s₄₁ₗ247 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 248: 路径 (9, 8, 7, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ248 : Fin 2 → Fin 1
s₄₁ₗ248 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 249: 路径 (9, 8, 7, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ249 : Fin 2 → Fin 1
s₄₁ₗ249 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 250: 路径 (9, 8, 7, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ250 : Fin 2 → Fin 1
s₄₁ₗ250 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 251: 路径 (9, 8, 7, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ251 : Fin 2 → Fin 1
s₄₁ₗ251 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 252: 路径 (9, 8, 7, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ252 : Fin 2 → Fin 1
s₄₁ₗ252 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 253: 路径 (9, 8, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ253 : Fin 2 → Fin 1
s₄₁ₗ253 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 254: 路径 (9, 8, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ254 : Fin 1 → Fin 1
s₄₁ₗ254 = (λ { fzero → fzero })

--   叶 255: 路径 (9, 8, 7, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ255 : Fin 1 → Fin 3 → Trit
A₄₁ₗ255 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ255 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ255 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ255 fzero fzero = refl
orth₄₁ₗ255 fzero (fsuc fzero) = refl
hyp₄₁ₗ255 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ255 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ255 = line-bound≡ B₄₁ A₄₁ₗ255 9 refl

--   叶 256: 路径 (9, 8, 7, 5), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ256 : Fin 1 → Fin 3 → Trit
A₄₁ₗ256 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ256 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ256 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ256 fzero fzero = refl
orth₄₁ₗ256 fzero (fsuc fzero) = refl
hyp₄₁ₗ256 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ256 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ256 = line-bound≡ B₄₁ A₄₁ₗ256 9 refl

--   叶 257: 路径 (9, 8, 7, 6), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ257 : Fin 1 → Fin 3 → Trit
A₄₁ₗ257 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ257 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ257 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ257 fzero fzero = refl
orth₄₁ₗ257 fzero (fsuc fzero) = refl
hyp₄₁ₗ257 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ257 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ257 = line-bound≡ B₄₁ A₄₁ₗ257 9 refl

--   叶 258: 路径 (9, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ258 : Fin 2 → Fin 1
s₄₁ₗ258 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 259: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ259 : Fin 2 → Fin 1
s₄₁ₗ259 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 260: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₁ₗ260 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₁ₚ9 c k) ⊗ (ω₄₁ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ260 fzero fzero = refl
orth₄₁ₗ260 fzero (fsuc fzero) = refl
orth₄₁ₗ260 (fsuc fzero) fzero = refl
orth₄₁ₗ260 (fsuc fzero) (fsuc fzero) = refl

--   叶 261: 路径 (10, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ261 : Fin 2 → Fin 1
s₄₁ₗ261 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 262: 路径 (10, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ262 : Fin 2 → Fin 1
s₄₁ₗ262 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 263: 路径 (10, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ263 : Fin 2 → Fin 1
s₄₁ₗ263 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 264: 路径 (10, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ264 : Fin 2 → Fin 1
s₄₁ₗ264 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 265: 路径 (10, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ265 : Fin 2 → Fin 1
s₄₁ₗ265 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 266: 路径 (10, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ266 : Fin 2 → Fin 1
s₄₁ₗ266 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 267: 路径 (10, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ267 : Fin 2 → Fin 1
s₄₁ₗ267 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 268: 路径 (10, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ268 : Fin 1 → Fin 1
s₄₁ₗ268 = (λ { fzero → fzero })

--   叶 269: 路径 (10, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ269 : Fin 2 → Fin 1
s₄₁ₗ269 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 270: 路径 (10, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ270 : Fin 2 → Fin 1
s₄₁ₗ270 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 271: 路径 (10, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ271 : Fin 2 → Fin 1
s₄₁ₗ271 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 272: 路径 (10, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ272 : Fin 2 → Fin 1
s₄₁ₗ272 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 273: 路径 (10, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ273 : Fin 2 → Fin 1
s₄₁ₗ273 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 274: 路径 (10, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ274 : Fin 2 → Fin 1
s₄₁ₗ274 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 275: 路径 (10, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ275 : Fin 2 → Fin 1
s₄₁ₗ275 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 276: 路径 (10, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ276 : Fin 1 → Fin 1
s₄₁ₗ276 = (λ { fzero → fzero })

--   叶 277: 路径 (10, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ277 : Fin 2 → Fin 1
s₄₁ₗ277 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 278: 路径 (10, 5, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ278 : Fin 2 → Fin 1
s₄₁ₗ278 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 279: 路径 (10, 5, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ279 : Fin 2 → Fin 1
s₄₁ₗ279 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 280: 路径 (10, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ280 : Fin 2 → Fin 1
s₄₁ₗ280 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 281: 路径 (10, 5, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ281 : Fin 2 → Fin 1
s₄₁ₗ281 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 282: 路径 (10, 5, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ282 : Fin 2 → Fin 1
s₄₁ₗ282 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 283: 路径 (10, 5, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ283 : Fin 2 → Fin 1
s₄₁ₗ283 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 284: 路径 (10, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ284 : Fin 2 → Fin 1
s₄₁ₗ284 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 285: 路径 (10, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ285 : Fin 1 → Fin 1
s₄₁ₗ285 = (λ { fzero → fzero })

--   叶 286: 路径 (10, 5, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ286 : Fin 2 → Fin 1
s₄₁ₗ286 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 287: 路径 (10, 5, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ287 : Fin 2 → Fin 1
s₄₁ₗ287 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 288: 路径 (10, 5, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ288 : Fin 2 → Fin 1
s₄₁ₗ288 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 289: 路径 (10, 5, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ289 : Fin 2 → Fin 1
s₄₁ₗ289 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 290: 路径 (10, 5, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ290 : Fin 2 → Fin 1
s₄₁ₗ290 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 291: 路径 (10, 5, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ291 : Fin 2 → Fin 1
s₄₁ₗ291 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 292: 路径 (10, 5, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ292 : Fin 2 → Fin 1
s₄₁ₗ292 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 293: 路径 (10, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ293 : Fin 1 → Fin 1
s₄₁ₗ293 = (λ { fzero → fzero })

--   叶 294: 路径 (10, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ294 : Fin 2 → Fin 1
s₄₁ₗ294 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 295: 路径 (10, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ295 : Fin 2 → Fin 1
s₄₁ₗ295 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 296: 路径 (10, 6), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ296 : Fin 1 → Fin 3 → Trit
A₄₁ₗ296 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ296 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ296 c k) ⊗ (ω₄₁ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ296 fzero fzero = refl
orth₄₁ₗ296 fzero (fsuc fzero) = refl
hyp₄₁ₗ296 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ296 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ296 = line-bound≡ B₄₁ A₄₁ₗ296 9 refl

--   叶 297: 路径 (10, 7, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ297 : Fin 2 → Fin 1
s₄₁ₗ297 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 298: 路径 (10, 7, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ298 : Fin 2 → Fin 1
s₄₁ₗ298 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 299: 路径 (10, 7, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ299 : Fin 2 → Fin 1
s₄₁ₗ299 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 300: 路径 (10, 7, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ300 : Fin 2 → Fin 1
s₄₁ₗ300 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 301: 路径 (10, 7, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ301 : Fin 2 → Fin 1
s₄₁ₗ301 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 302: 路径 (10, 7, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ302 : Fin 2 → Fin 1
s₄₁ₗ302 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 303: 路径 (10, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ303 : Fin 2 → Fin 1
s₄₁ₗ303 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 304: 路径 (10, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ304 : Fin 1 → Fin 1
s₄₁ₗ304 = (λ { fzero → fzero })

--   叶 305: 路径 (10, 7, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ305 : Fin 2 → Fin 1
s₄₁ₗ305 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 306: 路径 (10, 7, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ306 : Fin 2 → Fin 1
s₄₁ₗ306 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 307: 路径 (10, 7, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ307 : Fin 2 → Fin 1
s₄₁ₗ307 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 308: 路径 (10, 7, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ308 : Fin 2 → Fin 1
s₄₁ₗ308 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 309: 路径 (10, 7, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ309 : Fin 2 → Fin 1
s₄₁ₗ309 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 310: 路径 (10, 7, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ310 : Fin 2 → Fin 1
s₄₁ₗ310 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 311: 路径 (10, 7, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ311 : Fin 2 → Fin 1
s₄₁ₗ311 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 312: 路径 (10, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ312 : Fin 1 → Fin 1
s₄₁ₗ312 = (λ { fzero → fzero })

--   叶 313: 路径 (10, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ313 : Fin 2 → Fin 1
s₄₁ₗ313 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 314: 路径 (10, 7, 5), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ314 : Fin 1 → Fin 3 → Trit
A₄₁ₗ314 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ314 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ314 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ314 fzero fzero = refl
orth₄₁ₗ314 fzero (fsuc fzero) = refl
hyp₄₁ₗ314 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ314 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ314 = line-bound≡ B₄₁ A₄₁ₗ314 9 refl

--   叶 315: 路径 (10, 7, 6), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ315 : Fin 1 → Fin 3 → Trit
A₄₁ₗ315 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ315 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ315 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ315 fzero fzero = refl
orth₄₁ₗ315 fzero (fsuc fzero) = refl
hyp₄₁ₗ315 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ315 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ315 = line-bound≡ B₄₁ A₄₁ₗ315 9 refl

--   叶 316: 路径 (10, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ316 : Fin 2 → Fin 1
s₄₁ₗ316 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 317: 路径 (10, 8), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ317 : Fin 1 → Fin 3 → Trit
A₄₁ₗ317 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ317 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ317 c k) ⊗ (ω₄₁ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ317 fzero fzero = refl
orth₄₁ₗ317 fzero (fsuc fzero) = refl
hyp₄₁ₗ317 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ317 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ317 = line-bound≡ B₄₁ A₄₁ₗ317 9 refl

--   叶 318: 路径 (10, 9, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ318 : Fin 2 → Fin 1
s₄₁ₗ318 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 319: 路径 (10, 9, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ319 : Fin 2 → Fin 1
s₄₁ₗ319 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 320: 路径 (10, 9, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ320 : Fin 2 → Fin 1
s₄₁ₗ320 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 321: 路径 (10, 9, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ321 : Fin 2 → Fin 1
s₄₁ₗ321 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 322: 路径 (10, 9, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ322 : Fin 2 → Fin 1
s₄₁ₗ322 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 323: 路径 (10, 9, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ323 : Fin 2 → Fin 1
s₄₁ₗ323 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 324: 路径 (10, 9, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ324 : Fin 2 → Fin 1
s₄₁ₗ324 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 325: 路径 (10, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ325 : Fin 1 → Fin 1
s₄₁ₗ325 = (λ { fzero → fzero })

--   叶 326: 路径 (10, 9, 4), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ326 : Fin 1 → Fin 3 → Trit
A₄₁ₗ326 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ326 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ326 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ326 fzero fzero = refl
orth₄₁ₗ326 fzero (fsuc fzero) = refl
hyp₄₁ₗ326 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ326 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ326 = line-bound≡ B₄₁ A₄₁ₗ326 9 refl

--   叶 327: 路径 (10, 9, 5, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ327 : Fin 2 → Fin 1
s₄₁ₗ327 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 328: 路径 (10, 9, 5, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ328 : Fin 2 → Fin 1
s₄₁ₗ328 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 329: 路径 (10, 9, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ329 : Fin 2 → Fin 1
s₄₁ₗ329 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 330: 路径 (10, 9, 5, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ330 : Fin 2 → Fin 1
s₄₁ₗ330 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 331: 路径 (10, 9, 5, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ331 : Fin 2 → Fin 1
s₄₁ₗ331 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 332: 路径 (10, 9, 5, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ332 : Fin 2 → Fin 1
s₄₁ₗ332 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 333: 路径 (10, 9, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ333 : Fin 2 → Fin 1
s₄₁ₗ333 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 334: 路径 (10, 9, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ334 : Fin 1 → Fin 1
s₄₁ₗ334 = (λ { fzero → fzero })

--   叶 335: 路径 (10, 9, 5, 4), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ335 : Fin 1 → Fin 3 → Trit
A₄₁ₗ335 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ335 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ335 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ335 fzero fzero = refl
orth₄₁ₗ335 fzero (fsuc fzero) = refl
hyp₄₁ₗ335 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ335 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ335 = line-bound≡ B₄₁ A₄₁ₗ335 9 refl

--   叶 336: 路径 (10, 9, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ336 : Fin 2 → Fin 1
s₄₁ₗ336 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 337: 路径 (10, 9, 6), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ337 : Fin 1 → Fin 3 → Trit
A₄₁ₗ337 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ337 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ337 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ337 fzero fzero = refl
orth₄₁ₗ337 fzero (fsuc fzero) = refl
hyp₄₁ₗ337 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ337 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ337 = line-bound≡ B₄₁ A₄₁ₗ337 9 refl

--   叶 338: 路径 (10, 9, 7, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ338 : Fin 2 → Fin 1
s₄₁ₗ338 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 339: 路径 (10, 9, 7, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ339 : Fin 2 → Fin 1
s₄₁ₗ339 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 340: 路径 (10, 9, 7, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ340 : Fin 2 → Fin 1
s₄₁ₗ340 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 341: 路径 (10, 9, 7, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ341 : Fin 2 → Fin 1
s₄₁ₗ341 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 342: 路径 (10, 9, 7, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ342 : Fin 2 → Fin 1
s₄₁ₗ342 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 343: 路径 (10, 9, 7, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ343 : Fin 2 → Fin 1
s₄₁ₗ343 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 344: 路径 (10, 9, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ344 : Fin 2 → Fin 1
s₄₁ₗ344 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 345: 路径 (10, 9, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ345 : Fin 1 → Fin 1
s₄₁ₗ345 = (λ { fzero → fzero })

--   叶 346: 路径 (10, 9, 7, 4), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ346 : Fin 1 → Fin 3 → Trit
A₄₁ₗ346 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ346 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ346 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ346 fzero fzero = refl
orth₄₁ₗ346 fzero (fsuc fzero) = refl
hyp₄₁ₗ346 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ346 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ346 = line-bound≡ B₄₁ A₄₁ₗ346 9 refl

--   叶 347: 路径 (10, 9, 7, 5), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ347 : Fin 1 → Fin 3 → Trit
A₄₁ₗ347 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ347 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ347 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ347 fzero fzero = refl
orth₄₁ₗ347 fzero (fsuc fzero) = refl
hyp₄₁ₗ347 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ347 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ347 = line-bound≡ B₄₁ A₄₁ₗ347 9 refl

--   叶 348: 路径 (10, 9, 7, 6), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ348 : Fin 1 → Fin 3 → Trit
A₄₁ₗ348 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ348 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ348 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ348 fzero fzero = refl
orth₄₁ₗ348 fzero (fsuc fzero) = refl
hyp₄₁ₗ348 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ348 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ348 = line-bound≡ B₄₁ A₄₁ₗ348 9 refl

--   叶 349: 路径 (10, 9, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ349 : Fin 2 → Fin 1
s₄₁ₗ349 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 350: 路径 (10, 9, 8), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ350 : Fin 1 → Fin 3 → Trit
A₄₁ₗ350 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ350 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ350 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ350 fzero fzero = refl
orth₄₁ₗ350 fzero (fsuc fzero) = refl
hyp₄₁ₗ350 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ350 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ350 = line-bound≡ B₄₁ A₄₁ₗ350 9 refl

--   叶 351: 路径 (10, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₁ₗ351 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₁ₚ9 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ351 fzero fzero = refl
orth₄₁ₗ351 fzero (fsuc fzero) = refl
orth₄₁ₗ351 (fsuc fzero) fzero = refl
orth₄₁ₗ351 (fsuc fzero) (fsuc fzero) = refl

--   叶 352: 路径 (10, 10), 选格 [0, 1], 平面, 块 10; 证书: 轨道 15（flatten, 9）
orth₄₁ₗ352 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₁ₚ10 c k) ⊗ (ω₄₁ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ352 fzero fzero = refl
orth₄₁ₗ352 fzero (fsuc fzero) = refl
orth₄₁ₗ352 (fsuc fzero) fzero = refl
orth₄₁ₗ352 (fsuc fzero) (fsuc fzero) = refl

--   叶 353: 路径 (11, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ353 : Fin 2 → Fin 1
s₄₁ₗ353 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 354: 路径 (11, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ354 : Fin 2 → Fin 1
s₄₁ₗ354 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 355: 路径 (11, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ355 : Fin 2 → Fin 1
s₄₁ₗ355 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 356: 路径 (11, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ356 : Fin 2 → Fin 1
s₄₁ₗ356 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 357: 路径 (11, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ357 : Fin 2 → Fin 1
s₄₁ₗ357 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 358: 路径 (11, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ358 : Fin 2 → Fin 1
s₄₁ₗ358 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 359: 路径 (11, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ359 : Fin 2 → Fin 1
s₄₁ₗ359 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 360: 路径 (11, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ360 : Fin 1 → Fin 1
s₄₁ₗ360 = (λ { fzero → fzero })

--   叶 361: 路径 (11, 4), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ361 : Fin 1 → Fin 3 → Trit
A₄₁ₗ361 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ361 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ361 c k) ⊗ (ω₄₁ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ361 fzero fzero = refl
orth₄₁ₗ361 fzero (fsuc fzero) = refl
hyp₄₁ₗ361 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ361 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ361 = line-bound≡ B₄₁ A₄₁ₗ361 9 refl

--   叶 362: 路径 (11, 5, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ362 : Fin 2 → Fin 1
s₄₁ₗ362 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 363: 路径 (11, 5, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ363 : Fin 2 → Fin 1
s₄₁ₗ363 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 364: 路径 (11, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ364 : Fin 2 → Fin 1
s₄₁ₗ364 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 365: 路径 (11, 5, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ365 : Fin 2 → Fin 1
s₄₁ₗ365 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 366: 路径 (11, 5, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ366 : Fin 2 → Fin 1
s₄₁ₗ366 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 367: 路径 (11, 5, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ367 : Fin 2 → Fin 1
s₄₁ₗ367 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 368: 路径 (11, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ368 : Fin 2 → Fin 1
s₄₁ₗ368 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 369: 路径 (11, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ369 : Fin 1 → Fin 1
s₄₁ₗ369 = (λ { fzero → fzero })

--   叶 370: 路径 (11, 5, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ370 : Fin 1 → Fin 3 → Trit
A₄₁ₗ370 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ370 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ370 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ370 fzero fzero = refl
orth₄₁ₗ370 fzero (fsuc fzero) = refl
hyp₄₁ₗ370 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ370 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ370 = line-bound≡ B₄₁ A₄₁ₗ370 9 refl

--   叶 371: 路径 (11, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ371 : Fin 2 → Fin 1
s₄₁ₗ371 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 372: 路径 (11, 6, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ372 : Fin 2 → Fin 1
s₄₁ₗ372 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 373: 路径 (11, 6, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ373 : Fin 2 → Fin 1
s₄₁ₗ373 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 374: 路径 (11, 6, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ374 : Fin 2 → Fin 1
s₄₁ₗ374 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 375: 路径 (11, 6, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ375 : Fin 2 → Fin 1
s₄₁ₗ375 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 376: 路径 (11, 6, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ376 : Fin 2 → Fin 1
s₄₁ₗ376 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 377: 路径 (11, 6, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ377 : Fin 2 → Fin 1
s₄₁ₗ377 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 378: 路径 (11, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ378 : Fin 2 → Fin 1
s₄₁ₗ378 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 379: 路径 (11, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ379 : Fin 1 → Fin 1
s₄₁ₗ379 = (λ { fzero → fzero })

--   叶 380: 路径 (11, 6, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ380 : Fin 1 → Fin 3 → Trit
A₄₁ₗ380 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ380 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ380 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ380 fzero fzero = refl
orth₄₁ₗ380 fzero (fsuc fzero) = refl
hyp₄₁ₗ380 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ380 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ380 = line-bound≡ B₄₁ A₄₁ₗ380 9 refl

--   叶 381: 路径 (11, 6, 5, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ381 : Fin 2 → Fin 1
s₄₁ₗ381 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 382: 路径 (11, 6, 5, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ382 : Fin 2 → Fin 1
s₄₁ₗ382 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 383: 路径 (11, 6, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ383 : Fin 2 → Fin 1
s₄₁ₗ383 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 384: 路径 (11, 6, 5, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ384 : Fin 2 → Fin 1
s₄₁ₗ384 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 385: 路径 (11, 6, 5, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ385 : Fin 2 → Fin 1
s₄₁ₗ385 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 386: 路径 (11, 6, 5, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ386 : Fin 2 → Fin 1
s₄₁ₗ386 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 387: 路径 (11, 6, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ387 : Fin 2 → Fin 1
s₄₁ₗ387 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 388: 路径 (11, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ388 : Fin 1 → Fin 1
s₄₁ₗ388 = (λ { fzero → fzero })

--   叶 389: 路径 (11, 6, 5, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ389 : Fin 1 → Fin 3 → Trit
A₄₁ₗ389 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ389 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ389 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ389 fzero fzero = refl
orth₄₁ₗ389 fzero (fsuc fzero) = refl
hyp₄₁ₗ389 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ389 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ389 = line-bound≡ B₄₁ A₄₁ₗ389 9 refl

--   叶 390: 路径 (11, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ390 : Fin 2 → Fin 1
s₄₁ₗ390 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 391: 路径 (11, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ391 : Fin 2 → Fin 1
s₄₁ₗ391 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 392: 路径 (11, 7, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ392 : Fin 2 → Fin 1
s₄₁ₗ392 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 393: 路径 (11, 7, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ393 : Fin 2 → Fin 1
s₄₁ₗ393 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 394: 路径 (11, 7, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ394 : Fin 2 → Fin 1
s₄₁ₗ394 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 395: 路径 (11, 7, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ395 : Fin 2 → Fin 1
s₄₁ₗ395 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 396: 路径 (11, 7, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ396 : Fin 2 → Fin 1
s₄₁ₗ396 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 397: 路径 (11, 7, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ397 : Fin 2 → Fin 1
s₄₁ₗ397 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 398: 路径 (11, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ398 : Fin 2 → Fin 1
s₄₁ₗ398 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 399: 路径 (11, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ399 : Fin 1 → Fin 1
s₄₁ₗ399 = (λ { fzero → fzero })

--   叶 400: 路径 (11, 7, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ400 : Fin 1 → Fin 3 → Trit
A₄₁ₗ400 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ400 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ400 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ400 fzero fzero = refl
orth₄₁ₗ400 fzero (fsuc fzero) = refl
hyp₄₁ₗ400 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ400 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ400 = line-bound≡ B₄₁ A₄₁ₗ400 9 refl

--   叶 401: 路径 (11, 7, 5), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ401 : Fin 1 → Fin 3 → Trit
A₄₁ₗ401 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ401 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ401 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ401 fzero fzero = refl
orth₄₁ₗ401 fzero (fsuc fzero) = refl
hyp₄₁ₗ401 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ401 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ401 = line-bound≡ B₄₁ A₄₁ₗ401 9 refl

--   叶 402: 路径 (11, 7, 6, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ402 : Fin 2 → Fin 1
s₄₁ₗ402 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 403: 路径 (11, 7, 6, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ403 : Fin 2 → Fin 1
s₄₁ₗ403 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 404: 路径 (11, 7, 6, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ404 : Fin 2 → Fin 1
s₄₁ₗ404 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 405: 路径 (11, 7, 6, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ405 : Fin 2 → Fin 1
s₄₁ₗ405 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 406: 路径 (11, 7, 6, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ406 : Fin 2 → Fin 1
s₄₁ₗ406 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 407: 路径 (11, 7, 6, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ407 : Fin 2 → Fin 1
s₄₁ₗ407 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 408: 路径 (11, 7, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ408 : Fin 2 → Fin 1
s₄₁ₗ408 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 409: 路径 (11, 7, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ409 : Fin 1 → Fin 1
s₄₁ₗ409 = (λ { fzero → fzero })

--   叶 410: 路径 (11, 7, 6, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ410 : Fin 1 → Fin 3 → Trit
A₄₁ₗ410 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ410 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ410 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ410 fzero fzero = refl
orth₄₁ₗ410 fzero (fsuc fzero) = refl
hyp₄₁ₗ410 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ410 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ410 = line-bound≡ B₄₁ A₄₁ₗ410 9 refl

--   叶 411: 路径 (11, 7, 6, 5), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ411 : Fin 1 → Fin 3 → Trit
A₄₁ₗ411 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ411 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ411 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ411 fzero fzero = refl
orth₄₁ₗ411 fzero (fsuc fzero) = refl
hyp₄₁ₗ411 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ411 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ411 = line-bound≡ B₄₁ A₄₁ₗ411 9 refl

--   叶 412: 路径 (11, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ412 : Fin 2 → Fin 1
s₄₁ₗ412 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 413: 路径 (11, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ413 : Fin 2 → Fin 1
s₄₁ₗ413 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 414: 路径 (11, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ414 : Fin 2 → Fin 1
s₄₁ₗ414 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 415: 路径 (11, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ415 : Fin 2 → Fin 1
s₄₁ₗ415 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 416: 路径 (11, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ416 : Fin 2 → Fin 1
s₄₁ₗ416 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 417: 路径 (11, 8, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ417 : Fin 2 → Fin 1
s₄₁ₗ417 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 418: 路径 (11, 8, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ418 : Fin 2 → Fin 1
s₄₁ₗ418 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 419: 路径 (11, 8, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ419 : Fin 2 → Fin 1
s₄₁ₗ419 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 420: 路径 (11, 8, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ420 : Fin 2 → Fin 1
s₄₁ₗ420 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 421: 路径 (11, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ421 : Fin 1 → Fin 1
s₄₁ₗ421 = (λ { fzero → fzero })

--   叶 422: 路径 (11, 8, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ422 : Fin 1 → Fin 3 → Trit
A₄₁ₗ422 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ422 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ422 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ422 fzero fzero = refl
orth₄₁ₗ422 fzero (fsuc fzero) = refl
hyp₄₁ₗ422 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ422 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ422 = line-bound≡ B₄₁ A₄₁ₗ422 9 refl

--   叶 423: 路径 (11, 8, 5, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ423 : Fin 2 → Fin 1
s₄₁ₗ423 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 424: 路径 (11, 8, 5, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ424 : Fin 2 → Fin 1
s₄₁ₗ424 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 425: 路径 (11, 8, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ425 : Fin 2 → Fin 1
s₄₁ₗ425 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 426: 路径 (11, 8, 5, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ426 : Fin 2 → Fin 1
s₄₁ₗ426 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 427: 路径 (11, 8, 5, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ427 : Fin 2 → Fin 1
s₄₁ₗ427 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 428: 路径 (11, 8, 5, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ428 : Fin 2 → Fin 1
s₄₁ₗ428 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 429: 路径 (11, 8, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ429 : Fin 2 → Fin 1
s₄₁ₗ429 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 430: 路径 (11, 8, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ430 : Fin 1 → Fin 1
s₄₁ₗ430 = (λ { fzero → fzero })

--   叶 431: 路径 (11, 8, 5, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ431 : Fin 1 → Fin 3 → Trit
A₄₁ₗ431 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ431 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ431 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ431 fzero fzero = refl
orth₄₁ₗ431 fzero (fsuc fzero) = refl
hyp₄₁ₗ431 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ431 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ431 = line-bound≡ B₄₁ A₄₁ₗ431 9 refl

--   叶 432: 路径 (11, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ432 : Fin 2 → Fin 1
s₄₁ₗ432 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 433: 路径 (11, 8, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ433 : Fin 1 → Fin 3 → Trit
A₄₁ₗ433 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ433 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ433 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ433 fzero fzero = refl
orth₄₁ₗ433 fzero (fsuc fzero) = refl
hyp₄₁ₗ433 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ433 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ433 = line-bound≡ B₄₁ A₄₁ₗ433 9 refl

--   叶 434: 路径 (11, 8, 7, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ434 : Fin 2 → Fin 1
s₄₁ₗ434 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 435: 路径 (11, 8, 7, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ435 : Fin 2 → Fin 1
s₄₁ₗ435 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 436: 路径 (11, 8, 7, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ436 : Fin 2 → Fin 1
s₄₁ₗ436 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 437: 路径 (11, 8, 7, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ437 : Fin 2 → Fin 1
s₄₁ₗ437 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 438: 路径 (11, 8, 7, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ438 : Fin 2 → Fin 1
s₄₁ₗ438 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 439: 路径 (11, 8, 7, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ439 : Fin 2 → Fin 1
s₄₁ₗ439 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 440: 路径 (11, 8, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ440 : Fin 2 → Fin 1
s₄₁ₗ440 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 441: 路径 (11, 8, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ441 : Fin 1 → Fin 1
s₄₁ₗ441 = (λ { fzero → fzero })

--   叶 442: 路径 (11, 8, 7, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ442 : Fin 1 → Fin 3 → Trit
A₄₁ₗ442 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ442 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ442 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ442 fzero fzero = refl
orth₄₁ₗ442 fzero (fsuc fzero) = refl
hyp₄₁ₗ442 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ442 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ442 = line-bound≡ B₄₁ A₄₁ₗ442 9 refl

--   叶 443: 路径 (11, 8, 7, 5), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ443 : Fin 1 → Fin 3 → Trit
A₄₁ₗ443 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ443 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ443 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ443 fzero fzero = refl
orth₄₁ₗ443 fzero (fsuc fzero) = refl
hyp₄₁ₗ443 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ443 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ443 = line-bound≡ B₄₁ A₄₁ₗ443 9 refl

--   叶 444: 路径 (11, 8, 7, 6), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ444 : Fin 1 → Fin 3 → Trit
A₄₁ₗ444 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ444 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ444 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ444 fzero fzero = refl
orth₄₁ₗ444 fzero (fsuc fzero) = refl
hyp₄₁ₗ444 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ444 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ444 = line-bound≡ B₄₁ A₄₁ₗ444 9 refl

--   叶 445: 路径 (11, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ445 : Fin 2 → Fin 1
s₄₁ₗ445 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 446: 路径 (11, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ446 : Fin 2 → Fin 1
s₄₁ₗ446 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 447: 路径 (11, 9), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ447 : Fin 1 → Fin 3 → Trit
A₄₁ₗ447 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ447 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ447 c k) ⊗ (ω₄₁ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ447 fzero fzero = refl
orth₄₁ₗ447 fzero (fsuc fzero) = refl
hyp₄₁ₗ447 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ447 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ447 = line-bound≡ B₄₁ A₄₁ₗ447 9 refl

--   叶 448: 路径 (11, 10, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ448 : Fin 2 → Fin 1
s₄₁ₗ448 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 449: 路径 (11, 10, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ449 : Fin 2 → Fin 1
s₄₁ₗ449 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 450: 路径 (11, 10, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ450 : Fin 2 → Fin 1
s₄₁ₗ450 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 451: 路径 (11, 10, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ451 : Fin 2 → Fin 1
s₄₁ₗ451 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 452: 路径 (11, 10, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ452 : Fin 2 → Fin 1
s₄₁ₗ452 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 453: 路径 (11, 10, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ453 : Fin 2 → Fin 1
s₄₁ₗ453 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 454: 路径 (11, 10, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ454 : Fin 2 → Fin 1
s₄₁ₗ454 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 455: 路径 (11, 10, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ455 : Fin 1 → Fin 1
s₄₁ₗ455 = (λ { fzero → fzero })

--   叶 456: 路径 (11, 10, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ456 : Fin 1 → Fin 3 → Trit
A₄₁ₗ456 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ456 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ456 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ456 fzero fzero = refl
orth₄₁ₗ456 fzero (fsuc fzero) = refl
hyp₄₁ₗ456 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ456 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ456 = line-bound≡ B₄₁ A₄₁ₗ456 9 refl

--   叶 457: 路径 (11, 10, 5, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ457 : Fin 2 → Fin 1
s₄₁ₗ457 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 458: 路径 (11, 10, 5, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ458 : Fin 2 → Fin 1
s₄₁ₗ458 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 459: 路径 (11, 10, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ459 : Fin 2 → Fin 1
s₄₁ₗ459 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 460: 路径 (11, 10, 5, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ460 : Fin 2 → Fin 1
s₄₁ₗ460 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 461: 路径 (11, 10, 5, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ461 : Fin 2 → Fin 1
s₄₁ₗ461 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 462: 路径 (11, 10, 5, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ462 : Fin 2 → Fin 1
s₄₁ₗ462 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 463: 路径 (11, 10, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ463 : Fin 2 → Fin 1
s₄₁ₗ463 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 464: 路径 (11, 10, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ464 : Fin 1 → Fin 1
s₄₁ₗ464 = (λ { fzero → fzero })

--   叶 465: 路径 (11, 10, 5, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ465 : Fin 1 → Fin 3 → Trit
A₄₁ₗ465 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ465 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ465 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ465 fzero fzero = refl
orth₄₁ₗ465 fzero (fsuc fzero) = refl
hyp₄₁ₗ465 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ465 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ465 = line-bound≡ B₄₁ A₄₁ₗ465 9 refl

--   叶 466: 路径 (11, 10, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ466 : Fin 2 → Fin 1
s₄₁ₗ466 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 467: 路径 (11, 10, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ467 : Fin 1 → Fin 3 → Trit
A₄₁ₗ467 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ467 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ467 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ467 fzero fzero = refl
orth₄₁ₗ467 fzero (fsuc fzero) = refl
hyp₄₁ₗ467 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ467 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ467 = line-bound≡ B₄₁ A₄₁ₗ467 9 refl

--   叶 468: 路径 (11, 10, 7, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ468 : Fin 2 → Fin 1
s₄₁ₗ468 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 469: 路径 (11, 10, 7, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ469 : Fin 2 → Fin 1
s₄₁ₗ469 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 470: 路径 (11, 10, 7, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ470 : Fin 2 → Fin 1
s₄₁ₗ470 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 471: 路径 (11, 10, 7, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ471 : Fin 2 → Fin 1
s₄₁ₗ471 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 472: 路径 (11, 10, 7, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ472 : Fin 2 → Fin 1
s₄₁ₗ472 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 473: 路径 (11, 10, 7, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ473 : Fin 2 → Fin 1
s₄₁ₗ473 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 474: 路径 (11, 10, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ474 : Fin 2 → Fin 1
s₄₁ₗ474 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 475: 路径 (11, 10, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ475 : Fin 1 → Fin 1
s₄₁ₗ475 = (λ { fzero → fzero })

--   叶 476: 路径 (11, 10, 7, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ476 : Fin 1 → Fin 3 → Trit
A₄₁ₗ476 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ476 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ476 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ476 fzero fzero = refl
orth₄₁ₗ476 fzero (fsuc fzero) = refl
hyp₄₁ₗ476 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ476 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ476 = line-bound≡ B₄₁ A₄₁ₗ476 9 refl

--   叶 477: 路径 (11, 10, 7, 5), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ477 : Fin 1 → Fin 3 → Trit
A₄₁ₗ477 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ477 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ477 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ477 fzero fzero = refl
orth₄₁ₗ477 fzero (fsuc fzero) = refl
hyp₄₁ₗ477 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ477 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ477 = line-bound≡ B₄₁ A₄₁ₗ477 9 refl

--   叶 478: 路径 (11, 10, 7, 6), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ478 : Fin 1 → Fin 3 → Trit
A₄₁ₗ478 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ478 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ478 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ478 fzero fzero = refl
orth₄₁ₗ478 fzero (fsuc fzero) = refl
hyp₄₁ₗ478 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ478 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ478 = line-bound≡ B₄₁ A₄₁ₗ478 9 refl

--   叶 479: 路径 (11, 10, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ479 : Fin 2 → Fin 1
s₄₁ₗ479 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 480: 路径 (11, 10, 8), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ480 : Fin 1 → Fin 3 → Trit
A₄₁ₗ480 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ480 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ480 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ480 fzero fzero = refl
orth₄₁ₗ480 fzero (fsuc fzero) = refl
hyp₄₁ₗ480 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ480 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ480 = line-bound≡ B₄₁ A₄₁ₗ480 9 refl

--   叶 481: 路径 (11, 10, 9), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ481 : Fin 1 → Fin 3 → Trit
A₄₁ₗ481 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ481 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ481 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ481 fzero fzero = refl
orth₄₁ₗ481 fzero (fsuc fzero) = refl
hyp₄₁ₗ481 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ481 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ481 = line-bound≡ B₄₁ A₄₁ₗ481 9 refl

--   叶 482: 路径 (11, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 15（flatten, 9）
orth₄₁ₗ482 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₁ₚ10 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ482 fzero fzero = refl
orth₄₁ₗ482 fzero (fsuc fzero) = refl
orth₄₁ₗ482 (fsuc fzero) fzero = refl
orth₄₁ₗ482 (fsuc fzero) (fsuc fzero) = refl

--   叶 483: 路径 (11, 11), 选格 [0, 1], 平面, 块 11; 证书: 轨道 15（flatten, 9）
orth₄₁ₗ483 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₁ₚ11 c k) ⊗ (ω₄₁ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ483 fzero fzero = refl
orth₄₁ₗ483 fzero (fsuc fzero) = refl
orth₄₁ₗ483 (fsuc fzero) fzero = refl
orth₄₁ₗ483 (fsuc fzero) (fsuc fzero) = refl

--   叶 484: 路径 (12, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ484 : Fin 2 → Fin 1
s₄₁ₗ484 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 485: 路径 (12, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ485 : Fin 2 → Fin 1
s₄₁ₗ485 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 486: 路径 (12, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ486 : Fin 2 → Fin 1
s₄₁ₗ486 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 487: 路径 (12, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ487 : Fin 2 → Fin 1
s₄₁ₗ487 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 488: 路径 (12, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ488 : Fin 2 → Fin 1
s₄₁ₗ488 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 489: 路径 (12, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ489 : Fin 2 → Fin 1
s₄₁ₗ489 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 490: 路径 (12, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ490 : Fin 2 → Fin 1
s₄₁ₗ490 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 491: 路径 (12, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ491 : Fin 1 → Fin 1
s₄₁ₗ491 = (λ { fzero → fzero })

--   叶 492: 路径 (12, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ492 : Fin 2 → Fin 1
s₄₁ₗ492 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 493: 路径 (12, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ493 : Fin 2 → Fin 1
s₄₁ₗ493 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 494: 路径 (12, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ494 : Fin 2 → Fin 1
s₄₁ₗ494 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 495: 路径 (12, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ495 : Fin 2 → Fin 1
s₄₁ₗ495 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 496: 路径 (12, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ496 : Fin 2 → Fin 1
s₄₁ₗ496 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 497: 路径 (12, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ497 : Fin 2 → Fin 1
s₄₁ₗ497 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 498: 路径 (12, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ498 : Fin 2 → Fin 1
s₄₁ₗ498 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 499: 路径 (12, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ499 : Fin 1 → Fin 1
s₄₁ₗ499 = (λ { fzero → fzero })

--   叶 500: 路径 (12, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ500 : Fin 2 → Fin 1
s₄₁ₗ500 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 501: 路径 (12, 5), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ501 : Fin 1 → Fin 3 → Trit
A₄₁ₗ501 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ501 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ501 c k) ⊗ (ω₄₁ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ501 fzero fzero = refl
orth₄₁ₗ501 fzero (fsuc fzero) = refl
hyp₄₁ₗ501 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ501 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ501 = line-bound≡ B₄₁ A₄₁ₗ501 9 refl

--   叶 502: 路径 (12, 6, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ502 : Fin 2 → Fin 1
s₄₁ₗ502 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 503: 路径 (12, 6, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ503 : Fin 2 → Fin 1
s₄₁ₗ503 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 504: 路径 (12, 6, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ504 : Fin 2 → Fin 1
s₄₁ₗ504 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 505: 路径 (12, 6, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ505 : Fin 2 → Fin 1
s₄₁ₗ505 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 506: 路径 (12, 6, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ506 : Fin 2 → Fin 1
s₄₁ₗ506 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 507: 路径 (12, 6, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ507 : Fin 2 → Fin 1
s₄₁ₗ507 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 508: 路径 (12, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ508 : Fin 2 → Fin 1
s₄₁ₗ508 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 509: 路径 (12, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ509 : Fin 1 → Fin 1
s₄₁ₗ509 = (λ { fzero → fzero })

--   叶 510: 路径 (12, 6, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ510 : Fin 2 → Fin 1
s₄₁ₗ510 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 511: 路径 (12, 6, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ511 : Fin 2 → Fin 1
s₄₁ₗ511 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 512: 路径 (12, 6, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ512 : Fin 2 → Fin 1
s₄₁ₗ512 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 513: 路径 (12, 6, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ513 : Fin 2 → Fin 1
s₄₁ₗ513 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 514: 路径 (12, 6, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ514 : Fin 2 → Fin 1
s₄₁ₗ514 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 515: 路径 (12, 6, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ515 : Fin 2 → Fin 1
s₄₁ₗ515 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 516: 路径 (12, 6, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ516 : Fin 2 → Fin 1
s₄₁ₗ516 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 517: 路径 (12, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ517 : Fin 1 → Fin 1
s₄₁ₗ517 = (λ { fzero → fzero })

--   叶 518: 路径 (12, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ518 : Fin 2 → Fin 1
s₄₁ₗ518 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 519: 路径 (12, 6, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ519 : Fin 1 → Fin 3 → Trit
A₄₁ₗ519 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ519 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ519 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ519 fzero fzero = refl
orth₄₁ₗ519 fzero (fsuc fzero) = refl
hyp₄₁ₗ519 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ519 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ519 = line-bound≡ B₄₁ A₄₁ₗ519 9 refl

--   叶 520: 路径 (12, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ520 : Fin 2 → Fin 1
s₄₁ₗ520 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 521: 路径 (12, 7), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ521 : Fin 1 → Fin 3 → Trit
A₄₁ₗ521 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ521 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ521 c k) ⊗ (ω₄₁ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ521 fzero fzero = refl
orth₄₁ₗ521 fzero (fsuc fzero) = refl
hyp₄₁ₗ521 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ521 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ521 = line-bound≡ B₄₁ A₄₁ₗ521 9 refl

--   叶 522: 路径 (12, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ522 : Fin 2 → Fin 1
s₄₁ₗ522 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 523: 路径 (12, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ523 : Fin 2 → Fin 1
s₄₁ₗ523 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 524: 路径 (12, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ524 : Fin 2 → Fin 1
s₄₁ₗ524 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 525: 路径 (12, 8, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ525 : Fin 2 → Fin 1
s₄₁ₗ525 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 526: 路径 (12, 8, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ526 : Fin 2 → Fin 1
s₄₁ₗ526 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 527: 路径 (12, 8, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ527 : Fin 2 → Fin 1
s₄₁ₗ527 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 528: 路径 (12, 8, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ528 : Fin 2 → Fin 1
s₄₁ₗ528 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 529: 路径 (12, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ529 : Fin 1 → Fin 1
s₄₁ₗ529 = (λ { fzero → fzero })

--   叶 530: 路径 (12, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ530 : Fin 2 → Fin 1
s₄₁ₗ530 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 531: 路径 (12, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ531 : Fin 2 → Fin 1
s₄₁ₗ531 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 532: 路径 (12, 8, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ532 : Fin 2 → Fin 1
s₄₁ₗ532 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 533: 路径 (12, 8, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ533 : Fin 2 → Fin 1
s₄₁ₗ533 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 534: 路径 (12, 8, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ534 : Fin 2 → Fin 1
s₄₁ₗ534 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 535: 路径 (12, 8, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ535 : Fin 2 → Fin 1
s₄₁ₗ535 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 536: 路径 (12, 8, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ536 : Fin 2 → Fin 1
s₄₁ₗ536 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 537: 路径 (12, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ537 : Fin 1 → Fin 1
s₄₁ₗ537 = (λ { fzero → fzero })

--   叶 538: 路径 (12, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ538 : Fin 2 → Fin 1
s₄₁ₗ538 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 539: 路径 (12, 8, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ539 : Fin 1 → Fin 3 → Trit
A₄₁ₗ539 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ539 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ539 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ539 fzero fzero = refl
orth₄₁ₗ539 fzero (fsuc fzero) = refl
hyp₄₁ₗ539 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ539 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ539 = line-bound≡ B₄₁ A₄₁ₗ539 9 refl

--   叶 540: 路径 (12, 8, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ540 : Fin 1 → Fin 3 → Trit
A₄₁ₗ540 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ540 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ540 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ540 fzero fzero = refl
orth₄₁ₗ540 fzero (fsuc fzero) = refl
hyp₄₁ₗ540 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ540 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ540 = line-bound≡ B₄₁ A₄₁ₗ540 9 refl

--   叶 541: 路径 (12, 8, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ541 : Fin 1 → Fin 3 → Trit
A₄₁ₗ541 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ541 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ541 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ541 fzero fzero = refl
orth₄₁ₗ541 fzero (fsuc fzero) = refl
hyp₄₁ₗ541 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ541 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ541 = line-bound≡ B₄₁ A₄₁ₗ541 9 refl

--   叶 542: 路径 (12, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ542 : Fin 2 → Fin 1
s₄₁ₗ542 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 543: 路径 (12, 9, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ543 : Fin 2 → Fin 1
s₄₁ₗ543 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 544: 路径 (12, 9, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ544 : Fin 2 → Fin 1
s₄₁ₗ544 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 545: 路径 (12, 9, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ545 : Fin 2 → Fin 1
s₄₁ₗ545 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 546: 路径 (12, 9, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ546 : Fin 2 → Fin 1
s₄₁ₗ546 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 547: 路径 (12, 9, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ547 : Fin 2 → Fin 1
s₄₁ₗ547 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 548: 路径 (12, 9, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ548 : Fin 2 → Fin 1
s₄₁ₗ548 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 549: 路径 (12, 9, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ549 : Fin 2 → Fin 1
s₄₁ₗ549 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 550: 路径 (12, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ550 : Fin 1 → Fin 1
s₄₁ₗ550 = (λ { fzero → fzero })

--   叶 551: 路径 (12, 9, 4), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ551 : Fin 1 → Fin 3 → Trit
A₄₁ₗ551 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ551 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ551 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ551 fzero fzero = refl
orth₄₁ₗ551 fzero (fsuc fzero) = refl
hyp₄₁ₗ551 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ551 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ551 = line-bound≡ B₄₁ A₄₁ₗ551 9 refl

--   叶 552: 路径 (12, 9, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ552 : Fin 1 → Fin 3 → Trit
A₄₁ₗ552 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ552 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ552 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ552 fzero fzero = refl
orth₄₁ₗ552 fzero (fsuc fzero) = refl
hyp₄₁ₗ552 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ552 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ552 = line-bound≡ B₄₁ A₄₁ₗ552 9 refl

--   叶 553: 路径 (12, 9, 6, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ553 : Fin 2 → Fin 1
s₄₁ₗ553 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 554: 路径 (12, 9, 6, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ554 : Fin 2 → Fin 1
s₄₁ₗ554 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 555: 路径 (12, 9, 6, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ555 : Fin 2 → Fin 1
s₄₁ₗ555 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 556: 路径 (12, 9, 6, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ556 : Fin 2 → Fin 1
s₄₁ₗ556 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 557: 路径 (12, 9, 6, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ557 : Fin 2 → Fin 1
s₄₁ₗ557 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 558: 路径 (12, 9, 6, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ558 : Fin 2 → Fin 1
s₄₁ₗ558 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 559: 路径 (12, 9, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ559 : Fin 2 → Fin 1
s₄₁ₗ559 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 560: 路径 (12, 9, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ560 : Fin 1 → Fin 1
s₄₁ₗ560 = (λ { fzero → fzero })

--   叶 561: 路径 (12, 9, 6, 4), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ561 : Fin 1 → Fin 3 → Trit
A₄₁ₗ561 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ561 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ561 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ561 fzero fzero = refl
orth₄₁ₗ561 fzero (fsuc fzero) = refl
hyp₄₁ₗ561 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ561 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ561 = line-bound≡ B₄₁ A₄₁ₗ561 9 refl

--   叶 562: 路径 (12, 9, 6, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ562 : Fin 1 → Fin 3 → Trit
A₄₁ₗ562 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ562 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ562 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ562 fzero fzero = refl
orth₄₁ₗ562 fzero (fsuc fzero) = refl
hyp₄₁ₗ562 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ562 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ562 = line-bound≡ B₄₁ A₄₁ₗ562 9 refl

--   叶 563: 路径 (12, 9, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ563 : Fin 2 → Fin 1
s₄₁ₗ563 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 564: 路径 (12, 9, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ564 : Fin 1 → Fin 3 → Trit
A₄₁ₗ564 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ564 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ564 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ564 fzero fzero = refl
orth₄₁ₗ564 fzero (fsuc fzero) = refl
hyp₄₁ₗ564 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ564 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ564 = line-bound≡ B₄₁ A₄₁ₗ564 9 refl

--   叶 565: 路径 (12, 9, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ565 : Fin 2 → Fin 1
s₄₁ₗ565 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 566: 路径 (12, 9, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ566 : Fin 2 → Fin 1
s₄₁ₗ566 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 567: 路径 (12, 9, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ567 : Fin 2 → Fin 1
s₄₁ₗ567 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 568: 路径 (12, 9, 8, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ568 : Fin 2 → Fin 1
s₄₁ₗ568 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 569: 路径 (12, 9, 8, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ569 : Fin 2 → Fin 1
s₄₁ₗ569 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 570: 路径 (12, 9, 8, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ570 : Fin 2 → Fin 1
s₄₁ₗ570 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 571: 路径 (12, 9, 8, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ571 : Fin 2 → Fin 1
s₄₁ₗ571 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 572: 路径 (12, 9, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ572 : Fin 1 → Fin 1
s₄₁ₗ572 = (λ { fzero → fzero })

--   叶 573: 路径 (12, 9, 8, 4), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ573 : Fin 1 → Fin 3 → Trit
A₄₁ₗ573 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ573 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ573 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ573 fzero fzero = refl
orth₄₁ₗ573 fzero (fsuc fzero) = refl
hyp₄₁ₗ573 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ573 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ573 = line-bound≡ B₄₁ A₄₁ₗ573 9 refl

--   叶 574: 路径 (12, 9, 8, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ574 : Fin 1 → Fin 3 → Trit
A₄₁ₗ574 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ574 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ574 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ574 fzero fzero = refl
orth₄₁ₗ574 fzero (fsuc fzero) = refl
hyp₄₁ₗ574 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ574 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ574 = line-bound≡ B₄₁ A₄₁ₗ574 9 refl

--   叶 575: 路径 (12, 9, 8, 6), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ575 : Fin 1 → Fin 3 → Trit
A₄₁ₗ575 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ575 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ575 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ575 fzero fzero = refl
orth₄₁ₗ575 fzero (fsuc fzero) = refl
hyp₄₁ₗ575 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ575 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ575 = line-bound≡ B₄₁ A₄₁ₗ575 9 refl

--   叶 576: 路径 (12, 9, 8, 7), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ576 : Fin 1 → Fin 3 → Trit
A₄₁ₗ576 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ576 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ576 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ576 fzero fzero = refl
orth₄₁ₗ576 fzero (fsuc fzero) = refl
hyp₄₁ₗ576 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ576 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ576 = line-bound≡ B₄₁ A₄₁ₗ576 9 refl

--   叶 577: 路径 (12, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ577 : Fin 2 → Fin 1
s₄₁ₗ577 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 578: 路径 (12, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₁ₗ578 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₁ₚ9 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ578 fzero fzero = refl
orth₄₁ₗ578 fzero (fsuc fzero) = refl
orth₄₁ₗ578 (fsuc fzero) fzero = refl
orth₄₁ₗ578 (fsuc fzero) (fsuc fzero) = refl

--   叶 579: 路径 (12, 10, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ579 : Fin 2 → Fin 1
s₄₁ₗ579 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 580: 路径 (12, 10, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ580 : Fin 2 → Fin 1
s₄₁ₗ580 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 581: 路径 (12, 10, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ581 : Fin 2 → Fin 1
s₄₁ₗ581 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 582: 路径 (12, 10, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ582 : Fin 2 → Fin 1
s₄₁ₗ582 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 583: 路径 (12, 10, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ583 : Fin 2 → Fin 1
s₄₁ₗ583 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 584: 路径 (12, 10, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ584 : Fin 2 → Fin 1
s₄₁ₗ584 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 585: 路径 (12, 10, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ585 : Fin 2 → Fin 1
s₄₁ₗ585 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 586: 路径 (12, 10, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ586 : Fin 1 → Fin 1
s₄₁ₗ586 = (λ { fzero → fzero })

--   叶 587: 路径 (12, 10, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ587 : Fin 2 → Fin 1
s₄₁ₗ587 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 588: 路径 (12, 10, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ588 : Fin 2 → Fin 1
s₄₁ₗ588 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 589: 路径 (12, 10, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ589 : Fin 2 → Fin 1
s₄₁ₗ589 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 590: 路径 (12, 10, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ590 : Fin 2 → Fin 1
s₄₁ₗ590 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 591: 路径 (12, 10, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ591 : Fin 2 → Fin 1
s₄₁ₗ591 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 592: 路径 (12, 10, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ592 : Fin 2 → Fin 1
s₄₁ₗ592 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 593: 路径 (12, 10, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ593 : Fin 2 → Fin 1
s₄₁ₗ593 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 594: 路径 (12, 10, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ594 : Fin 1 → Fin 1
s₄₁ₗ594 = (λ { fzero → fzero })

--   叶 595: 路径 (12, 10, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ595 : Fin 2 → Fin 1
s₄₁ₗ595 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 596: 路径 (12, 10, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ596 : Fin 1 → Fin 3 → Trit
A₄₁ₗ596 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ596 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ596 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ596 fzero fzero = refl
orth₄₁ₗ596 fzero (fsuc fzero) = refl
hyp₄₁ₗ596 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ596 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ596 = line-bound≡ B₄₁ A₄₁ₗ596 9 refl

--   叶 597: 路径 (12, 10, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ597 : Fin 1 → Fin 3 → Trit
A₄₁ₗ597 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ597 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ597 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ597 fzero fzero = refl
orth₄₁ₗ597 fzero (fsuc fzero) = refl
hyp₄₁ₗ597 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ597 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ597 = line-bound≡ B₄₁ A₄₁ₗ597 9 refl

--   叶 598: 路径 (12, 10, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ598 : Fin 1 → Fin 3 → Trit
A₄₁ₗ598 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ598 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ598 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ598 fzero fzero = refl
orth₄₁ₗ598 fzero (fsuc fzero) = refl
hyp₄₁ₗ598 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ598 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ598 = line-bound≡ B₄₁ A₄₁ₗ598 9 refl

--   叶 599: 路径 (12, 10, 8), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ599 : Fin 1 → Fin 3 → Trit
A₄₁ₗ599 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ599 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ599 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ599 fzero fzero = refl
orth₄₁ₗ599 fzero (fsuc fzero) = refl
hyp₄₁ₗ599 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ599 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ599 = line-bound≡ B₄₁ A₄₁ₗ599 9 refl

--   叶 600: 路径 (12, 10, 9, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ600 : Fin 2 → Fin 1
s₄₁ₗ600 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 601: 路径 (12, 10, 9, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ601 : Fin 2 → Fin 1
s₄₁ₗ601 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 602: 路径 (12, 10, 9, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ602 : Fin 2 → Fin 1
s₄₁ₗ602 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 603: 路径 (12, 10, 9, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ603 : Fin 2 → Fin 1
s₄₁ₗ603 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 604: 路径 (12, 10, 9, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ604 : Fin 2 → Fin 1
s₄₁ₗ604 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 605: 路径 (12, 10, 9, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ605 : Fin 2 → Fin 1
s₄₁ₗ605 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 606: 路径 (12, 10, 9, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ606 : Fin 2 → Fin 1
s₄₁ₗ606 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 607: 路径 (12, 10, 9, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ607 : Fin 1 → Fin 1
s₄₁ₗ607 = (λ { fzero → fzero })

--   叶 608: 路径 (12, 10, 9, 4), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ608 : Fin 1 → Fin 3 → Trit
A₄₁ₗ608 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ608 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ608 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ608 fzero fzero = refl
orth₄₁ₗ608 fzero (fsuc fzero) = refl
hyp₄₁ₗ608 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ608 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ608 = line-bound≡ B₄₁ A₄₁ₗ608 9 refl

--   叶 609: 路径 (12, 10, 9, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ609 : Fin 1 → Fin 3 → Trit
A₄₁ₗ609 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ609 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ609 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ609 fzero fzero = refl
orth₄₁ₗ609 fzero (fsuc fzero) = refl
hyp₄₁ₗ609 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ609 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ609 = line-bound≡ B₄₁ A₄₁ₗ609 9 refl

--   叶 610: 路径 (12, 10, 9, 6), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ610 : Fin 1 → Fin 3 → Trit
A₄₁ₗ610 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ610 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ610 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ610 fzero fzero = refl
orth₄₁ₗ610 fzero (fsuc fzero) = refl
hyp₄₁ₗ610 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ610 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ610 = line-bound≡ B₄₁ A₄₁ₗ610 9 refl

--   叶 611: 路径 (12, 10, 9, 7), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ611 : Fin 1 → Fin 3 → Trit
A₄₁ₗ611 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ611 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ611 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ611 fzero fzero = refl
orth₄₁ₗ611 fzero (fsuc fzero) = refl
hyp₄₁ₗ611 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ611 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ611 = line-bound≡ B₄₁ A₄₁ₗ611 9 refl

--   叶 612: 路径 (12, 10, 9, 8), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ612 : Fin 1 → Fin 3 → Trit
A₄₁ₗ612 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ612 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ612 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ612 fzero fzero = refl
orth₄₁ₗ612 fzero (fsuc fzero) = refl
hyp₄₁ₗ612 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ612 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ612 = line-bound≡ B₄₁ A₄₁ₗ612 9 refl

--   叶 613: 路径 (12, 10, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₁ₗ613 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₁ₚ9 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ613 fzero fzero = refl
orth₄₁ₗ613 fzero (fsuc fzero) = refl
orth₄₁ₗ613 (fsuc fzero) fzero = refl
orth₄₁ₗ613 (fsuc fzero) (fsuc fzero) = refl

--   叶 614: 路径 (12, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 15（flatten, 9）
orth₄₁ₗ614 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₁ₚ10 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ614 fzero fzero = refl
orth₄₁ₗ614 fzero (fsuc fzero) = refl
orth₄₁ₗ614 (fsuc fzero) fzero = refl
orth₄₁ₗ614 (fsuc fzero) (fsuc fzero) = refl

--   叶 615: 路径 (12, 11, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ615 : Fin 2 → Fin 1
s₄₁ₗ615 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 616: 路径 (12, 11, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ616 : Fin 2 → Fin 1
s₄₁ₗ616 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 617: 路径 (12, 11, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ617 : Fin 2 → Fin 1
s₄₁ₗ617 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 618: 路径 (12, 11, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ618 : Fin 2 → Fin 1
s₄₁ₗ618 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 619: 路径 (12, 11, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ619 : Fin 2 → Fin 1
s₄₁ₗ619 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 620: 路径 (12, 11, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ620 : Fin 2 → Fin 1
s₄₁ₗ620 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 621: 路径 (12, 11, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ621 : Fin 2 → Fin 1
s₄₁ₗ621 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 622: 路径 (12, 11, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ622 : Fin 1 → Fin 1
s₄₁ₗ622 = (λ { fzero → fzero })

--   叶 623: 路径 (12, 11, 4), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ623 : Fin 1 → Fin 3 → Trit
A₄₁ₗ623 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ623 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ623 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ623 fzero fzero = refl
orth₄₁ₗ623 fzero (fsuc fzero) = refl
hyp₄₁ₗ623 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ623 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ623 = line-bound≡ B₄₁ A₄₁ₗ623 9 refl

--   叶 624: 路径 (12, 11, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ624 : Fin 1 → Fin 3 → Trit
A₄₁ₗ624 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ624 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ624 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ624 fzero fzero = refl
orth₄₁ₗ624 fzero (fsuc fzero) = refl
hyp₄₁ₗ624 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ624 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ624 = line-bound≡ B₄₁ A₄₁ₗ624 9 refl

--   叶 625: 路径 (12, 11, 6, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ625 : Fin 2 → Fin 1
s₄₁ₗ625 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 626: 路径 (12, 11, 6, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ626 : Fin 2 → Fin 1
s₄₁ₗ626 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 627: 路径 (12, 11, 6, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ627 : Fin 2 → Fin 1
s₄₁ₗ627 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 628: 路径 (12, 11, 6, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ628 : Fin 2 → Fin 1
s₄₁ₗ628 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 629: 路径 (12, 11, 6, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ629 : Fin 2 → Fin 1
s₄₁ₗ629 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 630: 路径 (12, 11, 6, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ630 : Fin 2 → Fin 1
s₄₁ₗ630 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 631: 路径 (12, 11, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ631 : Fin 2 → Fin 1
s₄₁ₗ631 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 632: 路径 (12, 11, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ632 : Fin 1 → Fin 1
s₄₁ₗ632 = (λ { fzero → fzero })

--   叶 633: 路径 (12, 11, 6, 4), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ633 : Fin 1 → Fin 3 → Trit
A₄₁ₗ633 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ633 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ633 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ633 fzero fzero = refl
orth₄₁ₗ633 fzero (fsuc fzero) = refl
hyp₄₁ₗ633 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ633 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ633 = line-bound≡ B₄₁ A₄₁ₗ633 9 refl

--   叶 634: 路径 (12, 11, 6, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ634 : Fin 1 → Fin 3 → Trit
A₄₁ₗ634 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ634 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ634 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ634 fzero fzero = refl
orth₄₁ₗ634 fzero (fsuc fzero) = refl
hyp₄₁ₗ634 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ634 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ634 = line-bound≡ B₄₁ A₄₁ₗ634 9 refl

--   叶 635: 路径 (12, 11, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ635 : Fin 2 → Fin 1
s₄₁ₗ635 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 636: 路径 (12, 11, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ636 : Fin 1 → Fin 3 → Trit
A₄₁ₗ636 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ636 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ636 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ636 fzero fzero = refl
orth₄₁ₗ636 fzero (fsuc fzero) = refl
hyp₄₁ₗ636 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ636 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ636 = line-bound≡ B₄₁ A₄₁ₗ636 9 refl

--   叶 637: 路径 (12, 11, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ637 : Fin 2 → Fin 1
s₄₁ₗ637 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 638: 路径 (12, 11, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ638 : Fin 2 → Fin 1
s₄₁ₗ638 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 639: 路径 (12, 11, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ639 : Fin 2 → Fin 1
s₄₁ₗ639 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 640: 路径 (12, 11, 8, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ640 : Fin 2 → Fin 1
s₄₁ₗ640 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 641: 路径 (12, 11, 8, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ641 : Fin 2 → Fin 1
s₄₁ₗ641 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 642: 路径 (12, 11, 8, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ642 : Fin 2 → Fin 1
s₄₁ₗ642 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 643: 路径 (12, 11, 8, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ643 : Fin 2 → Fin 1
s₄₁ₗ643 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 644: 路径 (12, 11, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ644 : Fin 1 → Fin 1
s₄₁ₗ644 = (λ { fzero → fzero })

--   叶 645: 路径 (12, 11, 8, 4), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ645 : Fin 1 → Fin 3 → Trit
A₄₁ₗ645 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ645 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ645 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ645 fzero fzero = refl
orth₄₁ₗ645 fzero (fsuc fzero) = refl
hyp₄₁ₗ645 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ645 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ645 = line-bound≡ B₄₁ A₄₁ₗ645 9 refl

--   叶 646: 路径 (12, 11, 8, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ646 : Fin 1 → Fin 3 → Trit
A₄₁ₗ646 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ646 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ646 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ646 fzero fzero = refl
orth₄₁ₗ646 fzero (fsuc fzero) = refl
hyp₄₁ₗ646 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ646 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ646 = line-bound≡ B₄₁ A₄₁ₗ646 9 refl

--   叶 647: 路径 (12, 11, 8, 6), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ647 : Fin 1 → Fin 3 → Trit
A₄₁ₗ647 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ647 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ647 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ647 fzero fzero = refl
orth₄₁ₗ647 fzero (fsuc fzero) = refl
hyp₄₁ₗ647 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ647 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ647 = line-bound≡ B₄₁ A₄₁ₗ647 9 refl

--   叶 648: 路径 (12, 11, 8, 7), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ648 : Fin 1 → Fin 3 → Trit
A₄₁ₗ648 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ648 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ648 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ648 fzero fzero = refl
orth₄₁ₗ648 fzero (fsuc fzero) = refl
hyp₄₁ₗ648 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ648 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ648 = line-bound≡ B₄₁ A₄₁ₗ648 9 refl

--   叶 649: 路径 (12, 11, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ649 : Fin 2 → Fin 1
s₄₁ₗ649 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 650: 路径 (12, 11, 9), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ650 : Fin 1 → Fin 3 → Trit
A₄₁ₗ650 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ650 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ650 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ650 fzero fzero = refl
orth₄₁ₗ650 fzero (fsuc fzero) = refl
hyp₄₁ₗ650 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ650 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ650 = line-bound≡ B₄₁ A₄₁ₗ650 9 refl

--   叶 651: 路径 (12, 11, 10, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ651 : Fin 2 → Fin 1
s₄₁ₗ651 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 652: 路径 (12, 11, 10, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ652 : Fin 2 → Fin 1
s₄₁ₗ652 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 653: 路径 (12, 11, 10, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ653 : Fin 2 → Fin 1
s₄₁ₗ653 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 654: 路径 (12, 11, 10, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ654 : Fin 2 → Fin 1
s₄₁ₗ654 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 655: 路径 (12, 11, 10, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ655 : Fin 2 → Fin 1
s₄₁ₗ655 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 656: 路径 (12, 11, 10, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ656 : Fin 2 → Fin 1
s₄₁ₗ656 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 657: 路径 (12, 11, 10, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₁ₗ657 : Fin 2 → Fin 1
s₄₁ₗ657 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 658: 路径 (12, 11, 10, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₁ₗ658 : Fin 1 → Fin 1
s₄₁ₗ658 = (λ { fzero → fzero })

--   叶 659: 路径 (12, 11, 10, 4), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ659 : Fin 1 → Fin 3 → Trit
A₄₁ₗ659 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ659 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ659 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ659 fzero fzero = refl
orth₄₁ₗ659 fzero (fsuc fzero) = refl
hyp₄₁ₗ659 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ659 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ659 = line-bound≡ B₄₁ A₄₁ₗ659 9 refl

--   叶 660: 路径 (12, 11, 10, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ660 : Fin 1 → Fin 3 → Trit
A₄₁ₗ660 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ660 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ660 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ660 fzero fzero = refl
orth₄₁ₗ660 fzero (fsuc fzero) = refl
hyp₄₁ₗ660 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ660 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ660 = line-bound≡ B₄₁ A₄₁ₗ660 9 refl

--   叶 661: 路径 (12, 11, 10, 6), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ661 : Fin 1 → Fin 3 → Trit
A₄₁ₗ661 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ661 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ661 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ661 fzero fzero = refl
orth₄₁ₗ661 fzero (fsuc fzero) = refl
hyp₄₁ₗ661 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ661 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ661 = line-bound≡ B₄₁ A₄₁ₗ661 9 refl

--   叶 662: 路径 (12, 11, 10, 7), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ662 : Fin 1 → Fin 3 → Trit
A₄₁ₗ662 fzero = vec₃ T₁ T₁ T₁
orth₄₁ₗ662 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ662 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₁ₗ662 fzero fzero = refl
orth₄₁ₗ662 fzero (fsuc fzero) = refl
hyp₄₁ₗ662 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ662 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ662 = line-bound≡ B₄₁ A₄₁ₗ662 9 refl

--   叶 663: 路径 (12, 11, 10, 8), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ663 : Fin 1 → Fin 3 → Trit
A₄₁ₗ663 fzero = vec₃ T₂ T₂ T₁
orth₄₁ₗ663 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ663 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ663 fzero fzero = refl
orth₄₁ₗ663 fzero (fsuc fzero) = refl
hyp₄₁ₗ663 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ663 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ663 = line-bound≡ B₄₁ A₄₁ₗ663 9 refl

--   叶 664: 路径 (12, 11, 10, 9), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₁ₗ664 : Fin 1 → Fin 3 → Trit
A₄₁ₗ664 fzero = vec₃ T₁ T₁ T₀
orth₄₁ₗ664 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₁ₗ664 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₁ₗ664 fzero fzero = refl
orth₄₁ₗ664 fzero (fsuc fzero) = refl
hyp₄₁ₗ664 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₁ₗ664 c k) ⊗ (T₄₁ k y z))) r → 9 ≤ r
hyp₄₁ₗ664 = line-bound≡ B₄₁ A₄₁ₗ664 9 refl

--   叶 665: 路径 (12, 11, 10, 10), 选格 [2, 3], 平面, 块 10; 证书: 轨道 15（flatten, 9）
orth₄₁ₗ665 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₁ₚ10 c k) ⊗ (ω₄₁ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ665 fzero fzero = refl
orth₄₁ₗ665 fzero (fsuc fzero) = refl
orth₄₁ₗ665 (fsuc fzero) fzero = refl
orth₄₁ₗ665 (fsuc fzero) (fsuc fzero) = refl

--   叶 666: 路径 (12, 11, 11), 选格 [1, 2], 平面, 块 11; 证书: 轨道 15（flatten, 9）
orth₄₁ₗ666 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₁ₚ11 c k) ⊗ (ω₄₁ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ666 fzero fzero = refl
orth₄₁ₗ666 fzero (fsuc fzero) = refl
orth₄₁ₗ666 (fsuc fzero) fzero = refl
orth₄₁ₗ666 (fsuc fzero) (fsuc fzero) = refl

--   叶 667: 路径 (12, 12), 选格 [0, 1], 平面, 块 12; 证书: 轨道 15（flatten, 9）
orth₄₁ₗ667 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₁ₚ12 c k) ⊗ (ω₄₁ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₁ₗ667 fzero fzero = refl
orth₄₁ₗ667 fzero (fsuc fzero) = refl
orth₄₁ₗ667 (fsuc fzero) fzero = refl
orth₄₁ₗ667 (fsuc fzero) (fsuc fzero) = refl

-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）
tree₄₁ : BT 13 11 3 ω₄₁ (Pos 3) (Out 3) T₄₁ zero ε 13
tree₄₁ = node (s≤s (s≤s z≤n))
  (λ {
    fzero h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
      )
  ; (fsuc fzero) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc fzero)) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ4 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ3 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc fzero))) h → (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ7 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ15 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ13 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ11 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ9 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ8 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₁ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ33 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ32 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ31 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ27 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ26 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ24 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ23 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ22 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ20 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ18 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ17 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₁ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ70 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ69 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ68 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ67 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ65 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ64 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ63 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ62 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ59 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ58 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ56 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ55 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ54 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ53 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ52 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ51 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ50 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ47 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ46 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ45 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ43 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ42 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ41 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ40 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ38 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ37 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₁ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ108 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ107 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₁ₗ106 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ106 9 hyp₄₁ₗ106 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ104 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ103 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ101 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ100 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ99 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ98 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ97 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ96 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ93 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ92 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ91 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ90 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ89 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₁ₗ88 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ88 9 hyp₄₁ₗ88 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ87 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ86 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ85 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ83 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ82 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ81 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ78 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ77 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ75 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ74 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ73 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ72 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ71 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₁ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ165 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ164 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₁ₗ163 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ163 9 hyp₄₁ₗ163 ≤-refl
          , leaf 1 2 A₄₁ₗ162 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ162 9 hyp₄₁ₗ162 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ161 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ160 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ159 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ158 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ157 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ156 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ155 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ154 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ153 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ152 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ151 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ150 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ149 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ148 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ147 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ146 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ145 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₁ₗ144 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ144 9 hyp₄₁ₗ144 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ143 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ142 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ141 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ140 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ139 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ138 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ137 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ136 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ134 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ133 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ132 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ131 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ130 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ129 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ128 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ127 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ126 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ125 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ124 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ122 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ121 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ120 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ119 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ118 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ116 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ115 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ114 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ113 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ112 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ111 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ110 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₁ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ260 9 hyp₄₁ₚ9 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ259 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ258 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ257 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ257 9 hyp₄₁ₗ257 ≤-refl
             , leaf 1 2 A₄₁ₗ256 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ256 9 hyp₄₁ₗ256 ≤-refl
             , leaf 1 2 A₄₁ₗ255 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ255 9 hyp₄₁ₗ255 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ254 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ253 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ252 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ251 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ250 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ249 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ248 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ247 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ246 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ246 9 hyp₄₁ₗ246 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ245 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ244 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ244 9 hyp₄₁ₗ244 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ243 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ242 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ241 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ240 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ239 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ238 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ237 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ236 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ235 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ235 9 hyp₄₁ₗ235 ≤-refl
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ234 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ233 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ232 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ231 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ230 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ229 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ228 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ227 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ226 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ225 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ224 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ224 9 hyp₄₁ₗ224 ≤-refl
             , leaf 1 2 A₄₁ₗ223 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ223 9 hyp₄₁ₗ223 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ222 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ221 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ220 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ219 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ218 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ217 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ216 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ215 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ214 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ214 9 hyp₄₁ₗ214 ≤-refl
          , leaf 1 2 A₄₁ₗ213 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ213 9 hyp₄₁ₗ213 ≤-refl
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ212 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ211 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ210 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ209 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ208 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ207 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ206 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ205 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ204 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ203 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ202 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ202 9 hyp₄₁ₗ202 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ201 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ200 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ199 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ198 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ197 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ196 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ195 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ194 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ193 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ193 9 hyp₄₁ₗ193 ≤-refl
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ192 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ191 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ190 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ189 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ188 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ186 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ185 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ184 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₁ₗ183 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ183 9 hyp₄₁ₗ183 ≤-refl
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ182 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ181 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ180 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ179 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ178 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ177 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ176 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ175 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₁ₗ174 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ174 9 hyp₄₁ₗ174 ≤-refl
       , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ173 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ172 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ171 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ170 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ169 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ168 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ167 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ166 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₁ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ352 9 hyp₄₁ₚ10 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₁ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ351 9 hyp₄₁ₚ9 ≤-refl
          , leaf 1 2 A₄₁ₗ350 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ350 9 hyp₄₁ₗ350 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ349 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ348 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ348 9 hyp₄₁ₗ348 ≤-refl
             , leaf 1 2 A₄₁ₗ347 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ347 9 hyp₄₁ₗ347 ≤-refl
             , leaf 1 2 A₄₁ₗ346 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ346 9 hyp₄₁ₗ346 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ345 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ344 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ343 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ342 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ341 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ340 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ339 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ338 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ337 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ337 9 hyp₄₁ₗ337 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ336 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ335 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ335 9 hyp₄₁ₗ335 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ334 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ333 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ332 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ331 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ330 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ329 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ328 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ327 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ326 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ326 9 hyp₄₁ₗ326 ≤-refl
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ325 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ324 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ323 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ322 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ321 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ320 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ319 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ318 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₁ₗ317 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ317 9 hyp₄₁ₗ317 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ316 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₁ₗ315 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ315 9 hyp₄₁ₗ315 ≤-refl
          , leaf 1 2 A₄₁ₗ314 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ314 9 hyp₄₁ₗ314 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ313 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ312 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ311 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ310 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ309 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ308 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ307 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ306 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ305 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ304 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ303 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ302 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ301 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ300 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ299 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ298 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ297 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₁ₗ296 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ296 9 hyp₄₁ₗ296 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ295 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ294 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ293 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ292 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ291 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ290 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ289 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ288 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ287 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ286 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ285 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ284 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ283 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ282 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ281 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ280 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ279 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ278 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ277 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ276 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ275 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ274 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ273 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ272 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ271 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ270 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ269 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ268 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ267 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ266 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ265 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ264 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ263 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ262 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ261 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₁ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ483 9 hyp₄₁ₚ11 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₁ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ482 9 hyp₄₁ₚ10 ≤-refl
          , leaf 1 2 A₄₁ₗ481 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ481 9 hyp₄₁ₗ481 ≤-refl
          , leaf 1 2 A₄₁ₗ480 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ480 9 hyp₄₁ₗ480 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ479 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ478 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ478 9 hyp₄₁ₗ478 ≤-refl
             , leaf 1 2 A₄₁ₗ477 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ477 9 hyp₄₁ₗ477 ≤-refl
             , leaf 1 2 A₄₁ₗ476 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ476 9 hyp₄₁ₗ476 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ475 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ474 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ473 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ472 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ471 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ470 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ469 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ468 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ467 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ467 9 hyp₄₁ₗ467 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ466 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ465 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ465 9 hyp₄₁ₗ465 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ464 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ463 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ462 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ461 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ460 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ459 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ458 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ457 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ456 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ456 9 hyp₄₁ₗ456 ≤-refl
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ455 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ454 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ453 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ452 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ451 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ450 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ449 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ448 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₁ₗ447 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ447 9 hyp₄₁ₗ447 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ446 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ445 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ444 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ444 9 hyp₄₁ₗ444 ≤-refl
             , leaf 1 2 A₄₁ₗ443 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ443 9 hyp₄₁ₗ443 ≤-refl
             , leaf 1 2 A₄₁ₗ442 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ442 9 hyp₄₁ₗ442 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ441 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ440 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ439 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ438 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ437 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ436 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ435 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ434 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ433 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ433 9 hyp₄₁ₗ433 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ432 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ431 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ431 9 hyp₄₁ₗ431 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ430 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ429 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ428 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ427 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ426 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ425 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ424 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ423 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ422 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ422 9 hyp₄₁ₗ422 ≤-refl
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ421 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ420 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ419 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ418 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ417 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ416 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ415 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ414 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ413 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ412 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ411 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ411 9 hyp₄₁ₗ411 ≤-refl
             , leaf 1 2 A₄₁ₗ410 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ410 9 hyp₄₁ₗ410 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ409 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ408 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ407 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ406 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ405 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ404 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ403 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ402 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ401 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ401 9 hyp₄₁ₗ401 ≤-refl
          , leaf 1 2 A₄₁ₗ400 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ400 9 hyp₄₁ₗ400 ≤-refl
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ399 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ398 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ397 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ396 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ395 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ394 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ393 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ392 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ391 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ390 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ389 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ389 9 hyp₄₁ₗ389 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ388 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ387 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ386 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ385 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ384 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ383 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ382 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ381 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ380 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ380 9 hyp₄₁ₗ380 ≤-refl
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ379 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ378 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ377 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ376 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ375 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ374 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ373 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ372 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ371 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₁ₗ370 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ370 9 hyp₄₁ₗ370 ≤-refl
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ369 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ368 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ367 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ366 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ365 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ364 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ363 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ362 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₁ₗ361 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ361 9 hyp₄₁ₗ361 ≤-refl
       , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ360 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ359 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ358 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ357 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ356 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ355 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ354 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ353 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₁ₚ12 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ667 9 hyp₄₁ₚ12 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₁ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ666 9 hyp₄₁ₚ11 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₄₁ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ665 9 hyp₄₁ₚ10 ≤-refl
             , leaf 1 2 A₄₁ₗ664 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ664 9 hyp₄₁ₗ664 ≤-refl
             , leaf 1 2 A₄₁ₗ663 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ663 9 hyp₄₁ₗ663 ≤-refl
             , leaf 1 2 A₄₁ₗ662 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ662 9 hyp₄₁ₗ662 ≤-refl
             , leaf 1 2 A₄₁ₗ661 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ661 9 hyp₄₁ₗ661 ≤-refl
             , leaf 1 2 A₄₁ₗ660 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ660 9 hyp₄₁ₗ660 ≤-refl
             , leaf 1 2 A₄₁ₗ659 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ659 9 hyp₄₁ₗ659 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ658 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ657 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ656 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ655 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ654 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ653 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ652 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ651 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ650 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ650 9 hyp₄₁ₗ650 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ649 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ648 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ648 9 hyp₄₁ₗ648 ≤-refl
             , leaf 1 2 A₄₁ₗ647 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ647 9 hyp₄₁ₗ647 ≤-refl
             , leaf 1 2 A₄₁ₗ646 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ646 9 hyp₄₁ₗ646 ≤-refl
             , leaf 1 2 A₄₁ₗ645 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ645 9 hyp₄₁ₗ645 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ644 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ643 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ642 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ641 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ640 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ639 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ638 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ637 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ636 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ636 9 hyp₄₁ₗ636 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ635 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ634 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ634 9 hyp₄₁ₗ634 ≤-refl
             , leaf 1 2 A₄₁ₗ633 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ633 9 hyp₄₁ₗ633 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ632 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ631 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ630 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ629 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ628 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ627 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ626 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ625 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ624 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ624 9 hyp₄₁ₗ624 ≤-refl
          , leaf 1 2 A₄₁ₗ623 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ623 9 hyp₄₁ₗ623 ≤-refl
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ622 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ621 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ620 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ619 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ618 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ617 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ616 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ615 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₁ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ614 9 hyp₄₁ₚ10 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₄₁ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ613 9 hyp₄₁ₚ9 ≤-refl
             , leaf 1 2 A₄₁ₗ612 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ612 9 hyp₄₁ₗ612 ≤-refl
             , leaf 1 2 A₄₁ₗ611 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ611 9 hyp₄₁ₗ611 ≤-refl
             , leaf 1 2 A₄₁ₗ610 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ610 9 hyp₄₁ₗ610 ≤-refl
             , leaf 1 2 A₄₁ₗ609 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ609 9 hyp₄₁ₗ609 ≤-refl
             , leaf 1 2 A₄₁ₗ608 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ608 9 hyp₄₁ₗ608 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ607 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ606 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ605 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ604 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ603 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ602 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ601 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ600 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ599 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ599 9 hyp₄₁ₗ599 ≤-refl
          , leaf 1 2 A₄₁ₗ598 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ598 9 hyp₄₁ₗ598 ≤-refl
          , leaf 1 2 A₄₁ₗ597 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ597 9 hyp₄₁ₗ597 ≤-refl
          , leaf 1 2 A₄₁ₗ596 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ596 9 hyp₄₁ₗ596 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ595 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ594 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ593 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ592 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ591 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ590 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ589 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ588 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ587 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ586 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ585 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ584 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ583 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ582 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ581 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ580 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ579 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₁ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ578 9 hyp₄₁ₚ9 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ577 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ576 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ576 9 hyp₄₁ₗ576 ≤-refl
             , leaf 1 2 A₄₁ₗ575 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ575 9 hyp₄₁ₗ575 ≤-refl
             , leaf 1 2 A₄₁ₗ574 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ574 9 hyp₄₁ₗ574 ≤-refl
             , leaf 1 2 A₄₁ₗ573 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ573 9 hyp₄₁ₗ573 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ572 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ571 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ570 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ569 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ568 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ567 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ566 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ565 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ564 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ564 9 hyp₄₁ₗ564 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ563 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₁ₗ562 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₁ₗ562 9 hyp₄₁ₗ562 ≤-refl
             , leaf 1 2 A₄₁ₗ561 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ561 9 hyp₄₁ₗ561 ≤-refl
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ560 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ559 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ558 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ557 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ556 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ555 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ554 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ553 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₁ₗ552 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ552 9 hyp₄₁ₗ552 ≤-refl
          , leaf 1 2 A₄₁ₗ551 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ551 9 hyp₄₁ₗ551 ≤-refl
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ550 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ549 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ548 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ547 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ546 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ545 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ544 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ543 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ542 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₁ₗ541 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ541 9 hyp₄₁ₗ541 ≤-refl
          , leaf 1 2 A₄₁ₗ540 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ540 9 hyp₄₁ₗ540 ≤-refl
          , leaf 1 2 A₄₁ₗ539 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ539 9 hyp₄₁ₗ539 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ538 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ537 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ536 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ535 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ534 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ533 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ532 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ531 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ530 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ529 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ528 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ527 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ526 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ525 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ524 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ523 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ522 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₁ₗ521 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ521 9 hyp₄₁ₗ521 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ520 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₁ₗ519 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₁ₗ519 9 hyp₄₁ₗ519 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ518 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ517 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ516 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ515 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ514 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ513 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ512 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ511 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ510 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ509 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ508 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ507 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ506 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ505 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ504 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ503 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ502 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₁ₗ501 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₁ₗ501 9 hyp₄₁ₗ501 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ500 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ499 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ498 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ497 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ496 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ495 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ494 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ493 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ492 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₁ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₁ₗ491 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ490 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ489 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ488 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ487 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ486 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ485 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₁ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₁ₗ484 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  })

-- ★★ 轨道 41 上的张量至少 11 项
V₄₁-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₁) r → 11 ≤ r
V₄₁-bound r ρ = bt-sound ω₄₁ (Pos 3) (Out 3) T₄₁ fzero cov₄₁ tree₄₁ r (rank-ix B₄₁ ρ)
