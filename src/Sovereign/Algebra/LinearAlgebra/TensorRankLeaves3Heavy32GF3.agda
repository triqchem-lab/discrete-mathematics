{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy32GF3
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 32, 界 11）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: 275 片叶子（直线 72、平面 203）、340 个内部节点、13 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 1 个）;
--   树里有叶子只选路径的一部分（一般 mask）; mask 的格数分布 {1: 68, 2: 139, 5: 68}; 5 个块用共用的正交性表, 其余逐片写。
--   目标平面: 轨道 4（flatten, 6）; 轨道 7（flatten, 9）; 轨道 11（backtracking, 10）; 轨道 12（flatten, 9）。
--   模块的组织: 275 片叶子, 不超过 1000, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V₃₂-bound 都在这里。
--   理由是编译的峰值内存: 叶子少的条目一个模块就够了, 峰值不大（读数见 PROVEN §三十九）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V₃₂-bound: 轨道 32 上的张量至少 11 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（5735 行）, 不打算手读; 要读的话从 V₃₂-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy32GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₄; V₄-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₇; V₇-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₁; V₁₁-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₂; V₁₂-bound)

--------------------------------------------------------------------------------
-- §1 轨道 32: 002010000; 000000100; 000000001, 界 11
--------------------------------------------------------------------------------

B₃₂ : Fin 3 → Mat₃
B₃₂ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₃₂ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))
B₃₂ (fsuc (fsuc fzero)) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))

T₃₂ : Fin 3 → Pos 3 → Out 3 → Trit
T₃₂ = ix B₃₂

-- 十三条候选限制到 V 上的泛函
ω₃₂ : Fin 13 → Fin 3 → Trit
ω₃₂ fzero = vec₃ T₂ T₀ T₀
ω₃₂ (fsuc fzero) = vec₃ T₀ T₁ T₀
ω₃₂ (fsuc (fsuc fzero)) = vec₃ T₂ T₁ T₀
ω₃₂ (fsuc (fsuc (fsuc fzero))) = vec₃ T₁ T₁ T₀
ω₃₂ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₀ T₀ T₁
ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₂ T₀ T₁
ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₁ T₀ T₁
ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₀ T₁ T₁
ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₂ T₁ T₁
ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₁ T₁ T₁
ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₀ T₂ T₁
ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₂ T₂ T₁
ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₁ T₂ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₃₂ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₃₂ i k))))
go₃₂ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₃₂ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₁ (ω₃₂ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₃₂ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₂ (ω₃₂ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₃₂ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₁ (ω₃₂ (fsuc fzero)) refl refl refl k))
go₃₂ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₁ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₃₂ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₂ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₃₂ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₂ (ω₃₂ (fsuc fzero)) refl refl refl k))
go₃₂ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₁ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₃₂ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₂ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₃₂ T₁ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₂ (ω₃₂ fzero) refl refl refl k))
go₃₂ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₁ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₃₂ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₂ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₃₂ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₁ (ω₃₂ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₃₂ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₁ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₃₂ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₂ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₃₂ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₂ (ω₃₂ (fsuc (fsuc fzero))) refl refl refl k))
go₃₂ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₁ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₃₂ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₂ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₃₂ T₂ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₁ (ω₃₂ fzero) refl refl refl k))
go₃₂ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₁ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₃₂ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₂ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₃₂ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₁ (ω₃₂ (fsuc (fsuc fzero))) refl refl refl k))
go₃₂ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₁ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₃₂ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₂ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₃₂ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₂ (ω₃₂ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₃₂ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₁ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₃₂ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₂ (ω₃₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))

cov₃₂ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₃₂ i k))))
cov₃₂ a (k , hk) = go₃₂ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 4（flatten, 界 6）, 见证 q_l = 100010001, q_t = 000000000, s_r = 020122222（无转置）
L₃₂ₚ0 : Mat₃
L₃₂ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₂ₚ0 : Mat₃
R₃₂ₚ0 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₂ₚ0 : Mat₃
L̂₃₂ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₂ₚ0 : Mat₃
R̂₃₂ₚ0 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₂ₚ0 : Fin 2 → Mat₃
C₃₂ₚ0 k = (mm₃ L₃₂ₚ0 (mm₃ (B₄ k) R₃₂ₚ0))
A₃₂ₚ0 : Fin 2 → Fin 3 → Trit
A₃₂ₚ0 fzero = vec₃ T₀ T₂ T₁
A₃₂ₚ0 (fsuc fzero) = vec₃ T₀ T₁ T₁
eqA₃₂ₚ0 : ∀ k i j → sumFin (λ l → (A₃₂ₚ0 k l) ⊗ (B₃₂ l i j)) ≡ (C₃₂ₚ0 k i j)
eqA₃₂ₚ0 fzero fzero fzero = refl
eqA₃₂ₚ0 fzero fzero (fsuc fzero) = refl
eqA₃₂ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ0 fzero (fsuc fzero) fzero = refl
eqA₃₂ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ0 (fsuc fzero) fzero fzero = refl
eqA₃₂ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₂ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₂ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₃₂ₚ0 (C₃₂ₚ0 k)) R̂₃₂ₚ0) i j ≡ (B₄ k i j)
eqB₃₂ₚ0 fzero fzero fzero = refl
eqB₃₂ₚ0 fzero fzero (fsuc fzero) = refl
eqB₃₂ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ0 fzero (fsuc fzero) fzero = refl
eqB₃₂ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ0 (fsuc fzero) fzero fzero = refl
eqB₃₂ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₂ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₂ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₂ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₚ0 c k) ⊗ (T₃₂ k y z))) r → 6 ≤ r
hyp₃₂ₚ0 {r} ρ = V₄-bound r (transport-mat C₃₂ₚ0 L̂₃₂ₚ0 R̂₃₂ₚ0 B₄ eqB₃₂ₚ0 (to-basis C₃₂ₚ0 (leaf-coef B₃₂ A₃₂ₚ0 C₃₂ₚ0 eqA₃₂ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 68 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₂ₚ0 : Fin 1 → Fin 13
Sel₃₂ₚ0 fzero = fzero
o₃₂ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₂ₚ0 q ≡ i)) → sumFin (λ k → (A₃₂ₚ0 c k) ⊗ (ω₃₂ i k)) ≡ T₀
o₃₂ₚ0 fzero .(Sel₃₂ₚ0 fzero) (fzero , refl) = refl
o₃₂ₚ0 (fsuc fzero) .(Sel₃₂ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₂ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₂ₚ0 (s q)) → 11 ≤ m + 6 → BT 13 11 3 ω₃₂ (Pos 3) (Out 3) T₃₂ (suc j) p b
lf₃₂ₚ0 pos pos-inj s pick h =
  leaf′ A₃₂ₚ0 pos pos-inj (λ q → Sel₃₂ₚ0 (s q)) pick (λ c q → o₃₂ₚ0 c (Sel₃₂ₚ0 (s q)) (s q , refl)) 6 hyp₃₂ₚ0 h

--   块 1: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100010001, q_t = 100000000, s_r = 200202020（有转置）
L₃₂ₚ1 : Mat₃
L₃₂ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₂ₚ1 : Mat₃
R₃₂ₚ1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₃₂ₚ1 : Mat₃
L̂₃₂ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₂ₚ1 : Mat₃
R̂₃₂ₚ1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₃₂ₚ1 : Fin 2 → Mat₃
C₃₂ₚ1 k = (tr₃ (mm₃ L₃₂ₚ1 (mm₃ (B₇ k) R₃₂ₚ1)))
A₃₂ₚ1 : Fin 2 → Fin 3 → Trit
A₃₂ₚ1 fzero = vec₃ T₁ T₀ T₁
A₃₂ₚ1 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₃₂ₚ1 : ∀ k i j → sumFin (λ l → (A₃₂ₚ1 k l) ⊗ (B₃₂ l i j)) ≡ (C₃₂ₚ1 k i j)
eqA₃₂ₚ1 fzero fzero fzero = refl
eqA₃₂ₚ1 fzero fzero (fsuc fzero) = refl
eqA₃₂ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ1 fzero (fsuc fzero) fzero = refl
eqA₃₂ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ1 (fsuc fzero) fzero fzero = refl
eqA₃₂ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₂ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₂ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₃₂ₚ1 (tr₃ (C₃₂ₚ1 k))) R̂₃₂ₚ1) i j ≡ (B₇ k i j)
eqB₃₂ₚ1 fzero fzero fzero = refl
eqB₃₂ₚ1 fzero fzero (fsuc fzero) = refl
eqB₃₂ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ1 fzero (fsuc fzero) fzero = refl
eqB₃₂ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ1 (fsuc fzero) fzero fzero = refl
eqB₃₂ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₂ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₂ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₂ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₚ1 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₚ1 {r} ρ = V₇-bound r (transport-matᵀ C₃₂ₚ1 L̂₃₂ₚ1 R̂₃₂ₚ1 B₇ eqB₃₂ₚ1 (to-basis C₃₂ₚ1 (leaf-coef B₃₂ A₃₂ₚ1 C₃₂ₚ1 eqA₃₂ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 34 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₂ₚ1 : Fin 1 → Fin 13
Sel₃₂ₚ1 fzero = (fsuc fzero)
o₃₂ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₂ₚ1 q ≡ i)) → sumFin (λ k → (A₃₂ₚ1 c k) ⊗ (ω₃₂ i k)) ≡ T₀
o₃₂ₚ1 fzero .(Sel₃₂ₚ1 fzero) (fzero , refl) = refl
o₃₂ₚ1 (fsuc fzero) .(Sel₃₂ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₂ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₂ₚ1 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₃₂ (Pos 3) (Out 3) T₃₂ (suc j) p b
lf₃₂ₚ1 pos pos-inj s pick h =
  leaf′ A₃₂ₚ1 pos pos-inj (λ q → Sel₃₂ₚ1 (s q)) pick (λ c q → o₃₂ₚ1 c (Sel₃₂ₚ1 (s q)) (s q , refl)) 9 hyp₃₂ₚ1 h

--   块 2: 目标轨道 11（backtracking, 界 10）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020202（无转置）
L₃₂ₚ2 : Mat₃
L₃₂ₚ2 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₂ₚ2 : Mat₃
R₃₂ₚ2 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₂ₚ2 : Mat₃
L̂₃₂ₚ2 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₂ₚ2 : Mat₃
R̂₃₂ₚ2 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₂ₚ2 : Fin 2 → Mat₃
C₃₂ₚ2 k = (mm₃ L₃₂ₚ2 (mm₃ (B₁₁ k) R₃₂ₚ2))
A₃₂ₚ2 : Fin 2 → Fin 3 → Trit
A₃₂ₚ2 fzero = vec₃ T₂ T₂ T₁
A₃₂ₚ2 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₃₂ₚ2 : ∀ k i j → sumFin (λ l → (A₃₂ₚ2 k l) ⊗ (B₃₂ l i j)) ≡ (C₃₂ₚ2 k i j)
eqA₃₂ₚ2 fzero fzero fzero = refl
eqA₃₂ₚ2 fzero fzero (fsuc fzero) = refl
eqA₃₂ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ2 fzero (fsuc fzero) fzero = refl
eqA₃₂ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ2 (fsuc fzero) fzero fzero = refl
eqA₃₂ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₂ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₂ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₃₂ₚ2 (C₃₂ₚ2 k)) R̂₃₂ₚ2) i j ≡ (B₁₁ k i j)
eqB₃₂ₚ2 fzero fzero fzero = refl
eqB₃₂ₚ2 fzero fzero (fsuc fzero) = refl
eqB₃₂ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ2 fzero (fsuc fzero) fzero = refl
eqB₃₂ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ2 (fsuc fzero) fzero fzero = refl
eqB₃₂ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₂ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₂ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₂ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₚ2 c k) ⊗ (T₃₂ k y z))) r → 10 ≤ r
hyp₃₂ₚ2 {r} ρ = V₁₁-bound r (transport-mat C₃₂ₚ2 L̂₃₂ₚ2 R̂₃₂ₚ2 B₁₁ eqB₃₂ₚ2 (to-basis C₃₂ₚ2 (leaf-coef B₃₂ A₃₂ₚ2 C₃₂ₚ2 eqA₃₂ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 34 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₂ₚ2 : Fin 1 → Fin 13
Sel₃₂ₚ2 fzero = (fsuc (fsuc fzero))
o₃₂ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₂ₚ2 q ≡ i)) → sumFin (λ k → (A₃₂ₚ2 c k) ⊗ (ω₃₂ i k)) ≡ T₀
o₃₂ₚ2 fzero .(Sel₃₂ₚ2 fzero) (fzero , refl) = refl
o₃₂ₚ2 (fsuc fzero) .(Sel₃₂ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₂ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₂ₚ2 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₃₂ (Pos 3) (Out 3) T₃₂ (suc j) p b
lf₃₂ₚ2 pos pos-inj s pick h =
  leaf′ A₃₂ₚ2 pos pos-inj (λ q → Sel₃₂ₚ2 (s q)) pick (λ c q → o₃₂ₚ2 c (Sel₃₂ₚ2 (s q)) (s q , refl)) 10 hyp₃₂ₚ2 h

--   块 3: 目标轨道 11（backtracking, 界 10）, 见证 q_l = 100010001, q_t = 000000000, s_r = 100020202（无转置）
L₃₂ₚ3 : Mat₃
L₃₂ₚ3 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₂ₚ3 : Mat₃
R₃₂ₚ3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₂ₚ3 : Mat₃
L̂₃₂ₚ3 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₂ₚ3 : Mat₃
R̂₃₂ₚ3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₂ₚ3 : Fin 2 → Mat₃
C₃₂ₚ3 k = (mm₃ L₃₂ₚ3 (mm₃ (B₁₁ k) R₃₂ₚ3))
A₃₂ₚ3 : Fin 2 → Fin 3 → Trit
A₃₂ₚ3 fzero = vec₃ T₂ T₁ T₂
A₃₂ₚ3 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₃₂ₚ3 : ∀ k i j → sumFin (λ l → (A₃₂ₚ3 k l) ⊗ (B₃₂ l i j)) ≡ (C₃₂ₚ3 k i j)
eqA₃₂ₚ3 fzero fzero fzero = refl
eqA₃₂ₚ3 fzero fzero (fsuc fzero) = refl
eqA₃₂ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ3 fzero (fsuc fzero) fzero = refl
eqA₃₂ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ3 (fsuc fzero) fzero fzero = refl
eqA₃₂ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₂ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₂ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₃₂ₚ3 (C₃₂ₚ3 k)) R̂₃₂ₚ3) i j ≡ (B₁₁ k i j)
eqB₃₂ₚ3 fzero fzero fzero = refl
eqB₃₂ₚ3 fzero fzero (fsuc fzero) = refl
eqB₃₂ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ3 fzero (fsuc fzero) fzero = refl
eqB₃₂ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ3 (fsuc fzero) fzero fzero = refl
eqB₃₂ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₂ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₂ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₂ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₚ3 c k) ⊗ (T₃₂ k y z))) r → 10 ≤ r
hyp₃₂ₚ3 {r} ρ = V₁₁-bound r (transport-mat C₃₂ₚ3 L̂₃₂ₚ3 R̂₃₂ₚ3 B₁₁ eqB₃₂ₚ3 (to-basis C₃₂ₚ3 (leaf-coef B₃₂ A₃₂ₚ3 C₃₂ₚ3 eqA₃₂ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 34 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₂ₚ3 : Fin 1 → Fin 13
Sel₃₂ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₃₂ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₂ₚ3 q ≡ i)) → sumFin (λ k → (A₃₂ₚ3 c k) ⊗ (ω₃₂ i k)) ≡ T₀
o₃₂ₚ3 fzero .(Sel₃₂ₚ3 fzero) (fzero , refl) = refl
o₃₂ₚ3 (fsuc fzero) .(Sel₃₂ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₂ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₂ₚ3 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₃₂ (Pos 3) (Out 3) T₃₂ (suc j) p b
lf₃₂ₚ3 pos pos-inj s pick h =
  leaf′ A₃₂ₚ3 pos pos-inj (λ q → Sel₃₂ₚ3 (s q)) pick (λ c q → o₃₂ₚ3 c (Sel₃₂ₚ3 (s q)) (s q , refl)) 10 hyp₃₂ₚ3 h

--   块 4: 目标轨道 12（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020002（无转置）
L₃₂ₚ4 : Mat₃
L₃₂ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₂ₚ4 : Mat₃
R₃₂ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₂ₚ4 : Mat₃
L̂₃₂ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₂ₚ4 : Mat₃
R̂₃₂ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₂ₚ4 : Fin 2 → Mat₃
C₃₂ₚ4 k = (mm₃ L₃₂ₚ4 (mm₃ (B₁₂ k) R₃₂ₚ4))
A₃₂ₚ4 : Fin 2 → Fin 3 → Trit
A₃₂ₚ4 fzero = vec₃ T₂ T₀ T₀
A₃₂ₚ4 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₃₂ₚ4 : ∀ k i j → sumFin (λ l → (A₃₂ₚ4 k l) ⊗ (B₃₂ l i j)) ≡ (C₃₂ₚ4 k i j)
eqA₃₂ₚ4 fzero fzero fzero = refl
eqA₃₂ₚ4 fzero fzero (fsuc fzero) = refl
eqA₃₂ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ4 fzero (fsuc fzero) fzero = refl
eqA₃₂ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ4 (fsuc fzero) fzero fzero = refl
eqA₃₂ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₂ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₂ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₃₂ₚ4 (C₃₂ₚ4 k)) R̂₃₂ₚ4) i j ≡ (B₁₂ k i j)
eqB₃₂ₚ4 fzero fzero fzero = refl
eqB₃₂ₚ4 fzero fzero (fsuc fzero) = refl
eqB₃₂ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ4 fzero (fsuc fzero) fzero = refl
eqB₃₂ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ4 (fsuc fzero) fzero fzero = refl
eqB₃₂ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₂ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₂ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₂ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₚ4 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₚ4 {r} ρ = V₁₂-bound r (transport-mat C₃₂ₚ4 L̂₃₂ₚ4 R̂₃₂ₚ4 B₁₂ eqB₃₂ₚ4 (to-basis C₃₂ₚ4 (leaf-coef B₃₂ A₃₂ₚ4 C₃₂ₚ4 eqA₃₂ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 7 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₃₂ₚ4 : Fin 1 → Fin 13
Sel₃₂ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₃₂ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₃₂ₚ4 q ≡ i)) → sumFin (λ k → (A₃₂ₚ4 c k) ⊗ (ω₃₂ i k)) ≡ T₀
o₃₂ₚ4 fzero .(Sel₃₂ₚ4 fzero) (fzero , refl) = refl
o₃₂ₚ4 (fsuc fzero) .(Sel₃₂ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₃₂ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₃₂ₚ4 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₃₂ (Pos 3) (Out 3) T₃₂ (suc j) p b
lf₃₂ₚ4 pos pos-inj s pick h =
  leaf′ A₃₂ₚ4 pos pos-inj (λ q → Sel₃₂ₚ4 (s q)) pick (λ c q → o₃₂ₚ4 c (Sel₃₂ₚ4 (s q)) (s q , refl)) 9 hyp₃₂ₚ4 h

--   块 5: 目标轨道 12（flatten, 界 9）, 见证 q_l = 201010001, q_t = 000000000, s_r = 200010002（无转置）
L₃₂ₚ5 : Mat₃
L₃₂ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₂ₚ5 : Mat₃
R₃₂ₚ5 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₂ₚ5 : Mat₃
L̂₃₂ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₂ₚ5 : Mat₃
R̂₃₂ₚ5 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₂ₚ5 : Fin 2 → Mat₃
C₃₂ₚ5 k = (mm₃ L₃₂ₚ5 (mm₃ (B₁₂ k) R₃₂ₚ5))
A₃₂ₚ5 : Fin 2 → Fin 3 → Trit
A₃₂ₚ5 fzero = vec₃ T₁ T₀ T₁
A₃₂ₚ5 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₃₂ₚ5 : ∀ k i j → sumFin (λ l → (A₃₂ₚ5 k l) ⊗ (B₃₂ l i j)) ≡ (C₃₂ₚ5 k i j)
eqA₃₂ₚ5 fzero fzero fzero = refl
eqA₃₂ₚ5 fzero fzero (fsuc fzero) = refl
eqA₃₂ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ5 fzero (fsuc fzero) fzero = refl
eqA₃₂ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ5 (fsuc fzero) fzero fzero = refl
eqA₃₂ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₂ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₂ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₃₂ₚ5 (C₃₂ₚ5 k)) R̂₃₂ₚ5) i j ≡ (B₁₂ k i j)
eqB₃₂ₚ5 fzero fzero fzero = refl
eqB₃₂ₚ5 fzero fzero (fsuc fzero) = refl
eqB₃₂ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ5 fzero (fsuc fzero) fzero = refl
eqB₃₂ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ5 (fsuc fzero) fzero fzero = refl
eqB₃₂ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₂ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₂ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₂ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₚ5 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₚ5 {r} ρ = V₁₂-bound r (transport-mat C₃₂ₚ5 L̂₃₂ₚ5 R̂₃₂ₚ5 B₁₂ eqB₃₂ₚ5 (to-basis C₃₂ₚ5 (leaf-coef B₃₂ A₃₂ₚ5 C₃₂ₚ5 eqA₃₂ₚ5 ρ)))


--   块 6: 目标轨道 12（flatten, 界 9）, 见证 q_l = 101010001, q_t = 000000000, s_r = 200020002（无转置）
L₃₂ₚ6 : Mat₃
L₃₂ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₂ₚ6 : Mat₃
R₃₂ₚ6 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₂ₚ6 : Mat₃
L̂₃₂ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₂ₚ6 : Mat₃
R̂₃₂ₚ6 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₂ₚ6 : Fin 2 → Mat₃
C₃₂ₚ6 k = (mm₃ L₃₂ₚ6 (mm₃ (B₁₂ k) R₃₂ₚ6))
A₃₂ₚ6 : Fin 2 → Fin 3 → Trit
A₃₂ₚ6 fzero = vec₃ T₂ T₀ T₁
A₃₂ₚ6 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₃₂ₚ6 : ∀ k i j → sumFin (λ l → (A₃₂ₚ6 k l) ⊗ (B₃₂ l i j)) ≡ (C₃₂ₚ6 k i j)
eqA₃₂ₚ6 fzero fzero fzero = refl
eqA₃₂ₚ6 fzero fzero (fsuc fzero) = refl
eqA₃₂ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ6 fzero (fsuc fzero) fzero = refl
eqA₃₂ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ6 (fsuc fzero) fzero fzero = refl
eqA₃₂ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₂ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₂ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₃₂ₚ6 (C₃₂ₚ6 k)) R̂₃₂ₚ6) i j ≡ (B₁₂ k i j)
eqB₃₂ₚ6 fzero fzero fzero = refl
eqB₃₂ₚ6 fzero fzero (fsuc fzero) = refl
eqB₃₂ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ6 fzero (fsuc fzero) fzero = refl
eqB₃₂ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ6 (fsuc fzero) fzero fzero = refl
eqB₃₂ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₂ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₂ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₂ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₚ6 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₚ6 {r} ρ = V₁₂-bound r (transport-mat C₃₂ₚ6 L̂₃₂ₚ6 R̂₃₂ₚ6 B₁₂ eqB₃₂ₚ6 (to-basis C₃₂ₚ6 (leaf-coef B₃₂ A₃₂ₚ6 C₃₂ₚ6 eqA₃₂ₚ6 ρ)))


--   块 7: 目标轨道 12（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020202（无转置）
L₃₂ₚ7 : Mat₃
L₃₂ₚ7 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₂ₚ7 : Mat₃
R₃₂ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₂ₚ7 : Mat₃
L̂₃₂ₚ7 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₂ₚ7 : Mat₃
R̂₃₂ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₂ₚ7 : Fin 2 → Mat₃
C₃₂ₚ7 k = (mm₃ L₃₂ₚ7 (mm₃ (B₁₂ k) R₃₂ₚ7))
A₃₂ₚ7 : Fin 2 → Fin 3 → Trit
A₃₂ₚ7 fzero = vec₃ T₂ T₀ T₀
A₃₂ₚ7 (fsuc fzero) = vec₃ T₀ T₂ T₁
eqA₃₂ₚ7 : ∀ k i j → sumFin (λ l → (A₃₂ₚ7 k l) ⊗ (B₃₂ l i j)) ≡ (C₃₂ₚ7 k i j)
eqA₃₂ₚ7 fzero fzero fzero = refl
eqA₃₂ₚ7 fzero fzero (fsuc fzero) = refl
eqA₃₂ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ7 fzero (fsuc fzero) fzero = refl
eqA₃₂ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ7 (fsuc fzero) fzero fzero = refl
eqA₃₂ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₂ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₂ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₃₂ₚ7 (C₃₂ₚ7 k)) R̂₃₂ₚ7) i j ≡ (B₁₂ k i j)
eqB₃₂ₚ7 fzero fzero fzero = refl
eqB₃₂ₚ7 fzero fzero (fsuc fzero) = refl
eqB₃₂ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ7 fzero (fsuc fzero) fzero = refl
eqB₃₂ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ7 (fsuc fzero) fzero fzero = refl
eqB₃₂ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₂ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₂ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₂ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₚ7 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₚ7 {r} ρ = V₁₂-bound r (transport-mat C₃₂ₚ7 L̂₃₂ₚ7 R̂₃₂ₚ7 B₁₂ eqB₃₂ₚ7 (to-basis C₃₂ₚ7 (leaf-coef B₃₂ A₃₂ₚ7 C₃₂ₚ7 eqA₃₂ₚ7 ρ)))


--   块 8: 目标轨道 12（flatten, 界 9）, 见证 q_l = 201010001, q_t = 000000000, s_r = 200010202（无转置）
L₃₂ₚ8 : Mat₃
L₃₂ₚ8 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₂ₚ8 : Mat₃
R₃₂ₚ8 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₂ₚ8 : Mat₃
L̂₃₂ₚ8 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₂ₚ8 : Mat₃
R̂₃₂ₚ8 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₂ₚ8 : Fin 2 → Mat₃
C₃₂ₚ8 k = (mm₃ L₃₂ₚ8 (mm₃ (B₁₂ k) R₃₂ₚ8))
A₃₂ₚ8 : Fin 2 → Fin 3 → Trit
A₃₂ₚ8 fzero = vec₃ T₁ T₀ T₁
A₃₂ₚ8 (fsuc fzero) = vec₃ T₀ T₂ T₁
eqA₃₂ₚ8 : ∀ k i j → sumFin (λ l → (A₃₂ₚ8 k l) ⊗ (B₃₂ l i j)) ≡ (C₃₂ₚ8 k i j)
eqA₃₂ₚ8 fzero fzero fzero = refl
eqA₃₂ₚ8 fzero fzero (fsuc fzero) = refl
eqA₃₂ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ8 fzero (fsuc fzero) fzero = refl
eqA₃₂ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ8 (fsuc fzero) fzero fzero = refl
eqA₃₂ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₂ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₂ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₃₂ₚ8 (C₃₂ₚ8 k)) R̂₃₂ₚ8) i j ≡ (B₁₂ k i j)
eqB₃₂ₚ8 fzero fzero fzero = refl
eqB₃₂ₚ8 fzero fzero (fsuc fzero) = refl
eqB₃₂ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ8 fzero (fsuc fzero) fzero = refl
eqB₃₂ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ8 (fsuc fzero) fzero fzero = refl
eqB₃₂ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₂ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₂ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₂ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₚ8 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₚ8 {r} ρ = V₁₂-bound r (transport-mat C₃₂ₚ8 L̂₃₂ₚ8 R̂₃₂ₚ8 B₁₂ eqB₃₂ₚ8 (to-basis C₃₂ₚ8 (leaf-coef B₃₂ A₃₂ₚ8 C₃₂ₚ8 eqA₃₂ₚ8 ρ)))


--   块 9: 目标轨道 12（flatten, 界 9）, 见证 q_l = 101010001, q_t = 000000000, s_r = 200020202（无转置）
L₃₂ₚ9 : Mat₃
L₃₂ₚ9 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₂ₚ9 : Mat₃
R₃₂ₚ9 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₂ₚ9 : Mat₃
L̂₃₂ₚ9 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₂ₚ9 : Mat₃
R̂₃₂ₚ9 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₂ₚ9 : Fin 2 → Mat₃
C₃₂ₚ9 k = (mm₃ L₃₂ₚ9 (mm₃ (B₁₂ k) R₃₂ₚ9))
A₃₂ₚ9 : Fin 2 → Fin 3 → Trit
A₃₂ₚ9 fzero = vec₃ T₂ T₀ T₁
A₃₂ₚ9 (fsuc fzero) = vec₃ T₀ T₂ T₁
eqA₃₂ₚ9 : ∀ k i j → sumFin (λ l → (A₃₂ₚ9 k l) ⊗ (B₃₂ l i j)) ≡ (C₃₂ₚ9 k i j)
eqA₃₂ₚ9 fzero fzero fzero = refl
eqA₃₂ₚ9 fzero fzero (fsuc fzero) = refl
eqA₃₂ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ9 fzero (fsuc fzero) fzero = refl
eqA₃₂ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ9 (fsuc fzero) fzero fzero = refl
eqA₃₂ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₂ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₂ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₃₂ₚ9 (C₃₂ₚ9 k)) R̂₃₂ₚ9) i j ≡ (B₁₂ k i j)
eqB₃₂ₚ9 fzero fzero fzero = refl
eqB₃₂ₚ9 fzero fzero (fsuc fzero) = refl
eqB₃₂ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ9 fzero (fsuc fzero) fzero = refl
eqB₃₂ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ9 (fsuc fzero) fzero fzero = refl
eqB₃₂ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₂ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₂ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₂ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₚ9 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₚ9 {r} ρ = V₁₂-bound r (transport-mat C₃₂ₚ9 L̂₃₂ₚ9 R̂₃₂ₚ9 B₁₂ eqB₃₂ₚ9 (to-basis C₃₂ₚ9 (leaf-coef B₃₂ A₃₂ₚ9 C₃₂ₚ9 eqA₃₂ₚ9 ρ)))


--   块 10: 目标轨道 12（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020102（无转置）
L₃₂ₚ10 : Mat₃
L₃₂ₚ10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₂ₚ10 : Mat₃
R₃₂ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₂ₚ10 : Mat₃
L̂₃₂ₚ10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₂ₚ10 : Mat₃
R̂₃₂ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₂ₚ10 : Fin 2 → Mat₃
C₃₂ₚ10 k = (mm₃ L₃₂ₚ10 (mm₃ (B₁₂ k) R₃₂ₚ10))
A₃₂ₚ10 : Fin 2 → Fin 3 → Trit
A₃₂ₚ10 fzero = vec₃ T₂ T₀ T₀
A₃₂ₚ10 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₃₂ₚ10 : ∀ k i j → sumFin (λ l → (A₃₂ₚ10 k l) ⊗ (B₃₂ l i j)) ≡ (C₃₂ₚ10 k i j)
eqA₃₂ₚ10 fzero fzero fzero = refl
eqA₃₂ₚ10 fzero fzero (fsuc fzero) = refl
eqA₃₂ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ10 fzero (fsuc fzero) fzero = refl
eqA₃₂ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ10 (fsuc fzero) fzero fzero = refl
eqA₃₂ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₂ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₂ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₃₂ₚ10 (C₃₂ₚ10 k)) R̂₃₂ₚ10) i j ≡ (B₁₂ k i j)
eqB₃₂ₚ10 fzero fzero fzero = refl
eqB₃₂ₚ10 fzero fzero (fsuc fzero) = refl
eqB₃₂ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ10 fzero (fsuc fzero) fzero = refl
eqB₃₂ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ10 (fsuc fzero) fzero fzero = refl
eqB₃₂ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₂ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₂ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₂ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₚ10 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₚ10 {r} ρ = V₁₂-bound r (transport-mat C₃₂ₚ10 L̂₃₂ₚ10 R̂₃₂ₚ10 B₁₂ eqB₃₂ₚ10 (to-basis C₃₂ₚ10 (leaf-coef B₃₂ A₃₂ₚ10 C₃₂ₚ10 eqA₃₂ₚ10 ρ)))


--   块 11: 目标轨道 12（flatten, 界 9）, 见证 q_l = 201010001, q_t = 000000000, s_r = 200010102（无转置）
L₃₂ₚ11 : Mat₃
L₃₂ₚ11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₂ₚ11 : Mat₃
R₃₂ₚ11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₂ₚ11 : Mat₃
L̂₃₂ₚ11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₂ₚ11 : Mat₃
R̂₃₂ₚ11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₂ₚ11 : Fin 2 → Mat₃
C₃₂ₚ11 k = (mm₃ L₃₂ₚ11 (mm₃ (B₁₂ k) R₃₂ₚ11))
A₃₂ₚ11 : Fin 2 → Fin 3 → Trit
A₃₂ₚ11 fzero = vec₃ T₁ T₀ T₁
A₃₂ₚ11 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₃₂ₚ11 : ∀ k i j → sumFin (λ l → (A₃₂ₚ11 k l) ⊗ (B₃₂ l i j)) ≡ (C₃₂ₚ11 k i j)
eqA₃₂ₚ11 fzero fzero fzero = refl
eqA₃₂ₚ11 fzero fzero (fsuc fzero) = refl
eqA₃₂ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ11 fzero (fsuc fzero) fzero = refl
eqA₃₂ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ11 (fsuc fzero) fzero fzero = refl
eqA₃₂ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₂ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₂ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₃₂ₚ11 (C₃₂ₚ11 k)) R̂₃₂ₚ11) i j ≡ (B₁₂ k i j)
eqB₃₂ₚ11 fzero fzero fzero = refl
eqB₃₂ₚ11 fzero fzero (fsuc fzero) = refl
eqB₃₂ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ11 fzero (fsuc fzero) fzero = refl
eqB₃₂ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ11 (fsuc fzero) fzero fzero = refl
eqB₃₂ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₂ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₂ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₂ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₚ11 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₚ11 {r} ρ = V₁₂-bound r (transport-mat C₃₂ₚ11 L̂₃₂ₚ11 R̂₃₂ₚ11 B₁₂ eqB₃₂ₚ11 (to-basis C₃₂ₚ11 (leaf-coef B₃₂ A₃₂ₚ11 C₃₂ₚ11 eqA₃₂ₚ11 ρ)))


--   块 12: 目标轨道 12（flatten, 界 9）, 见证 q_l = 101010001, q_t = 000000000, s_r = 200020102（无转置）
L₃₂ₚ12 : Mat₃
L₃₂ₚ12 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₂ₚ12 : Mat₃
R₃₂ₚ12 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₂ₚ12 : Mat₃
L̂₃₂ₚ12 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₂ₚ12 : Mat₃
R̂₃₂ₚ12 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₂ₚ12 : Fin 2 → Mat₃
C₃₂ₚ12 k = (mm₃ L₃₂ₚ12 (mm₃ (B₁₂ k) R₃₂ₚ12))
A₃₂ₚ12 : Fin 2 → Fin 3 → Trit
A₃₂ₚ12 fzero = vec₃ T₂ T₀ T₁
A₃₂ₚ12 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₃₂ₚ12 : ∀ k i j → sumFin (λ l → (A₃₂ₚ12 k l) ⊗ (B₃₂ l i j)) ≡ (C₃₂ₚ12 k i j)
eqA₃₂ₚ12 fzero fzero fzero = refl
eqA₃₂ₚ12 fzero fzero (fsuc fzero) = refl
eqA₃₂ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ12 fzero (fsuc fzero) fzero = refl
eqA₃₂ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ12 (fsuc fzero) fzero fzero = refl
eqA₃₂ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₂ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₂ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₂ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₂ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₂ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₂ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₃₂ₚ12 (C₃₂ₚ12 k)) R̂₃₂ₚ12) i j ≡ (B₁₂ k i j)
eqB₃₂ₚ12 fzero fzero fzero = refl
eqB₃₂ₚ12 fzero fzero (fsuc fzero) = refl
eqB₃₂ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ12 fzero (fsuc fzero) fzero = refl
eqB₃₂ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ12 (fsuc fzero) fzero fzero = refl
eqB₃₂ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₂ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₂ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₂ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₂ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₂ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₂ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₂ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₚ12 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₚ12 {r} ρ = V₁₂-bound r (transport-mat C₃₂ₚ12 L̂₃₂ₚ12 R̂₃₂ₚ12 B₁₂ eqB₃₂ₚ12 (to-basis C₃₂ₚ12 (leaf-coef B₃₂ A₃₂ₚ12 C₃₂ₚ12 eqA₃₂ₚ12 ρ)))


-- 叶子（275 片: 直线 72、平面 203）: 路径、mask 选中的格（证书从最早的一格数起; 内核的 path-nth 从最新数起, 所以格取 n−1−格）
--   叶 0: 路径 (0, 0, 0, 0, 0), 选格 [0, 1, 2, 3, 4], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ0 : Fin 5 → Fin 5
M₃₂ₗ0 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ0 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ0 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ0 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ0 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ0 : Fin 5 → Fin 1
s₃₂ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ0-inj : ∀ q q′ → M₃₂ₗ0 q ≡ M₃₂ₗ0 q′ → q ≡ q′
M₃₂ₗ0-inj fzero fzero refl = refl
M₃₂ₗ0-inj fzero (fsuc fzero) ()
M₃₂ₗ0-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ0-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ0-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ0-inj (fsuc fzero) fzero ()
M₃₂ₗ0-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ0-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ0-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ0-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ0-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ0-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ0-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 1: 路径 (1, 0, 0, 0, 0, 0), 选格 [1, 2, 3, 4, 5], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ1 : Fin 5 → Fin 6
M₃₂ₗ1 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ1 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ1 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ1 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ1 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ1 : Fin 5 → Fin 1
s₃₂ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ1-inj : ∀ q q′ → M₃₂ₗ1 q ≡ M₃₂ₗ1 q′ → q ≡ q′
M₃₂ₗ1-inj fzero fzero refl = refl
M₃₂ₗ1-inj fzero (fsuc fzero) ()
M₃₂ₗ1-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ1-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ1-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ1-inj (fsuc fzero) fzero ()
M₃₂ₗ1-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ1-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ1-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ1-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ1-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ1-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ1-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ1-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ1-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ1-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 2: 路径 (1, 1), 选格 [0, 1], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ2 : Fin 2 → Fin 1
s₃₂ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 3: 路径 (2), 选格 [0], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ3 : Fin 1 → Fin 1
s₃₂ₗ3 = (λ { fzero → fzero })

--   叶 4: 路径 (3), 选格 [0], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ4 : Fin 1 → Fin 1
s₃₂ₗ4 = (λ { fzero → fzero })

--   叶 5: 路径 (4, 0, 0, 0, 0, 0), 选格 [1, 2, 3, 4, 5], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ5 : Fin 5 → Fin 6
M₃₂ₗ5 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ5 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ5 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ5 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ5 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ5 : Fin 5 → Fin 1
s₃₂ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ5-inj : ∀ q q′ → M₃₂ₗ5 q ≡ M₃₂ₗ5 q′ → q ≡ q′
M₃₂ₗ5-inj fzero fzero refl = refl
M₃₂ₗ5-inj fzero (fsuc fzero) ()
M₃₂ₗ5-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ5-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ5-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ5-inj (fsuc fzero) fzero ()
M₃₂ₗ5-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ5-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ5-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ5-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ5-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ5-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ5-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ5-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ5-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ5-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ5-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ5-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ5-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ5-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ5-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ5-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ5-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ5-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ5-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 6: 路径 (4, 1, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ6 : Fin 5 → Fin 7
M₃₂ₗ6 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ6 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ6 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ6 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ6 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ6 : Fin 5 → Fin 1
s₃₂ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ6-inj : ∀ q q′ → M₃₂ₗ6 q ≡ M₃₂ₗ6 q′ → q ≡ q′
M₃₂ₗ6-inj fzero fzero refl = refl
M₃₂ₗ6-inj fzero (fsuc fzero) ()
M₃₂ₗ6-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ6-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ6-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ6-inj (fsuc fzero) fzero ()
M₃₂ₗ6-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ6-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ6-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ6-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ6-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ6-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ6-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ6-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ6-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ6-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ6-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ6-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ6-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ6-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ6-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ6-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ6-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ6-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ6-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 7: 路径 (4, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ7 : Fin 2 → Fin 1
s₃₂ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 8: 路径 (4, 2), 选格 [1], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ8 : Fin 1 → Fin 1
s₃₂ₗ8 = (λ { fzero → fzero })

--   叶 9: 路径 (4, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ9 : Fin 1 → Fin 1
s₃₂ₗ9 = (λ { fzero → fzero })

--   叶 10: 路径 (4, 4), 选格 [0, 1], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ10 : Fin 2 → Fin 1
s₃₂ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 11: 路径 (5, 0, 0, 0, 0, 0), 选格 [1, 2, 3, 4, 5], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ11 : Fin 5 → Fin 6
M₃₂ₗ11 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ11 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ11 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ11 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ11 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ11 : Fin 5 → Fin 1
s₃₂ₗ11 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ11-inj : ∀ q q′ → M₃₂ₗ11 q ≡ M₃₂ₗ11 q′ → q ≡ q′
M₃₂ₗ11-inj fzero fzero refl = refl
M₃₂ₗ11-inj fzero (fsuc fzero) ()
M₃₂ₗ11-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ11-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ11-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ11-inj (fsuc fzero) fzero ()
M₃₂ₗ11-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ11-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ11-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ11-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ11-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ11-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ11-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ11-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ11-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ11-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 12: 路径 (5, 1, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ12 : Fin 5 → Fin 7
M₃₂ₗ12 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ12 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ12 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ12 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ12 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ12 : Fin 5 → Fin 1
s₃₂ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ12-inj : ∀ q q′ → M₃₂ₗ12 q ≡ M₃₂ₗ12 q′ → q ≡ q′
M₃₂ₗ12-inj fzero fzero refl = refl
M₃₂ₗ12-inj fzero (fsuc fzero) ()
M₃₂ₗ12-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ12-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ12-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ12-inj (fsuc fzero) fzero ()
M₃₂ₗ12-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ12-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ12-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ12-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ12-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ12-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ12-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ12-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ12-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ12-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ12-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ12-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ12-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ12-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ12-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ12-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ12-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ12-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ12-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 13: 路径 (5, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ13 : Fin 2 → Fin 1
s₃₂ₗ13 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 14: 路径 (5, 2), 选格 [1], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ14 : Fin 1 → Fin 1
s₃₂ₗ14 = (λ { fzero → fzero })

--   叶 15: 路径 (5, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ15 : Fin 1 → Fin 1
s₃₂ₗ15 = (λ { fzero → fzero })

--   叶 16: 路径 (5, 4, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ16 : Fin 5 → Fin 7
M₃₂ₗ16 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ16 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ16 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ16 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ16 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ16 : Fin 5 → Fin 1
s₃₂ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ16-inj : ∀ q q′ → M₃₂ₗ16 q ≡ M₃₂ₗ16 q′ → q ≡ q′
M₃₂ₗ16-inj fzero fzero refl = refl
M₃₂ₗ16-inj fzero (fsuc fzero) ()
M₃₂ₗ16-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ16-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ16-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ16-inj (fsuc fzero) fzero ()
M₃₂ₗ16-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ16-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ16-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ16-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ16-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ16-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ16-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ16-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ16-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ16-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ16-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ16-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ16-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ16-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ16-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ16-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ16-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ16-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ16-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 17: 路径 (5, 4, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ17 : Fin 5 → Fin 8
M₃₂ₗ17 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ17 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ17 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ17 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ17 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ17 : Fin 5 → Fin 1
s₃₂ₗ17 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ17-inj : ∀ q q′ → M₃₂ₗ17 q ≡ M₃₂ₗ17 q′ → q ≡ q′
M₃₂ₗ17-inj fzero fzero refl = refl
M₃₂ₗ17-inj fzero (fsuc fzero) ()
M₃₂ₗ17-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ17-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ17-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ17-inj (fsuc fzero) fzero ()
M₃₂ₗ17-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ17-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ17-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ17-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ17-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ17-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ17-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ17-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ17-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ17-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ17-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ17-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ17-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ17-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ17-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ17-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ17-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ17-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ17-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 18: 路径 (5, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ18 : Fin 2 → Fin 1
s₃₂ₗ18 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 19: 路径 (5, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ19 : Fin 1 → Fin 1
s₃₂ₗ19 = (λ { fzero → fzero })

--   叶 20: 路径 (5, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ20 : Fin 1 → Fin 1
s₃₂ₗ20 = (λ { fzero → fzero })

--   叶 21: 路径 (5, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ21 : Fin 2 → Fin 1
s₃₂ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 22: 路径 (5, 5), 选格 [0, 1], 平面, 块 5; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ22 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ5 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ22 fzero fzero = refl
orth₃₂ₗ22 fzero (fsuc fzero) = refl
orth₃₂ₗ22 (fsuc fzero) fzero = refl
orth₃₂ₗ22 (fsuc fzero) (fsuc fzero) = refl

--   叶 23: 路径 (6, 0, 0, 0, 0, 0), 选格 [1, 2, 3, 4, 5], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ23 : Fin 5 → Fin 6
M₃₂ₗ23 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ23 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ23 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ23 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ23 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ23 : Fin 5 → Fin 1
s₃₂ₗ23 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ23-inj : ∀ q q′ → M₃₂ₗ23 q ≡ M₃₂ₗ23 q′ → q ≡ q′
M₃₂ₗ23-inj fzero fzero refl = refl
M₃₂ₗ23-inj fzero (fsuc fzero) ()
M₃₂ₗ23-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ23-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ23-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ23-inj (fsuc fzero) fzero ()
M₃₂ₗ23-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ23-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ23-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ23-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ23-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ23-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ23-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ23-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ23-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ23-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ23-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ23-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ23-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ23-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ23-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ23-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ23-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ23-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ23-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 24: 路径 (6, 1, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ24 : Fin 5 → Fin 7
M₃₂ₗ24 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ24 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ24 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ24 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ24 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ24 : Fin 5 → Fin 1
s₃₂ₗ24 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ24-inj : ∀ q q′ → M₃₂ₗ24 q ≡ M₃₂ₗ24 q′ → q ≡ q′
M₃₂ₗ24-inj fzero fzero refl = refl
M₃₂ₗ24-inj fzero (fsuc fzero) ()
M₃₂ₗ24-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ24-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ24-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ24-inj (fsuc fzero) fzero ()
M₃₂ₗ24-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ24-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ24-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ24-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ24-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ24-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ24-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ24-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ24-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ24-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ24-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ24-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ24-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ24-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ24-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ24-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ24-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ24-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ24-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 25: 路径 (6, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ25 : Fin 2 → Fin 1
s₃₂ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 26: 路径 (6, 2), 选格 [1], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ26 : Fin 1 → Fin 1
s₃₂ₗ26 = (λ { fzero → fzero })

--   叶 27: 路径 (6, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ27 : Fin 1 → Fin 1
s₃₂ₗ27 = (λ { fzero → fzero })

--   叶 28: 路径 (6, 4, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ28 : Fin 5 → Fin 7
M₃₂ₗ28 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ28 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ28 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ28 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ28 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ28 : Fin 5 → Fin 1
s₃₂ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ28-inj : ∀ q q′ → M₃₂ₗ28 q ≡ M₃₂ₗ28 q′ → q ≡ q′
M₃₂ₗ28-inj fzero fzero refl = refl
M₃₂ₗ28-inj fzero (fsuc fzero) ()
M₃₂ₗ28-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ28-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ28-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ28-inj (fsuc fzero) fzero ()
M₃₂ₗ28-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ28-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ28-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ28-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ28-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ28-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ28-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ28-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ28-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ28-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ28-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ28-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ28-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ28-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ28-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ28-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ28-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ28-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ28-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 29: 路径 (6, 4, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ29 : Fin 5 → Fin 8
M₃₂ₗ29 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ29 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ29 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ29 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ29 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ29 : Fin 5 → Fin 1
s₃₂ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ29-inj : ∀ q q′ → M₃₂ₗ29 q ≡ M₃₂ₗ29 q′ → q ≡ q′
M₃₂ₗ29-inj fzero fzero refl = refl
M₃₂ₗ29-inj fzero (fsuc fzero) ()
M₃₂ₗ29-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ29-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ29-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ29-inj (fsuc fzero) fzero ()
M₃₂ₗ29-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ29-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ29-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ29-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ29-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ29-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ29-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ29-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ29-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ29-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ29-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ29-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ29-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ29-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ29-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ29-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ29-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ29-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ29-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 30: 路径 (6, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ30 : Fin 2 → Fin 1
s₃₂ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 31: 路径 (6, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ31 : Fin 1 → Fin 1
s₃₂ₗ31 = (λ { fzero → fzero })

--   叶 32: 路径 (6, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ32 : Fin 1 → Fin 1
s₃₂ₗ32 = (λ { fzero → fzero })

--   叶 33: 路径 (6, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ33 : Fin 2 → Fin 1
s₃₂ₗ33 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 34: 路径 (6, 5, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ34 : Fin 5 → Fin 7
M₃₂ₗ34 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ34 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ34 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ34 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ34 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ34 : Fin 5 → Fin 1
s₃₂ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ34-inj : ∀ q q′ → M₃₂ₗ34 q ≡ M₃₂ₗ34 q′ → q ≡ q′
M₃₂ₗ34-inj fzero fzero refl = refl
M₃₂ₗ34-inj fzero (fsuc fzero) ()
M₃₂ₗ34-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ34-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ34-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ34-inj (fsuc fzero) fzero ()
M₃₂ₗ34-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ34-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ34-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ34-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ34-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ34-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ34-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ34-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ34-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ34-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ34-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ34-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ34-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ34-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ34-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ34-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ34-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ34-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ34-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 35: 路径 (6, 5, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ35 : Fin 5 → Fin 8
M₃₂ₗ35 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ35 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ35 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ35 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ35 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ35 : Fin 5 → Fin 1
s₃₂ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ35-inj : ∀ q q′ → M₃₂ₗ35 q ≡ M₃₂ₗ35 q′ → q ≡ q′
M₃₂ₗ35-inj fzero fzero refl = refl
M₃₂ₗ35-inj fzero (fsuc fzero) ()
M₃₂ₗ35-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ35-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ35-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ35-inj (fsuc fzero) fzero ()
M₃₂ₗ35-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ35-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ35-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ35-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ35-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ35-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ35-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ35-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ35-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ35-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ35-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ35-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ35-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ35-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ35-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ35-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ35-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ35-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ35-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 36: 路径 (6, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ36 : Fin 2 → Fin 1
s₃₂ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 37: 路径 (6, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ37 : Fin 1 → Fin 1
s₃₂ₗ37 = (λ { fzero → fzero })

--   叶 38: 路径 (6, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ38 : Fin 1 → Fin 1
s₃₂ₗ38 = (λ { fzero → fzero })

--   叶 39: 路径 (6, 5, 4, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ39 : Fin 5 → Fin 8
M₃₂ₗ39 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ39 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ39 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ39 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ39 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ39 : Fin 5 → Fin 1
s₃₂ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ39-inj : ∀ q q′ → M₃₂ₗ39 q ≡ M₃₂ₗ39 q′ → q ≡ q′
M₃₂ₗ39-inj fzero fzero refl = refl
M₃₂ₗ39-inj fzero (fsuc fzero) ()
M₃₂ₗ39-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ39-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ39-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ39-inj (fsuc fzero) fzero ()
M₃₂ₗ39-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ39-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ39-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ39-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ39-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ39-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ39-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ39-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ39-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ39-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ39-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ39-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ39-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ39-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ39-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ39-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ39-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ39-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ39-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 40: 路径 (6, 5, 4, 1, 0, 0, 0, 0, 0), 选格 [4, 5, 6, 7, 8], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ40 : Fin 5 → Fin 9
M₃₂ₗ40 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ40 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ40 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ40 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ40 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ40 : Fin 5 → Fin 1
s₃₂ₗ40 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ40-inj : ∀ q q′ → M₃₂ₗ40 q ≡ M₃₂ₗ40 q′ → q ≡ q′
M₃₂ₗ40-inj fzero fzero refl = refl
M₃₂ₗ40-inj fzero (fsuc fzero) ()
M₃₂ₗ40-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ40-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ40-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ40-inj (fsuc fzero) fzero ()
M₃₂ₗ40-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ40-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ40-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ40-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ40-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ40-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ40-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ40-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ40-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ40-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ40-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ40-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ40-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ40-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ40-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ40-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ40-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ40-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ40-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 41: 路径 (6, 5, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ41 : Fin 2 → Fin 1
s₃₂ₗ41 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 42: 路径 (6, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ42 : Fin 1 → Fin 1
s₃₂ₗ42 = (λ { fzero → fzero })

--   叶 43: 路径 (6, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ43 : Fin 1 → Fin 1
s₃₂ₗ43 = (λ { fzero → fzero })

--   叶 44: 路径 (6, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ44 : Fin 2 → Fin 1
s₃₂ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 45: 路径 (6, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ45 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ5 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ45 fzero fzero = refl
orth₃₂ₗ45 fzero (fsuc fzero) = refl
orth₃₂ₗ45 (fsuc fzero) fzero = refl
orth₃₂ₗ45 (fsuc fzero) (fsuc fzero) = refl

--   叶 46: 路径 (6, 6), 选格 [0, 1], 平面, 块 6; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ46 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ6 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ46 fzero fzero = refl
orth₃₂ₗ46 fzero (fsuc fzero) = refl
orth₃₂ₗ46 (fsuc fzero) fzero = refl
orth₃₂ₗ46 (fsuc fzero) (fsuc fzero) = refl

--   叶 47: 路径 (7, 0, 0, 0, 0, 0), 选格 [1, 2, 3, 4, 5], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ47 : Fin 5 → Fin 6
M₃₂ₗ47 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ47 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ47 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ47 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ47 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ47 : Fin 5 → Fin 1
s₃₂ₗ47 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ47-inj : ∀ q q′ → M₃₂ₗ47 q ≡ M₃₂ₗ47 q′ → q ≡ q′
M₃₂ₗ47-inj fzero fzero refl = refl
M₃₂ₗ47-inj fzero (fsuc fzero) ()
M₃₂ₗ47-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ47-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ47-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ47-inj (fsuc fzero) fzero ()
M₃₂ₗ47-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ47-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ47-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ47-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ47-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ47-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ47-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ47-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ47-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ47-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ47-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ47-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ47-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ47-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ47-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ47-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ47-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ47-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ47-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 48: 路径 (7, 1, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ48 : Fin 5 → Fin 7
M₃₂ₗ48 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ48 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ48 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ48 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ48 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ48 : Fin 5 → Fin 1
s₃₂ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ48-inj : ∀ q q′ → M₃₂ₗ48 q ≡ M₃₂ₗ48 q′ → q ≡ q′
M₃₂ₗ48-inj fzero fzero refl = refl
M₃₂ₗ48-inj fzero (fsuc fzero) ()
M₃₂ₗ48-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ48-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ48-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ48-inj (fsuc fzero) fzero ()
M₃₂ₗ48-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ48-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ48-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ48-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ48-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ48-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ48-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ48-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ48-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ48-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ48-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ48-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ48-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ48-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ48-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ48-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ48-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ48-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ48-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 49: 路径 (7, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ49 : Fin 2 → Fin 1
s₃₂ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 50: 路径 (7, 2), 选格 [1], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ50 : Fin 1 → Fin 1
s₃₂ₗ50 = (λ { fzero → fzero })

--   叶 51: 路径 (7, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ51 : Fin 1 → Fin 1
s₃₂ₗ51 = (λ { fzero → fzero })

--   叶 52: 路径 (7, 4, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ52 : Fin 5 → Fin 7
M₃₂ₗ52 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ52 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ52 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ52 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ52 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ52 : Fin 5 → Fin 1
s₃₂ₗ52 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ52-inj : ∀ q q′ → M₃₂ₗ52 q ≡ M₃₂ₗ52 q′ → q ≡ q′
M₃₂ₗ52-inj fzero fzero refl = refl
M₃₂ₗ52-inj fzero (fsuc fzero) ()
M₃₂ₗ52-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ52-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ52-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ52-inj (fsuc fzero) fzero ()
M₃₂ₗ52-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ52-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ52-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ52-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ52-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ52-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ52-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ52-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ52-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ52-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ52-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ52-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ52-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ52-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ52-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ52-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ52-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ52-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ52-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 53: 路径 (7, 4, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ53 : Fin 5 → Fin 8
M₃₂ₗ53 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ53 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ53 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ53 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ53 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ53 : Fin 5 → Fin 1
s₃₂ₗ53 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ53-inj : ∀ q q′ → M₃₂ₗ53 q ≡ M₃₂ₗ53 q′ → q ≡ q′
M₃₂ₗ53-inj fzero fzero refl = refl
M₃₂ₗ53-inj fzero (fsuc fzero) ()
M₃₂ₗ53-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ53-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ53-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ53-inj (fsuc fzero) fzero ()
M₃₂ₗ53-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ53-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ53-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ53-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ53-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ53-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ53-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ53-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ53-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ53-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ53-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ53-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ53-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ53-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ53-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ53-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ53-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ53-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ53-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 54: 路径 (7, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ54 : Fin 2 → Fin 1
s₃₂ₗ54 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 55: 路径 (7, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ55 : Fin 1 → Fin 1
s₃₂ₗ55 = (λ { fzero → fzero })

--   叶 56: 路径 (7, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ56 : Fin 1 → Fin 1
s₃₂ₗ56 = (λ { fzero → fzero })

--   叶 57: 路径 (7, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ57 : Fin 2 → Fin 1
s₃₂ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 58: 路径 (7, 5), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ58 : Fin 1 → Fin 3 → Trit
A₃₂ₗ58 fzero = vec₃ T₁ T₂ T₁
orth₃₂ₗ58 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ58 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ58 fzero fzero = refl
orth₃₂ₗ58 fzero (fsuc fzero) = refl
hyp₃₂ₗ58 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ58 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ58 = line-bound≡ B₃₂ A₃₂ₗ58 9 refl

--   叶 59: 路径 (7, 6), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ59 : Fin 1 → Fin 3 → Trit
A₃₂ₗ59 fzero = vec₃ T₂ T₂ T₁
orth₃₂ₗ59 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ59 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ59 fzero fzero = refl
orth₃₂ₗ59 fzero (fsuc fzero) = refl
hyp₃₂ₗ59 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ59 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ59 = line-bound≡ B₃₂ A₃₂ₗ59 9 refl

--   叶 60: 路径 (7, 7), 选格 [0, 1], 平面, 块 7; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ60 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ7 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ60 fzero fzero = refl
orth₃₂ₗ60 fzero (fsuc fzero) = refl
orth₃₂ₗ60 (fsuc fzero) fzero = refl
orth₃₂ₗ60 (fsuc fzero) (fsuc fzero) = refl

--   叶 61: 路径 (8, 0, 0, 0, 0, 0), 选格 [1, 2, 3, 4, 5], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ61 : Fin 5 → Fin 6
M₃₂ₗ61 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ61 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ61 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ61 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ61 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ61 : Fin 5 → Fin 1
s₃₂ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ61-inj : ∀ q q′ → M₃₂ₗ61 q ≡ M₃₂ₗ61 q′ → q ≡ q′
M₃₂ₗ61-inj fzero fzero refl = refl
M₃₂ₗ61-inj fzero (fsuc fzero) ()
M₃₂ₗ61-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ61-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ61-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ61-inj (fsuc fzero) fzero ()
M₃₂ₗ61-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ61-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ61-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ61-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ61-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ61-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ61-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ61-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ61-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ61-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ61-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ61-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ61-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ61-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ61-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ61-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ61-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ61-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ61-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 62: 路径 (8, 1, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ62 : Fin 5 → Fin 7
M₃₂ₗ62 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ62 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ62 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ62 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ62 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ62 : Fin 5 → Fin 1
s₃₂ₗ62 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ62-inj : ∀ q q′ → M₃₂ₗ62 q ≡ M₃₂ₗ62 q′ → q ≡ q′
M₃₂ₗ62-inj fzero fzero refl = refl
M₃₂ₗ62-inj fzero (fsuc fzero) ()
M₃₂ₗ62-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ62-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ62-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ62-inj (fsuc fzero) fzero ()
M₃₂ₗ62-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ62-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ62-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ62-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ62-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ62-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ62-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ62-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ62-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ62-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ62-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ62-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ62-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ62-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ62-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ62-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ62-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ62-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ62-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 63: 路径 (8, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ63 : Fin 2 → Fin 1
s₃₂ₗ63 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 64: 路径 (8, 2), 选格 [1], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ64 : Fin 1 → Fin 1
s₃₂ₗ64 = (λ { fzero → fzero })

--   叶 65: 路径 (8, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ65 : Fin 1 → Fin 1
s₃₂ₗ65 = (λ { fzero → fzero })

--   叶 66: 路径 (8, 4), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ66 : Fin 1 → Fin 3 → Trit
A₃₂ₗ66 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ66 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ66 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ66 fzero fzero = refl
orth₃₂ₗ66 fzero (fsuc fzero) = refl
hyp₃₂ₗ66 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ66 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ66 = line-bound≡ B₃₂ A₃₂ₗ66 9 refl

--   叶 67: 路径 (8, 5, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ67 : Fin 5 → Fin 7
M₃₂ₗ67 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ67 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ67 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ67 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ67 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ67 : Fin 5 → Fin 1
s₃₂ₗ67 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ67-inj : ∀ q q′ → M₃₂ₗ67 q ≡ M₃₂ₗ67 q′ → q ≡ q′
M₃₂ₗ67-inj fzero fzero refl = refl
M₃₂ₗ67-inj fzero (fsuc fzero) ()
M₃₂ₗ67-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ67-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ67-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ67-inj (fsuc fzero) fzero ()
M₃₂ₗ67-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ67-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ67-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ67-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ67-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ67-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ67-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ67-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ67-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ67-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ67-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ67-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ67-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ67-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ67-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ67-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ67-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ67-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ67-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 68: 路径 (8, 5, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ68 : Fin 5 → Fin 8
M₃₂ₗ68 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ68 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ68 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ68 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ68 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ68 : Fin 5 → Fin 1
s₃₂ₗ68 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ68-inj : ∀ q q′ → M₃₂ₗ68 q ≡ M₃₂ₗ68 q′ → q ≡ q′
M₃₂ₗ68-inj fzero fzero refl = refl
M₃₂ₗ68-inj fzero (fsuc fzero) ()
M₃₂ₗ68-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ68-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ68-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ68-inj (fsuc fzero) fzero ()
M₃₂ₗ68-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ68-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ68-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ68-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ68-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ68-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ68-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ68-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ68-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ68-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ68-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ68-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ68-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ68-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ68-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ68-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ68-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ68-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ68-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 69: 路径 (8, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ69 : Fin 2 → Fin 1
s₃₂ₗ69 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 70: 路径 (8, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ70 : Fin 1 → Fin 1
s₃₂ₗ70 = (λ { fzero → fzero })

--   叶 71: 路径 (8, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ71 : Fin 1 → Fin 1
s₃₂ₗ71 = (λ { fzero → fzero })

--   叶 72: 路径 (8, 5, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ72 : Fin 1 → Fin 3 → Trit
A₃₂ₗ72 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ72 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ72 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ72 fzero fzero = refl
orth₃₂ₗ72 fzero (fsuc fzero) = refl
hyp₃₂ₗ72 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ72 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ72 = line-bound≡ B₃₂ A₃₂ₗ72 9 refl

--   叶 73: 路径 (8, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ73 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ5 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ73 fzero fzero = refl
orth₃₂ₗ73 fzero (fsuc fzero) = refl
orth₃₂ₗ73 (fsuc fzero) fzero = refl
orth₃₂ₗ73 (fsuc fzero) (fsuc fzero) = refl

--   叶 74: 路径 (8, 6), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ74 : Fin 1 → Fin 3 → Trit
A₃₂ₗ74 fzero = vec₃ T₂ T₁ T₁
orth₃₂ₗ74 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ74 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ74 fzero fzero = refl
orth₃₂ₗ74 fzero (fsuc fzero) = refl
hyp₃₂ₗ74 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ74 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ74 = line-bound≡ B₃₂ A₃₂ₗ74 9 refl

--   叶 75: 路径 (8, 7, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ75 : Fin 5 → Fin 7
M₃₂ₗ75 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ75 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ75 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ75 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ75 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ75 : Fin 5 → Fin 1
s₃₂ₗ75 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ75-inj : ∀ q q′ → M₃₂ₗ75 q ≡ M₃₂ₗ75 q′ → q ≡ q′
M₃₂ₗ75-inj fzero fzero refl = refl
M₃₂ₗ75-inj fzero (fsuc fzero) ()
M₃₂ₗ75-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ75-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ75-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ75-inj (fsuc fzero) fzero ()
M₃₂ₗ75-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ75-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ75-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ75-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ75-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ75-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ75-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ75-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ75-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ75-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ75-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ75-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ75-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ75-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ75-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ75-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ75-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ75-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ75-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 76: 路径 (8, 7, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ76 : Fin 5 → Fin 8
M₃₂ₗ76 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ76 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ76 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ76 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ76 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ76 : Fin 5 → Fin 1
s₃₂ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ76-inj : ∀ q q′ → M₃₂ₗ76 q ≡ M₃₂ₗ76 q′ → q ≡ q′
M₃₂ₗ76-inj fzero fzero refl = refl
M₃₂ₗ76-inj fzero (fsuc fzero) ()
M₃₂ₗ76-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ76-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ76-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ76-inj (fsuc fzero) fzero ()
M₃₂ₗ76-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ76-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ76-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ76-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ76-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ76-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ76-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ76-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ76-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ76-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ76-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ76-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ76-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ76-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ76-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ76-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ76-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ76-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ76-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 77: 路径 (8, 7, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ77 : Fin 2 → Fin 1
s₃₂ₗ77 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 78: 路径 (8, 7, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ78 : Fin 1 → Fin 1
s₃₂ₗ78 = (λ { fzero → fzero })

--   叶 79: 路径 (8, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ79 : Fin 1 → Fin 1
s₃₂ₗ79 = (λ { fzero → fzero })

--   叶 80: 路径 (8, 7, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ80 : Fin 1 → Fin 3 → Trit
A₃₂ₗ80 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ80 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ80 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ80 fzero fzero = refl
orth₃₂ₗ80 fzero (fsuc fzero) = refl
hyp₃₂ₗ80 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ80 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ80 = line-bound≡ B₃₂ A₃₂ₗ80 9 refl

--   叶 81: 路径 (8, 7, 5), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ81 : Fin 1 → Fin 3 → Trit
A₃₂ₗ81 fzero = vec₃ T₁ T₂ T₁
orth₃₂ₗ81 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ81 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ81 fzero fzero = refl
orth₃₂ₗ81 fzero (fsuc fzero) = refl
hyp₃₂ₗ81 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ81 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ81 = line-bound≡ B₃₂ A₃₂ₗ81 9 refl

--   叶 82: 路径 (8, 7, 6), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ82 : Fin 1 → Fin 3 → Trit
A₃₂ₗ82 fzero = vec₃ T₂ T₁ T₁
orth₃₂ₗ82 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ82 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ82 fzero fzero = refl
orth₃₂ₗ82 fzero (fsuc fzero) = refl
hyp₃₂ₗ82 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ82 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ82 = line-bound≡ B₃₂ A₃₂ₗ82 9 refl

--   叶 83: 路径 (8, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ83 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ7 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ83 fzero fzero = refl
orth₃₂ₗ83 fzero (fsuc fzero) = refl
orth₃₂ₗ83 (fsuc fzero) fzero = refl
orth₃₂ₗ83 (fsuc fzero) (fsuc fzero) = refl

--   叶 84: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ84 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ8 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ84 fzero fzero = refl
orth₃₂ₗ84 fzero (fsuc fzero) = refl
orth₃₂ₗ84 (fsuc fzero) fzero = refl
orth₃₂ₗ84 (fsuc fzero) (fsuc fzero) = refl

--   叶 85: 路径 (9, 0, 0, 0, 0, 0), 选格 [1, 2, 3, 4, 5], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ85 : Fin 5 → Fin 6
M₃₂ₗ85 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ85 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ85 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ85 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ85 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ85 : Fin 5 → Fin 1
s₃₂ₗ85 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ85-inj : ∀ q q′ → M₃₂ₗ85 q ≡ M₃₂ₗ85 q′ → q ≡ q′
M₃₂ₗ85-inj fzero fzero refl = refl
M₃₂ₗ85-inj fzero (fsuc fzero) ()
M₃₂ₗ85-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ85-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ85-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ85-inj (fsuc fzero) fzero ()
M₃₂ₗ85-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ85-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ85-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ85-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ85-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ85-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ85-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ85-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ85-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ85-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ85-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ85-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ85-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ85-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ85-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ85-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ85-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ85-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ85-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 86: 路径 (9, 1, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ86 : Fin 5 → Fin 7
M₃₂ₗ86 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ86 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ86 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ86 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ86 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ86 : Fin 5 → Fin 1
s₃₂ₗ86 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ86-inj : ∀ q q′ → M₃₂ₗ86 q ≡ M₃₂ₗ86 q′ → q ≡ q′
M₃₂ₗ86-inj fzero fzero refl = refl
M₃₂ₗ86-inj fzero (fsuc fzero) ()
M₃₂ₗ86-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ86-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ86-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ86-inj (fsuc fzero) fzero ()
M₃₂ₗ86-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ86-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ86-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ86-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ86-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ86-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ86-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ86-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ86-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ86-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ86-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ86-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ86-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ86-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ86-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ86-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ86-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ86-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ86-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 87: 路径 (9, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ87 : Fin 2 → Fin 1
s₃₂ₗ87 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 88: 路径 (9, 2), 选格 [1], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ88 : Fin 1 → Fin 1
s₃₂ₗ88 = (λ { fzero → fzero })

--   叶 89: 路径 (9, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ89 : Fin 1 → Fin 1
s₃₂ₗ89 = (λ { fzero → fzero })

--   叶 90: 路径 (9, 4), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ90 : Fin 1 → Fin 3 → Trit
A₃₂ₗ90 fzero = vec₃ T₂ T₁ T₀
orth₃₂ₗ90 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ90 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ90 fzero fzero = refl
orth₃₂ₗ90 fzero (fsuc fzero) = refl
hyp₃₂ₗ90 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ90 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ90 = line-bound≡ B₃₂ A₃₂ₗ90 9 refl

--   叶 91: 路径 (9, 5), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ91 : Fin 1 → Fin 3 → Trit
A₃₂ₗ91 fzero = vec₃ T₁ T₁ T₁
orth₃₂ₗ91 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ91 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ91 fzero fzero = refl
orth₃₂ₗ91 fzero (fsuc fzero) = refl
hyp₃₂ₗ91 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ91 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ91 = line-bound≡ B₃₂ A₃₂ₗ91 9 refl

--   叶 92: 路径 (9, 6, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ92 : Fin 5 → Fin 7
M₃₂ₗ92 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ92 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ92 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ92 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ92 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ92 : Fin 5 → Fin 1
s₃₂ₗ92 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ92-inj : ∀ q q′ → M₃₂ₗ92 q ≡ M₃₂ₗ92 q′ → q ≡ q′
M₃₂ₗ92-inj fzero fzero refl = refl
M₃₂ₗ92-inj fzero (fsuc fzero) ()
M₃₂ₗ92-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ92-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ92-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ92-inj (fsuc fzero) fzero ()
M₃₂ₗ92-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ92-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ92-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ92-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ92-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ92-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ92-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ92-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ92-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ92-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ92-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ92-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ92-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ92-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ92-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ92-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ92-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ92-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ92-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 93: 路径 (9, 6, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ93 : Fin 5 → Fin 8
M₃₂ₗ93 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ93 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ93 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ93 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ93 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ93 : Fin 5 → Fin 1
s₃₂ₗ93 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ93-inj : ∀ q q′ → M₃₂ₗ93 q ≡ M₃₂ₗ93 q′ → q ≡ q′
M₃₂ₗ93-inj fzero fzero refl = refl
M₃₂ₗ93-inj fzero (fsuc fzero) ()
M₃₂ₗ93-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ93-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ93-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ93-inj (fsuc fzero) fzero ()
M₃₂ₗ93-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ93-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ93-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ93-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ93-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ93-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ93-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ93-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ93-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ93-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ93-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ93-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ93-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ93-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ93-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ93-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ93-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ93-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ93-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 94: 路径 (9, 6, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ94 : Fin 2 → Fin 1
s₃₂ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 95: 路径 (9, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ95 : Fin 1 → Fin 1
s₃₂ₗ95 = (λ { fzero → fzero })

--   叶 96: 路径 (9, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ96 : Fin 1 → Fin 1
s₃₂ₗ96 = (λ { fzero → fzero })

--   叶 97: 路径 (9, 6, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ97 : Fin 1 → Fin 3 → Trit
A₃₂ₗ97 fzero = vec₃ T₂ T₁ T₀
orth₃₂ₗ97 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ97 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ97 fzero fzero = refl
orth₃₂ₗ97 fzero (fsuc fzero) = refl
hyp₃₂ₗ97 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ97 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ97 = line-bound≡ B₃₂ A₃₂ₗ97 9 refl

--   叶 98: 路径 (9, 6, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ98 : Fin 1 → Fin 3 → Trit
A₃₂ₗ98 fzero = vec₃ T₁ T₁ T₁
orth₃₂ₗ98 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ98 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ98 fzero fzero = refl
orth₃₂ₗ98 fzero (fsuc fzero) = refl
hyp₃₂ₗ98 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ98 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ98 = line-bound≡ B₃₂ A₃₂ₗ98 9 refl

--   叶 99: 路径 (9, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ99 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ6 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ99 fzero fzero = refl
orth₃₂ₗ99 fzero (fsuc fzero) = refl
orth₃₂ₗ99 (fsuc fzero) fzero = refl
orth₃₂ₗ99 (fsuc fzero) (fsuc fzero) = refl

--   叶 100: 路径 (9, 7, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ100 : Fin 5 → Fin 7
M₃₂ₗ100 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ100 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ100 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ100 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ100 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ100 : Fin 5 → Fin 1
s₃₂ₗ100 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ100-inj : ∀ q q′ → M₃₂ₗ100 q ≡ M₃₂ₗ100 q′ → q ≡ q′
M₃₂ₗ100-inj fzero fzero refl = refl
M₃₂ₗ100-inj fzero (fsuc fzero) ()
M₃₂ₗ100-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ100-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ100-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ100-inj (fsuc fzero) fzero ()
M₃₂ₗ100-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ100-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ100-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ100-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ100-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ100-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ100-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ100-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ100-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ100-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ100-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ100-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ100-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ100-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ100-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ100-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ100-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ100-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ100-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 101: 路径 (9, 7, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ101 : Fin 5 → Fin 8
M₃₂ₗ101 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ101 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ101 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ101 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ101 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ101 : Fin 5 → Fin 1
s₃₂ₗ101 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ101-inj : ∀ q q′ → M₃₂ₗ101 q ≡ M₃₂ₗ101 q′ → q ≡ q′
M₃₂ₗ101-inj fzero fzero refl = refl
M₃₂ₗ101-inj fzero (fsuc fzero) ()
M₃₂ₗ101-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ101-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ101-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ101-inj (fsuc fzero) fzero ()
M₃₂ₗ101-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ101-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ101-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ101-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ101-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ101-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ101-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ101-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ101-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ101-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ101-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ101-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ101-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ101-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ101-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ101-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ101-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ101-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ101-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 102: 路径 (9, 7, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ102 : Fin 2 → Fin 1
s₃₂ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 103: 路径 (9, 7, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ103 : Fin 1 → Fin 1
s₃₂ₗ103 = (λ { fzero → fzero })

--   叶 104: 路径 (9, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ104 : Fin 1 → Fin 1
s₃₂ₗ104 = (λ { fzero → fzero })

--   叶 105: 路径 (9, 7, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ105 : Fin 1 → Fin 3 → Trit
A₃₂ₗ105 fzero = vec₃ T₂ T₁ T₀
orth₃₂ₗ105 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ105 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ105 fzero fzero = refl
orth₃₂ₗ105 fzero (fsuc fzero) = refl
hyp₃₂ₗ105 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ105 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ105 = line-bound≡ B₃₂ A₃₂ₗ105 9 refl

--   叶 106: 路径 (9, 7, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ106 : Fin 1 → Fin 3 → Trit
A₃₂ₗ106 fzero = vec₃ T₁ T₁ T₁
orth₃₂ₗ106 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ106 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ106 fzero fzero = refl
orth₃₂ₗ106 fzero (fsuc fzero) = refl
hyp₃₂ₗ106 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ106 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ106 = line-bound≡ B₃₂ A₃₂ₗ106 9 refl

--   叶 107: 路径 (9, 7, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ107 : Fin 1 → Fin 3 → Trit
A₃₂ₗ107 fzero = vec₃ T₂ T₂ T₁
orth₃₂ₗ107 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ107 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ107 fzero fzero = refl
orth₃₂ₗ107 fzero (fsuc fzero) = refl
hyp₃₂ₗ107 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ107 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ107 = line-bound≡ B₃₂ A₃₂ₗ107 9 refl

--   叶 108: 路径 (9, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ108 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ7 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ108 fzero fzero = refl
orth₃₂ₗ108 fzero (fsuc fzero) = refl
orth₃₂ₗ108 (fsuc fzero) fzero = refl
orth₃₂ₗ108 (fsuc fzero) (fsuc fzero) = refl

--   叶 109: 路径 (9, 8, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ109 : Fin 5 → Fin 7
M₃₂ₗ109 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ109 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ109 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ109 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ109 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ109 : Fin 5 → Fin 1
s₃₂ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ109-inj : ∀ q q′ → M₃₂ₗ109 q ≡ M₃₂ₗ109 q′ → q ≡ q′
M₃₂ₗ109-inj fzero fzero refl = refl
M₃₂ₗ109-inj fzero (fsuc fzero) ()
M₃₂ₗ109-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ109-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ109-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ109-inj (fsuc fzero) fzero ()
M₃₂ₗ109-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ109-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ109-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ109-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ109-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ109-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ109-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ109-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ109-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ109-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ109-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ109-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ109-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ109-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ109-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ109-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ109-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ109-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ109-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 110: 路径 (9, 8, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ110 : Fin 5 → Fin 8
M₃₂ₗ110 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ110 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ110 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ110 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ110 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ110 : Fin 5 → Fin 1
s₃₂ₗ110 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ110-inj : ∀ q q′ → M₃₂ₗ110 q ≡ M₃₂ₗ110 q′ → q ≡ q′
M₃₂ₗ110-inj fzero fzero refl = refl
M₃₂ₗ110-inj fzero (fsuc fzero) ()
M₃₂ₗ110-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ110-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ110-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ110-inj (fsuc fzero) fzero ()
M₃₂ₗ110-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ110-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ110-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ110-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ110-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ110-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ110-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ110-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ110-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ110-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ110-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ110-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ110-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ110-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ110-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ110-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ110-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ110-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ110-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 111: 路径 (9, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ111 : Fin 2 → Fin 1
s₃₂ₗ111 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 112: 路径 (9, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ112 : Fin 1 → Fin 1
s₃₂ₗ112 = (λ { fzero → fzero })

--   叶 113: 路径 (9, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ113 : Fin 1 → Fin 1
s₃₂ₗ113 = (λ { fzero → fzero })

--   叶 114: 路径 (9, 8, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ114 : Fin 1 → Fin 3 → Trit
A₃₂ₗ114 fzero = vec₃ T₂ T₁ T₀
orth₃₂ₗ114 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ114 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ114 fzero fzero = refl
orth₃₂ₗ114 fzero (fsuc fzero) = refl
hyp₃₂ₗ114 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ114 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ114 = line-bound≡ B₃₂ A₃₂ₗ114 9 refl

--   叶 115: 路径 (9, 8, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ115 : Fin 1 → Fin 3 → Trit
A₃₂ₗ115 fzero = vec₃ T₁ T₁ T₁
orth₃₂ₗ115 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ115 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ115 fzero fzero = refl
orth₃₂ₗ115 fzero (fsuc fzero) = refl
hyp₃₂ₗ115 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ115 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ115 = line-bound≡ B₃₂ A₃₂ₗ115 9 refl

--   叶 116: 路径 (9, 8, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ116 : Fin 1 → Fin 3 → Trit
A₃₂ₗ116 fzero = vec₃ T₂ T₁ T₁
orth₃₂ₗ116 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ116 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ116 fzero fzero = refl
orth₃₂ₗ116 fzero (fsuc fzero) = refl
hyp₃₂ₗ116 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ116 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ116 = line-bound≡ B₃₂ A₃₂ₗ116 9 refl

--   叶 117: 路径 (9, 8, 7, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ117 : Fin 5 → Fin 8
M₃₂ₗ117 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ117 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ117 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ117 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ117 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ117 : Fin 5 → Fin 1
s₃₂ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ117-inj : ∀ q q′ → M₃₂ₗ117 q ≡ M₃₂ₗ117 q′ → q ≡ q′
M₃₂ₗ117-inj fzero fzero refl = refl
M₃₂ₗ117-inj fzero (fsuc fzero) ()
M₃₂ₗ117-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ117-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ117-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ117-inj (fsuc fzero) fzero ()
M₃₂ₗ117-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ117-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ117-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ117-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ117-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ117-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ117-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ117-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ117-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ117-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ117-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ117-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ117-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ117-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ117-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ117-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ117-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ117-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ117-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 118: 路径 (9, 8, 7, 1, 0, 0, 0, 0, 0), 选格 [4, 5, 6, 7, 8], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ118 : Fin 5 → Fin 9
M₃₂ₗ118 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ118 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ118 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ118 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ118 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ118 : Fin 5 → Fin 1
s₃₂ₗ118 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ118-inj : ∀ q q′ → M₃₂ₗ118 q ≡ M₃₂ₗ118 q′ → q ≡ q′
M₃₂ₗ118-inj fzero fzero refl = refl
M₃₂ₗ118-inj fzero (fsuc fzero) ()
M₃₂ₗ118-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ118-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ118-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ118-inj (fsuc fzero) fzero ()
M₃₂ₗ118-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ118-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ118-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ118-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ118-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ118-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ118-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ118-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ118-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ118-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ118-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ118-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ118-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ118-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ118-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ118-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ118-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ118-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ118-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 119: 路径 (9, 8, 7, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ119 : Fin 2 → Fin 1
s₃₂ₗ119 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 120: 路径 (9, 8, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ120 : Fin 1 → Fin 1
s₃₂ₗ120 = (λ { fzero → fzero })

--   叶 121: 路径 (9, 8, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ121 : Fin 1 → Fin 1
s₃₂ₗ121 = (λ { fzero → fzero })

--   叶 122: 路径 (9, 8, 7, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ122 : Fin 1 → Fin 3 → Trit
A₃₂ₗ122 fzero = vec₃ T₂ T₁ T₀
orth₃₂ₗ122 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ122 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₂ₗ122 fzero fzero = refl
orth₃₂ₗ122 fzero (fsuc fzero) = refl
hyp₃₂ₗ122 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ122 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ122 = line-bound≡ B₃₂ A₃₂ₗ122 9 refl

--   叶 123: 路径 (9, 8, 7, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ123 : Fin 1 → Fin 3 → Trit
A₃₂ₗ123 fzero = vec₃ T₁ T₁ T₁
orth₃₂ₗ123 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ123 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₂ₗ123 fzero fzero = refl
orth₃₂ₗ123 fzero (fsuc fzero) = refl
hyp₃₂ₗ123 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ123 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ123 = line-bound≡ B₃₂ A₃₂ₗ123 9 refl

--   叶 124: 路径 (9, 8, 7, 6), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ124 : Fin 1 → Fin 3 → Trit
A₃₂ₗ124 fzero = vec₃ T₂ T₁ T₁
orth₃₂ₗ124 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ124 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ124 fzero fzero = refl
orth₃₂ₗ124 fzero (fsuc fzero) = refl
hyp₃₂ₗ124 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ124 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ124 = line-bound≡ B₃₂ A₃₂ₗ124 9 refl

--   叶 125: 路径 (9, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ125 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ7 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ125 fzero fzero = refl
orth₃₂ₗ125 fzero (fsuc fzero) = refl
orth₃₂ₗ125 (fsuc fzero) fzero = refl
orth₃₂ₗ125 (fsuc fzero) (fsuc fzero) = refl

--   叶 126: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ126 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ8 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ126 fzero fzero = refl
orth₃₂ₗ126 fzero (fsuc fzero) = refl
orth₃₂ₗ126 (fsuc fzero) fzero = refl
orth₃₂ₗ126 (fsuc fzero) (fsuc fzero) = refl

--   叶 127: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ127 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ9 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ127 fzero fzero = refl
orth₃₂ₗ127 fzero (fsuc fzero) = refl
orth₃₂ₗ127 (fsuc fzero) fzero = refl
orth₃₂ₗ127 (fsuc fzero) (fsuc fzero) = refl

--   叶 128: 路径 (10, 0, 0, 0, 0, 0), 选格 [1, 2, 3, 4, 5], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ128 : Fin 5 → Fin 6
M₃₂ₗ128 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ128 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ128 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ128 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ128 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ128 : Fin 5 → Fin 1
s₃₂ₗ128 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ128-inj : ∀ q q′ → M₃₂ₗ128 q ≡ M₃₂ₗ128 q′ → q ≡ q′
M₃₂ₗ128-inj fzero fzero refl = refl
M₃₂ₗ128-inj fzero (fsuc fzero) ()
M₃₂ₗ128-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ128-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ128-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ128-inj (fsuc fzero) fzero ()
M₃₂ₗ128-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ128-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ128-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ128-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ128-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ128-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ128-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ128-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ128-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ128-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ128-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ128-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ128-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ128-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ128-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ128-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ128-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ128-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ128-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 129: 路径 (10, 1, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ129 : Fin 5 → Fin 7
M₃₂ₗ129 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ129 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ129 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ129 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ129 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ129 : Fin 5 → Fin 1
s₃₂ₗ129 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ129-inj : ∀ q q′ → M₃₂ₗ129 q ≡ M₃₂ₗ129 q′ → q ≡ q′
M₃₂ₗ129-inj fzero fzero refl = refl
M₃₂ₗ129-inj fzero (fsuc fzero) ()
M₃₂ₗ129-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ129-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ129-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ129-inj (fsuc fzero) fzero ()
M₃₂ₗ129-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ129-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ129-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ129-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ129-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ129-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ129-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ129-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ129-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ129-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ129-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ129-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ129-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ129-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ129-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ129-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ129-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ129-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ129-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 130: 路径 (10, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ130 : Fin 2 → Fin 1
s₃₂ₗ130 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 131: 路径 (10, 2), 选格 [1], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ131 : Fin 1 → Fin 1
s₃₂ₗ131 = (λ { fzero → fzero })

--   叶 132: 路径 (10, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ132 : Fin 1 → Fin 1
s₃₂ₗ132 = (λ { fzero → fzero })

--   叶 133: 路径 (10, 4, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ133 : Fin 5 → Fin 7
M₃₂ₗ133 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ133 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ133 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ133 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ133 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ133 : Fin 5 → Fin 1
s₃₂ₗ133 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ133-inj : ∀ q q′ → M₃₂ₗ133 q ≡ M₃₂ₗ133 q′ → q ≡ q′
M₃₂ₗ133-inj fzero fzero refl = refl
M₃₂ₗ133-inj fzero (fsuc fzero) ()
M₃₂ₗ133-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ133-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ133-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ133-inj (fsuc fzero) fzero ()
M₃₂ₗ133-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ133-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ133-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ133-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ133-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ133-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ133-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ133-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ133-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ133-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ133-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ133-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ133-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ133-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ133-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ133-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ133-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ133-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ133-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 134: 路径 (10, 4, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ134 : Fin 5 → Fin 8
M₃₂ₗ134 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ134 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ134 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ134 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ134 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ134 : Fin 5 → Fin 1
s₃₂ₗ134 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ134-inj : ∀ q q′ → M₃₂ₗ134 q ≡ M₃₂ₗ134 q′ → q ≡ q′
M₃₂ₗ134-inj fzero fzero refl = refl
M₃₂ₗ134-inj fzero (fsuc fzero) ()
M₃₂ₗ134-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ134-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ134-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ134-inj (fsuc fzero) fzero ()
M₃₂ₗ134-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ134-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ134-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ134-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ134-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ134-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ134-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ134-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ134-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ134-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ134-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ134-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ134-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ134-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ134-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ134-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ134-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ134-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ134-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 135: 路径 (10, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ135 : Fin 2 → Fin 1
s₃₂ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 136: 路径 (10, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ136 : Fin 1 → Fin 1
s₃₂ₗ136 = (λ { fzero → fzero })

--   叶 137: 路径 (10, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ137 : Fin 1 → Fin 1
s₃₂ₗ137 = (λ { fzero → fzero })

--   叶 138: 路径 (10, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ138 : Fin 2 → Fin 1
s₃₂ₗ138 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 139: 路径 (10, 5), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ139 : Fin 1 → Fin 3 → Trit
A₃₂ₗ139 fzero = vec₃ T₁ T₁ T₁
orth₃₂ₗ139 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ139 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ139 fzero fzero = refl
orth₃₂ₗ139 fzero (fsuc fzero) = refl
hyp₃₂ₗ139 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ139 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ139 = line-bound≡ B₃₂ A₃₂ₗ139 9 refl

--   叶 140: 路径 (10, 6), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ140 : Fin 1 → Fin 3 → Trit
A₃₂ₗ140 fzero = vec₃ T₂ T₁ T₁
orth₃₂ₗ140 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ140 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ140 fzero fzero = refl
orth₃₂ₗ140 fzero (fsuc fzero) = refl
hyp₃₂ₗ140 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ140 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ140 = line-bound≡ B₃₂ A₃₂ₗ140 9 refl

--   叶 141: 路径 (10, 7, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ141 : Fin 5 → Fin 7
M₃₂ₗ141 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ141 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ141 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ141 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ141 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ141 : Fin 5 → Fin 1
s₃₂ₗ141 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ141-inj : ∀ q q′ → M₃₂ₗ141 q ≡ M₃₂ₗ141 q′ → q ≡ q′
M₃₂ₗ141-inj fzero fzero refl = refl
M₃₂ₗ141-inj fzero (fsuc fzero) ()
M₃₂ₗ141-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ141-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ141-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ141-inj (fsuc fzero) fzero ()
M₃₂ₗ141-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ141-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ141-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ141-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ141-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ141-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ141-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ141-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ141-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ141-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ141-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ141-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ141-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ141-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ141-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ141-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ141-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ141-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ141-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 142: 路径 (10, 7, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ142 : Fin 5 → Fin 8
M₃₂ₗ142 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ142 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ142 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ142 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ142 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ142 : Fin 5 → Fin 1
s₃₂ₗ142 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ142-inj : ∀ q q′ → M₃₂ₗ142 q ≡ M₃₂ₗ142 q′ → q ≡ q′
M₃₂ₗ142-inj fzero fzero refl = refl
M₃₂ₗ142-inj fzero (fsuc fzero) ()
M₃₂ₗ142-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ142-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ142-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ142-inj (fsuc fzero) fzero ()
M₃₂ₗ142-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ142-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ142-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ142-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ142-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ142-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ142-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ142-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ142-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ142-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ142-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ142-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ142-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ142-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ142-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ142-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ142-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ142-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ142-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 143: 路径 (10, 7, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ143 : Fin 2 → Fin 1
s₃₂ₗ143 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 144: 路径 (10, 7, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ144 : Fin 1 → Fin 1
s₃₂ₗ144 = (λ { fzero → fzero })

--   叶 145: 路径 (10, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ145 : Fin 1 → Fin 1
s₃₂ₗ145 = (λ { fzero → fzero })

--   叶 146: 路径 (10, 7, 4, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ146 : Fin 5 → Fin 8
M₃₂ₗ146 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ146 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ146 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ146 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ146 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ146 : Fin 5 → Fin 1
s₃₂ₗ146 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ146-inj : ∀ q q′ → M₃₂ₗ146 q ≡ M₃₂ₗ146 q′ → q ≡ q′
M₃₂ₗ146-inj fzero fzero refl = refl
M₃₂ₗ146-inj fzero (fsuc fzero) ()
M₃₂ₗ146-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ146-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ146-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ146-inj (fsuc fzero) fzero ()
M₃₂ₗ146-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ146-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ146-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ146-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ146-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ146-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ146-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ146-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ146-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ146-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ146-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ146-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ146-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ146-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ146-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ146-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ146-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ146-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ146-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 147: 路径 (10, 7, 4, 1, 0, 0, 0, 0, 0), 选格 [4, 5, 6, 7, 8], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ147 : Fin 5 → Fin 9
M₃₂ₗ147 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ147 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ147 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ147 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ147 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ147 : Fin 5 → Fin 1
s₃₂ₗ147 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ147-inj : ∀ q q′ → M₃₂ₗ147 q ≡ M₃₂ₗ147 q′ → q ≡ q′
M₃₂ₗ147-inj fzero fzero refl = refl
M₃₂ₗ147-inj fzero (fsuc fzero) ()
M₃₂ₗ147-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ147-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ147-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ147-inj (fsuc fzero) fzero ()
M₃₂ₗ147-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ147-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ147-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ147-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ147-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ147-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ147-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ147-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ147-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ147-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ147-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ147-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ147-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ147-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ147-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ147-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ147-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ147-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ147-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 148: 路径 (10, 7, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ148 : Fin 2 → Fin 1
s₃₂ₗ148 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 149: 路径 (10, 7, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ149 : Fin 1 → Fin 1
s₃₂ₗ149 = (λ { fzero → fzero })

--   叶 150: 路径 (10, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ150 : Fin 1 → Fin 1
s₃₂ₗ150 = (λ { fzero → fzero })

--   叶 151: 路径 (10, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ151 : Fin 2 → Fin 1
s₃₂ₗ151 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 152: 路径 (10, 7, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ152 : Fin 1 → Fin 3 → Trit
A₃₂ₗ152 fzero = vec₃ T₁ T₁ T₁
orth₃₂ₗ152 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ152 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ152 fzero fzero = refl
orth₃₂ₗ152 fzero (fsuc fzero) = refl
hyp₃₂ₗ152 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ152 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ152 = line-bound≡ B₃₂ A₃₂ₗ152 9 refl

--   叶 153: 路径 (10, 7, 6), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ153 : Fin 1 → Fin 3 → Trit
A₃₂ₗ153 fzero = vec₃ T₂ T₁ T₁
orth₃₂ₗ153 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ153 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ153 fzero fzero = refl
orth₃₂ₗ153 fzero (fsuc fzero) = refl
hyp₃₂ₗ153 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ153 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ153 = line-bound≡ B₃₂ A₃₂ₗ153 9 refl

--   叶 154: 路径 (10, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ154 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ7 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ154 fzero fzero = refl
orth₃₂ₗ154 fzero (fsuc fzero) = refl
orth₃₂ₗ154 (fsuc fzero) fzero = refl
orth₃₂ₗ154 (fsuc fzero) (fsuc fzero) = refl

--   叶 155: 路径 (10, 8), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ155 : Fin 1 → Fin 3 → Trit
A₃₂ₗ155 fzero = vec₃ T₂ T₁ T₁
orth₃₂ₗ155 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ155 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ155 fzero fzero = refl
orth₃₂ₗ155 fzero (fsuc fzero) = refl
hyp₃₂ₗ155 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ155 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ155 = line-bound≡ B₃₂ A₃₂ₗ155 9 refl

--   叶 156: 路径 (10, 9), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ156 : Fin 1 → Fin 3 → Trit
A₃₂ₗ156 fzero = vec₃ T₁ T₁ T₁
orth₃₂ₗ156 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ156 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ156 fzero fzero = refl
orth₃₂ₗ156 fzero (fsuc fzero) = refl
hyp₃₂ₗ156 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ156 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ156 = line-bound≡ B₃₂ A₃₂ₗ156 9 refl

--   叶 157: 路径 (10, 10), 选格 [0, 1], 平面, 块 10; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ157 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ10 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ157 fzero fzero = refl
orth₃₂ₗ157 fzero (fsuc fzero) = refl
orth₃₂ₗ157 (fsuc fzero) fzero = refl
orth₃₂ₗ157 (fsuc fzero) (fsuc fzero) = refl

--   叶 158: 路径 (11, 0, 0, 0, 0, 0), 选格 [1, 2, 3, 4, 5], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ158 : Fin 5 → Fin 6
M₃₂ₗ158 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ158 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ158 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ158 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ158 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ158 : Fin 5 → Fin 1
s₃₂ₗ158 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ158-inj : ∀ q q′ → M₃₂ₗ158 q ≡ M₃₂ₗ158 q′ → q ≡ q′
M₃₂ₗ158-inj fzero fzero refl = refl
M₃₂ₗ158-inj fzero (fsuc fzero) ()
M₃₂ₗ158-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ158-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ158-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ158-inj (fsuc fzero) fzero ()
M₃₂ₗ158-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ158-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ158-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ158-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ158-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ158-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ158-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ158-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ158-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ158-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ158-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ158-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ158-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ158-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ158-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ158-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ158-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ158-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ158-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 159: 路径 (11, 1, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ159 : Fin 5 → Fin 7
M₃₂ₗ159 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ159 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ159 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ159 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ159 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ159 : Fin 5 → Fin 1
s₃₂ₗ159 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ159-inj : ∀ q q′ → M₃₂ₗ159 q ≡ M₃₂ₗ159 q′ → q ≡ q′
M₃₂ₗ159-inj fzero fzero refl = refl
M₃₂ₗ159-inj fzero (fsuc fzero) ()
M₃₂ₗ159-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ159-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ159-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ159-inj (fsuc fzero) fzero ()
M₃₂ₗ159-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ159-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ159-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ159-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ159-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ159-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ159-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ159-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ159-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ159-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ159-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ159-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ159-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ159-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ159-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ159-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ159-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ159-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ159-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 160: 路径 (11, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ160 : Fin 2 → Fin 1
s₃₂ₗ160 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 161: 路径 (11, 2), 选格 [1], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ161 : Fin 1 → Fin 1
s₃₂ₗ161 = (λ { fzero → fzero })

--   叶 162: 路径 (11, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ162 : Fin 1 → Fin 1
s₃₂ₗ162 = (λ { fzero → fzero })

--   叶 163: 路径 (11, 4), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ163 : Fin 1 → Fin 3 → Trit
A₃₂ₗ163 fzero = vec₃ T₂ T₁ T₀
orth₃₂ₗ163 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ163 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ163 fzero fzero = refl
orth₃₂ₗ163 fzero (fsuc fzero) = refl
hyp₃₂ₗ163 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ163 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ163 = line-bound≡ B₃₂ A₃₂ₗ163 9 refl

--   叶 164: 路径 (11, 5, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ164 : Fin 5 → Fin 7
M₃₂ₗ164 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ164 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ164 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ164 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ164 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ164 : Fin 5 → Fin 1
s₃₂ₗ164 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ164-inj : ∀ q q′ → M₃₂ₗ164 q ≡ M₃₂ₗ164 q′ → q ≡ q′
M₃₂ₗ164-inj fzero fzero refl = refl
M₃₂ₗ164-inj fzero (fsuc fzero) ()
M₃₂ₗ164-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ164-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ164-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ164-inj (fsuc fzero) fzero ()
M₃₂ₗ164-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ164-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ164-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ164-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ164-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ164-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ164-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ164-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ164-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ164-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ164-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ164-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ164-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ164-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ164-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ164-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ164-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ164-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ164-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 165: 路径 (11, 5, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ165 : Fin 5 → Fin 8
M₃₂ₗ165 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ165 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ165 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ165 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ165 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ165 : Fin 5 → Fin 1
s₃₂ₗ165 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ165-inj : ∀ q q′ → M₃₂ₗ165 q ≡ M₃₂ₗ165 q′ → q ≡ q′
M₃₂ₗ165-inj fzero fzero refl = refl
M₃₂ₗ165-inj fzero (fsuc fzero) ()
M₃₂ₗ165-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ165-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ165-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ165-inj (fsuc fzero) fzero ()
M₃₂ₗ165-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ165-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ165-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ165-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ165-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ165-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ165-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ165-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ165-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ165-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ165-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ165-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ165-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ165-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ165-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ165-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ165-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ165-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ165-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 166: 路径 (11, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ166 : Fin 2 → Fin 1
s₃₂ₗ166 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 167: 路径 (11, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ167 : Fin 1 → Fin 1
s₃₂ₗ167 = (λ { fzero → fzero })

--   叶 168: 路径 (11, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ168 : Fin 1 → Fin 1
s₃₂ₗ168 = (λ { fzero → fzero })

--   叶 169: 路径 (11, 5, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ169 : Fin 1 → Fin 3 → Trit
A₃₂ₗ169 fzero = vec₃ T₂ T₁ T₀
orth₃₂ₗ169 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ169 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ169 fzero fzero = refl
orth₃₂ₗ169 fzero (fsuc fzero) = refl
hyp₃₂ₗ169 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ169 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ169 = line-bound≡ B₃₂ A₃₂ₗ169 9 refl

--   叶 170: 路径 (11, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ170 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ5 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ170 fzero fzero = refl
orth₃₂ₗ170 fzero (fsuc fzero) = refl
orth₃₂ₗ170 (fsuc fzero) fzero = refl
orth₃₂ₗ170 (fsuc fzero) (fsuc fzero) = refl

--   叶 171: 路径 (11, 6), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ171 : Fin 1 → Fin 3 → Trit
A₃₂ₗ171 fzero = vec₃ T₂ T₂ T₁
orth₃₂ₗ171 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ171 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ171 fzero fzero = refl
orth₃₂ₗ171 fzero (fsuc fzero) = refl
hyp₃₂ₗ171 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ171 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ171 = line-bound≡ B₃₂ A₃₂ₗ171 9 refl

--   叶 172: 路径 (11, 7), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ172 : Fin 1 → Fin 3 → Trit
A₃₂ₗ172 fzero = vec₃ T₂ T₂ T₁
orth₃₂ₗ172 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ172 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ172 fzero fzero = refl
orth₃₂ₗ172 fzero (fsuc fzero) = refl
hyp₃₂ₗ172 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ172 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ172 = line-bound≡ B₃₂ A₃₂ₗ172 9 refl

--   叶 173: 路径 (11, 8, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ173 : Fin 5 → Fin 7
M₃₂ₗ173 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ173 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ173 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ173 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ173 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ173 : Fin 5 → Fin 1
s₃₂ₗ173 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ173-inj : ∀ q q′ → M₃₂ₗ173 q ≡ M₃₂ₗ173 q′ → q ≡ q′
M₃₂ₗ173-inj fzero fzero refl = refl
M₃₂ₗ173-inj fzero (fsuc fzero) ()
M₃₂ₗ173-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ173-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ173-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ173-inj (fsuc fzero) fzero ()
M₃₂ₗ173-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ173-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ173-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ173-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ173-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ173-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ173-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ173-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ173-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ173-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ173-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ173-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ173-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ173-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ173-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ173-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ173-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ173-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ173-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 174: 路径 (11, 8, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ174 : Fin 5 → Fin 8
M₃₂ₗ174 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ174 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ174 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ174 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ174 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ174 : Fin 5 → Fin 1
s₃₂ₗ174 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ174-inj : ∀ q q′ → M₃₂ₗ174 q ≡ M₃₂ₗ174 q′ → q ≡ q′
M₃₂ₗ174-inj fzero fzero refl = refl
M₃₂ₗ174-inj fzero (fsuc fzero) ()
M₃₂ₗ174-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ174-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ174-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ174-inj (fsuc fzero) fzero ()
M₃₂ₗ174-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ174-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ174-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ174-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ174-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ174-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ174-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ174-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ174-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ174-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ174-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ174-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ174-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ174-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ174-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ174-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ174-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ174-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ174-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 175: 路径 (11, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ175 : Fin 2 → Fin 1
s₃₂ₗ175 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 176: 路径 (11, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ176 : Fin 1 → Fin 1
s₃₂ₗ176 = (λ { fzero → fzero })

--   叶 177: 路径 (11, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ177 : Fin 1 → Fin 1
s₃₂ₗ177 = (λ { fzero → fzero })

--   叶 178: 路径 (11, 8, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ178 : Fin 1 → Fin 3 → Trit
A₃₂ₗ178 fzero = vec₃ T₂ T₁ T₀
orth₃₂ₗ178 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ178 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ178 fzero fzero = refl
orth₃₂ₗ178 fzero (fsuc fzero) = refl
hyp₃₂ₗ178 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ178 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ178 = line-bound≡ B₃₂ A₃₂ₗ178 9 refl

--   叶 179: 路径 (11, 8, 5, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ179 : Fin 5 → Fin 8
M₃₂ₗ179 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ179 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ179 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ179 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ179 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ179 : Fin 5 → Fin 1
s₃₂ₗ179 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ179-inj : ∀ q q′ → M₃₂ₗ179 q ≡ M₃₂ₗ179 q′ → q ≡ q′
M₃₂ₗ179-inj fzero fzero refl = refl
M₃₂ₗ179-inj fzero (fsuc fzero) ()
M₃₂ₗ179-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ179-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ179-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ179-inj (fsuc fzero) fzero ()
M₃₂ₗ179-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ179-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ179-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ179-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ179-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ179-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ179-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ179-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ179-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ179-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ179-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ179-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ179-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ179-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ179-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ179-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ179-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ179-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ179-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 180: 路径 (11, 8, 5, 1, 0, 0, 0, 0, 0), 选格 [4, 5, 6, 7, 8], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ180 : Fin 5 → Fin 9
M₃₂ₗ180 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ180 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ180 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ180 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ180 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ180 : Fin 5 → Fin 1
s₃₂ₗ180 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ180-inj : ∀ q q′ → M₃₂ₗ180 q ≡ M₃₂ₗ180 q′ → q ≡ q′
M₃₂ₗ180-inj fzero fzero refl = refl
M₃₂ₗ180-inj fzero (fsuc fzero) ()
M₃₂ₗ180-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ180-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ180-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ180-inj (fsuc fzero) fzero ()
M₃₂ₗ180-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ180-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ180-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ180-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ180-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ180-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ180-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ180-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ180-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ180-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ180-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ180-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ180-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ180-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ180-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ180-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ180-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ180-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ180-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 181: 路径 (11, 8, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ181 : Fin 2 → Fin 1
s₃₂ₗ181 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 182: 路径 (11, 8, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ182 : Fin 1 → Fin 1
s₃₂ₗ182 = (λ { fzero → fzero })

--   叶 183: 路径 (11, 8, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ183 : Fin 1 → Fin 1
s₃₂ₗ183 = (λ { fzero → fzero })

--   叶 184: 路径 (11, 8, 5, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ184 : Fin 1 → Fin 3 → Trit
A₃₂ₗ184 fzero = vec₃ T₂ T₁ T₀
orth₃₂ₗ184 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ184 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₂ₗ184 fzero fzero = refl
orth₃₂ₗ184 fzero (fsuc fzero) = refl
hyp₃₂ₗ184 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ184 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ184 = line-bound≡ B₃₂ A₃₂ₗ184 9 refl

--   叶 185: 路径 (11, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ185 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ5 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ185 fzero fzero = refl
orth₃₂ₗ185 fzero (fsuc fzero) = refl
orth₃₂ₗ185 (fsuc fzero) fzero = refl
orth₃₂ₗ185 (fsuc fzero) (fsuc fzero) = refl

--   叶 186: 路径 (11, 8, 6), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ186 : Fin 1 → Fin 3 → Trit
A₃₂ₗ186 fzero = vec₃ T₂ T₂ T₁
orth₃₂ₗ186 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ186 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ186 fzero fzero = refl
orth₃₂ₗ186 fzero (fsuc fzero) = refl
hyp₃₂ₗ186 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ186 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ186 = line-bound≡ B₃₂ A₃₂ₗ186 9 refl

--   叶 187: 路径 (11, 8, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ187 : Fin 1 → Fin 3 → Trit
A₃₂ₗ187 fzero = vec₃ T₂ T₂ T₁
orth₃₂ₗ187 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ187 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ187 fzero fzero = refl
orth₃₂ₗ187 fzero (fsuc fzero) = refl
hyp₃₂ₗ187 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ187 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ187 = line-bound≡ B₃₂ A₃₂ₗ187 9 refl

--   叶 188: 路径 (11, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ188 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ8 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ188 fzero fzero = refl
orth₃₂ₗ188 fzero (fsuc fzero) = refl
orth₃₂ₗ188 (fsuc fzero) fzero = refl
orth₃₂ₗ188 (fsuc fzero) (fsuc fzero) = refl

--   叶 189: 路径 (11, 9), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ189 : Fin 1 → Fin 3 → Trit
A₃₂ₗ189 fzero = vec₃ T₂ T₁ T₀
orth₃₂ₗ189 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ189 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ189 fzero fzero = refl
orth₃₂ₗ189 fzero (fsuc fzero) = refl
hyp₃₂ₗ189 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ189 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ189 = line-bound≡ B₃₂ A₃₂ₗ189 9 refl

--   叶 190: 路径 (11, 10, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ190 : Fin 5 → Fin 7
M₃₂ₗ190 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ190 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ190 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ190 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ190 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ190 : Fin 5 → Fin 1
s₃₂ₗ190 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ190-inj : ∀ q q′ → M₃₂ₗ190 q ≡ M₃₂ₗ190 q′ → q ≡ q′
M₃₂ₗ190-inj fzero fzero refl = refl
M₃₂ₗ190-inj fzero (fsuc fzero) ()
M₃₂ₗ190-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ190-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ190-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ190-inj (fsuc fzero) fzero ()
M₃₂ₗ190-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ190-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ190-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ190-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ190-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ190-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ190-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ190-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ190-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ190-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ190-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ190-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ190-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ190-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ190-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ190-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ190-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ190-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ190-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 191: 路径 (11, 10, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ191 : Fin 5 → Fin 8
M₃₂ₗ191 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ191 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ191 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ191 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ191 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ191 : Fin 5 → Fin 1
s₃₂ₗ191 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ191-inj : ∀ q q′ → M₃₂ₗ191 q ≡ M₃₂ₗ191 q′ → q ≡ q′
M₃₂ₗ191-inj fzero fzero refl = refl
M₃₂ₗ191-inj fzero (fsuc fzero) ()
M₃₂ₗ191-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ191-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ191-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ191-inj (fsuc fzero) fzero ()
M₃₂ₗ191-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ191-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ191-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ191-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ191-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ191-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ191-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ191-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ191-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ191-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ191-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ191-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ191-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ191-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ191-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ191-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ191-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ191-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ191-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 192: 路径 (11, 10, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ192 : Fin 2 → Fin 1
s₃₂ₗ192 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 193: 路径 (11, 10, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ193 : Fin 1 → Fin 1
s₃₂ₗ193 = (λ { fzero → fzero })

--   叶 194: 路径 (11, 10, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ194 : Fin 1 → Fin 1
s₃₂ₗ194 = (λ { fzero → fzero })

--   叶 195: 路径 (11, 10, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ195 : Fin 1 → Fin 3 → Trit
A₃₂ₗ195 fzero = vec₃ T₂ T₁ T₀
orth₃₂ₗ195 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ195 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ195 fzero fzero = refl
orth₃₂ₗ195 fzero (fsuc fzero) = refl
hyp₃₂ₗ195 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ195 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ195 = line-bound≡ B₃₂ A₃₂ₗ195 9 refl

--   叶 196: 路径 (11, 10, 5), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ196 : Fin 1 → Fin 3 → Trit
A₃₂ₗ196 fzero = vec₃ T₁ T₁ T₁
orth₃₂ₗ196 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ196 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ196 fzero fzero = refl
orth₃₂ₗ196 fzero (fsuc fzero) = refl
hyp₃₂ₗ196 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ196 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ196 = line-bound≡ B₃₂ A₃₂ₗ196 9 refl

--   叶 197: 路径 (11, 10, 6), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ197 : Fin 1 → Fin 3 → Trit
A₃₂ₗ197 fzero = vec₃ T₂ T₂ T₁
orth₃₂ₗ197 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ197 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ197 fzero fzero = refl
orth₃₂ₗ197 fzero (fsuc fzero) = refl
hyp₃₂ₗ197 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ197 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ197 = line-bound≡ B₃₂ A₃₂ₗ197 9 refl

--   叶 198: 路径 (11, 10, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ198 : Fin 1 → Fin 3 → Trit
A₃₂ₗ198 fzero = vec₃ T₂ T₂ T₁
orth₃₂ₗ198 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ198 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ198 fzero fzero = refl
orth₃₂ₗ198 fzero (fsuc fzero) = refl
hyp₃₂ₗ198 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ198 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ198 = line-bound≡ B₃₂ A₃₂ₗ198 9 refl

--   叶 199: 路径 (11, 10, 8), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ199 : Fin 1 → Fin 3 → Trit
A₃₂ₗ199 fzero = vec₃ T₂ T₁ T₁
orth₃₂ₗ199 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ199 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ199 fzero fzero = refl
orth₃₂ₗ199 fzero (fsuc fzero) = refl
hyp₃₂ₗ199 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ199 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ199 = line-bound≡ B₃₂ A₃₂ₗ199 9 refl

--   叶 200: 路径 (11, 10, 9), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ200 : Fin 1 → Fin 3 → Trit
A₃₂ₗ200 fzero = vec₃ T₂ T₁ T₀
orth₃₂ₗ200 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ200 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ200 fzero fzero = refl
orth₃₂ₗ200 fzero (fsuc fzero) = refl
hyp₃₂ₗ200 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ200 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ200 = line-bound≡ B₃₂ A₃₂ₗ200 9 refl

--   叶 201: 路径 (11, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ201 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ10 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ201 fzero fzero = refl
orth₃₂ₗ201 fzero (fsuc fzero) = refl
orth₃₂ₗ201 (fsuc fzero) fzero = refl
orth₃₂ₗ201 (fsuc fzero) (fsuc fzero) = refl

--   叶 202: 路径 (11, 11), 选格 [0, 1], 平面, 块 11; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ202 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ11 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ202 fzero fzero = refl
orth₃₂ₗ202 fzero (fsuc fzero) = refl
orth₃₂ₗ202 (fsuc fzero) fzero = refl
orth₃₂ₗ202 (fsuc fzero) (fsuc fzero) = refl

--   叶 203: 路径 (12, 0, 0, 0, 0, 0), 选格 [1, 2, 3, 4, 5], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ203 : Fin 5 → Fin 6
M₃₂ₗ203 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ203 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ203 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ203 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ203 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ203 : Fin 5 → Fin 1
s₃₂ₗ203 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ203-inj : ∀ q q′ → M₃₂ₗ203 q ≡ M₃₂ₗ203 q′ → q ≡ q′
M₃₂ₗ203-inj fzero fzero refl = refl
M₃₂ₗ203-inj fzero (fsuc fzero) ()
M₃₂ₗ203-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ203-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ203-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ203-inj (fsuc fzero) fzero ()
M₃₂ₗ203-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ203-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ203-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ203-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ203-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ203-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ203-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ203-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ203-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ203-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ203-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ203-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ203-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ203-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ203-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ203-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ203-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ203-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ203-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 204: 路径 (12, 1, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ204 : Fin 5 → Fin 7
M₃₂ₗ204 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ204 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ204 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ204 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ204 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ204 : Fin 5 → Fin 1
s₃₂ₗ204 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ204-inj : ∀ q q′ → M₃₂ₗ204 q ≡ M₃₂ₗ204 q′ → q ≡ q′
M₃₂ₗ204-inj fzero fzero refl = refl
M₃₂ₗ204-inj fzero (fsuc fzero) ()
M₃₂ₗ204-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ204-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ204-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ204-inj (fsuc fzero) fzero ()
M₃₂ₗ204-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ204-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ204-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ204-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ204-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ204-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ204-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ204-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ204-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ204-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ204-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ204-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ204-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ204-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ204-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ204-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ204-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ204-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ204-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 205: 路径 (12, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ205 : Fin 2 → Fin 1
s₃₂ₗ205 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 206: 路径 (12, 2), 选格 [1], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ206 : Fin 1 → Fin 1
s₃₂ₗ206 = (λ { fzero → fzero })

--   叶 207: 路径 (12, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ207 : Fin 1 → Fin 1
s₃₂ₗ207 = (λ { fzero → fzero })

--   叶 208: 路径 (12, 4), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ208 : Fin 1 → Fin 3 → Trit
A₃₂ₗ208 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ208 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ208 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ208 fzero fzero = refl
orth₃₂ₗ208 fzero (fsuc fzero) = refl
hyp₃₂ₗ208 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ208 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ208 = line-bound≡ B₃₂ A₃₂ₗ208 9 refl

--   叶 209: 路径 (12, 5), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ209 : Fin 1 → Fin 3 → Trit
A₃₂ₗ209 fzero = vec₃ T₁ T₂ T₁
orth₃₂ₗ209 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ209 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ209 fzero fzero = refl
orth₃₂ₗ209 fzero (fsuc fzero) = refl
hyp₃₂ₗ209 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ209 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ209 = line-bound≡ B₃₂ A₃₂ₗ209 9 refl

--   叶 210: 路径 (12, 6, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ210 : Fin 5 → Fin 7
M₃₂ₗ210 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ210 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ210 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ210 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ210 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ210 : Fin 5 → Fin 1
s₃₂ₗ210 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ210-inj : ∀ q q′ → M₃₂ₗ210 q ≡ M₃₂ₗ210 q′ → q ≡ q′
M₃₂ₗ210-inj fzero fzero refl = refl
M₃₂ₗ210-inj fzero (fsuc fzero) ()
M₃₂ₗ210-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ210-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ210-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ210-inj (fsuc fzero) fzero ()
M₃₂ₗ210-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ210-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ210-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ210-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ210-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ210-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ210-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ210-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ210-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ210-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ210-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ210-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ210-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ210-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ210-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ210-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ210-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ210-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ210-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 211: 路径 (12, 6, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ211 : Fin 5 → Fin 8
M₃₂ₗ211 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ211 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ211 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ211 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ211 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ211 : Fin 5 → Fin 1
s₃₂ₗ211 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ211-inj : ∀ q q′ → M₃₂ₗ211 q ≡ M₃₂ₗ211 q′ → q ≡ q′
M₃₂ₗ211-inj fzero fzero refl = refl
M₃₂ₗ211-inj fzero (fsuc fzero) ()
M₃₂ₗ211-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ211-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ211-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ211-inj (fsuc fzero) fzero ()
M₃₂ₗ211-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ211-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ211-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ211-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ211-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ211-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ211-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ211-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ211-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ211-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ211-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ211-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ211-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ211-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ211-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ211-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ211-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ211-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ211-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 212: 路径 (12, 6, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ212 : Fin 2 → Fin 1
s₃₂ₗ212 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 213: 路径 (12, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ213 : Fin 1 → Fin 1
s₃₂ₗ213 = (λ { fzero → fzero })

--   叶 214: 路径 (12, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ214 : Fin 1 → Fin 1
s₃₂ₗ214 = (λ { fzero → fzero })

--   叶 215: 路径 (12, 6, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ215 : Fin 1 → Fin 3 → Trit
A₃₂ₗ215 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ215 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ215 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ215 fzero fzero = refl
orth₃₂ₗ215 fzero (fsuc fzero) = refl
hyp₃₂ₗ215 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ215 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ215 = line-bound≡ B₃₂ A₃₂ₗ215 9 refl

--   叶 216: 路径 (12, 6, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ216 : Fin 1 → Fin 3 → Trit
A₃₂ₗ216 fzero = vec₃ T₁ T₂ T₁
orth₃₂ₗ216 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ216 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ216 fzero fzero = refl
orth₃₂ₗ216 fzero (fsuc fzero) = refl
hyp₃₂ₗ216 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ216 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ216 = line-bound≡ B₃₂ A₃₂ₗ216 9 refl

--   叶 217: 路径 (12, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ217 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ6 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ217 fzero fzero = refl
orth₃₂ₗ217 fzero (fsuc fzero) = refl
orth₃₂ₗ217 (fsuc fzero) fzero = refl
orth₃₂ₗ217 (fsuc fzero) (fsuc fzero) = refl

--   叶 218: 路径 (12, 7), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ218 : Fin 1 → Fin 3 → Trit
A₃₂ₗ218 fzero = vec₃ T₁ T₂ T₁
orth₃₂ₗ218 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ218 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ218 fzero fzero = refl
orth₃₂ₗ218 fzero (fsuc fzero) = refl
hyp₃₂ₗ218 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ218 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ218 = line-bound≡ B₃₂ A₃₂ₗ218 9 refl

--   叶 219: 路径 (12, 8), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ219 : Fin 1 → Fin 3 → Trit
A₃₂ₗ219 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ219 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ219 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ219 fzero fzero = refl
orth₃₂ₗ219 fzero (fsuc fzero) = refl
hyp₃₂ₗ219 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ219 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ219 = line-bound≡ B₃₂ A₃₂ₗ219 9 refl

--   叶 220: 路径 (12, 9, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ220 : Fin 5 → Fin 7
M₃₂ₗ220 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ220 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ220 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ220 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ220 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ220 : Fin 5 → Fin 1
s₃₂ₗ220 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ220-inj : ∀ q q′ → M₃₂ₗ220 q ≡ M₃₂ₗ220 q′ → q ≡ q′
M₃₂ₗ220-inj fzero fzero refl = refl
M₃₂ₗ220-inj fzero (fsuc fzero) ()
M₃₂ₗ220-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ220-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ220-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ220-inj (fsuc fzero) fzero ()
M₃₂ₗ220-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ220-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ220-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ220-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ220-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ220-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ220-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ220-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ220-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ220-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ220-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ220-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ220-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ220-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ220-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ220-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ220-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ220-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ220-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 221: 路径 (12, 9, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ221 : Fin 5 → Fin 8
M₃₂ₗ221 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ221 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ221 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ221 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ221 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ221 : Fin 5 → Fin 1
s₃₂ₗ221 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ221-inj : ∀ q q′ → M₃₂ₗ221 q ≡ M₃₂ₗ221 q′ → q ≡ q′
M₃₂ₗ221-inj fzero fzero refl = refl
M₃₂ₗ221-inj fzero (fsuc fzero) ()
M₃₂ₗ221-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ221-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ221-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ221-inj (fsuc fzero) fzero ()
M₃₂ₗ221-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ221-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ221-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ221-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ221-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ221-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ221-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ221-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ221-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ221-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ221-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ221-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ221-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ221-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ221-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ221-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ221-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ221-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ221-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 222: 路径 (12, 9, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ222 : Fin 2 → Fin 1
s₃₂ₗ222 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 223: 路径 (12, 9, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ223 : Fin 1 → Fin 1
s₃₂ₗ223 = (λ { fzero → fzero })

--   叶 224: 路径 (12, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ224 : Fin 1 → Fin 1
s₃₂ₗ224 = (λ { fzero → fzero })

--   叶 225: 路径 (12, 9, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ225 : Fin 1 → Fin 3 → Trit
A₃₂ₗ225 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ225 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ225 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ225 fzero fzero = refl
orth₃₂ₗ225 fzero (fsuc fzero) = refl
hyp₃₂ₗ225 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ225 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ225 = line-bound≡ B₃₂ A₃₂ₗ225 9 refl

--   叶 226: 路径 (12, 9, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ226 : Fin 1 → Fin 3 → Trit
A₃₂ₗ226 fzero = vec₃ T₁ T₂ T₁
orth₃₂ₗ226 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ226 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ226 fzero fzero = refl
orth₃₂ₗ226 fzero (fsuc fzero) = refl
hyp₃₂ₗ226 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ226 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ226 = line-bound≡ B₃₂ A₃₂ₗ226 9 refl

--   叶 227: 路径 (12, 9, 6, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ227 : Fin 5 → Fin 8
M₃₂ₗ227 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ227 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ227 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ227 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ227 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ227 : Fin 5 → Fin 1
s₃₂ₗ227 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ227-inj : ∀ q q′ → M₃₂ₗ227 q ≡ M₃₂ₗ227 q′ → q ≡ q′
M₃₂ₗ227-inj fzero fzero refl = refl
M₃₂ₗ227-inj fzero (fsuc fzero) ()
M₃₂ₗ227-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ227-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ227-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ227-inj (fsuc fzero) fzero ()
M₃₂ₗ227-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ227-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ227-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ227-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ227-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ227-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ227-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ227-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ227-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ227-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ227-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ227-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ227-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ227-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ227-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ227-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ227-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ227-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ227-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 228: 路径 (12, 9, 6, 1, 0, 0, 0, 0, 0), 选格 [4, 5, 6, 7, 8], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ228 : Fin 5 → Fin 9
M₃₂ₗ228 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ228 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ228 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ228 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ228 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ228 : Fin 5 → Fin 1
s₃₂ₗ228 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ228-inj : ∀ q q′ → M₃₂ₗ228 q ≡ M₃₂ₗ228 q′ → q ≡ q′
M₃₂ₗ228-inj fzero fzero refl = refl
M₃₂ₗ228-inj fzero (fsuc fzero) ()
M₃₂ₗ228-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ228-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ228-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ228-inj (fsuc fzero) fzero ()
M₃₂ₗ228-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ228-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ228-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ228-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ228-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ228-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ228-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ228-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ228-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ228-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ228-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ228-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ228-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ228-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ228-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ228-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ228-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ228-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ228-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 229: 路径 (12, 9, 6, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ229 : Fin 2 → Fin 1
s₃₂ₗ229 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 230: 路径 (12, 9, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ230 : Fin 1 → Fin 1
s₃₂ₗ230 = (λ { fzero → fzero })

--   叶 231: 路径 (12, 9, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ231 : Fin 1 → Fin 1
s₃₂ₗ231 = (λ { fzero → fzero })

--   叶 232: 路径 (12, 9, 6, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ232 : Fin 1 → Fin 3 → Trit
A₃₂ₗ232 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ232 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ232 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₂ₗ232 fzero fzero = refl
orth₃₂ₗ232 fzero (fsuc fzero) = refl
hyp₃₂ₗ232 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ232 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ232 = line-bound≡ B₃₂ A₃₂ₗ232 9 refl

--   叶 233: 路径 (12, 9, 6, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ233 : Fin 1 → Fin 3 → Trit
A₃₂ₗ233 fzero = vec₃ T₁ T₂ T₁
orth₃₂ₗ233 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ233 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₂ₗ233 fzero fzero = refl
orth₃₂ₗ233 fzero (fsuc fzero) = refl
hyp₃₂ₗ233 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ233 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ233 = line-bound≡ B₃₂ A₃₂ₗ233 9 refl

--   叶 234: 路径 (12, 9, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ234 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ6 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ234 fzero fzero = refl
orth₃₂ₗ234 fzero (fsuc fzero) = refl
orth₃₂ₗ234 (fsuc fzero) fzero = refl
orth₃₂ₗ234 (fsuc fzero) (fsuc fzero) = refl

--   叶 235: 路径 (12, 9, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ235 : Fin 1 → Fin 3 → Trit
A₃₂ₗ235 fzero = vec₃ T₁ T₂ T₁
orth₃₂ₗ235 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ235 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ235 fzero fzero = refl
orth₃₂ₗ235 fzero (fsuc fzero) = refl
hyp₃₂ₗ235 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ235 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ235 = line-bound≡ B₃₂ A₃₂ₗ235 9 refl

--   叶 236: 路径 (12, 9, 8), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ236 : Fin 1 → Fin 3 → Trit
A₃₂ₗ236 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ236 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ236 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ236 fzero fzero = refl
orth₃₂ₗ236 fzero (fsuc fzero) = refl
hyp₃₂ₗ236 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ236 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ236 = line-bound≡ B₃₂ A₃₂ₗ236 9 refl

--   叶 237: 路径 (12, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ237 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ9 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ237 fzero fzero = refl
orth₃₂ₗ237 fzero (fsuc fzero) = refl
orth₃₂ₗ237 (fsuc fzero) fzero = refl
orth₃₂ₗ237 (fsuc fzero) (fsuc fzero) = refl

--   叶 238: 路径 (12, 10, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ238 : Fin 5 → Fin 7
M₃₂ₗ238 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ238 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ238 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ238 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ238 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ238 : Fin 5 → Fin 1
s₃₂ₗ238 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ238-inj : ∀ q q′ → M₃₂ₗ238 q ≡ M₃₂ₗ238 q′ → q ≡ q′
M₃₂ₗ238-inj fzero fzero refl = refl
M₃₂ₗ238-inj fzero (fsuc fzero) ()
M₃₂ₗ238-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ238-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ238-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ238-inj (fsuc fzero) fzero ()
M₃₂ₗ238-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ238-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ238-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ238-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ238-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ238-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ238-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ238-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ238-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ238-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ238-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ238-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ238-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ238-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ238-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ238-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ238-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ238-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ238-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 239: 路径 (12, 10, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ239 : Fin 5 → Fin 8
M₃₂ₗ239 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ239 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ239 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ239 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ239 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ239 : Fin 5 → Fin 1
s₃₂ₗ239 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ239-inj : ∀ q q′ → M₃₂ₗ239 q ≡ M₃₂ₗ239 q′ → q ≡ q′
M₃₂ₗ239-inj fzero fzero refl = refl
M₃₂ₗ239-inj fzero (fsuc fzero) ()
M₃₂ₗ239-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ239-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ239-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ239-inj (fsuc fzero) fzero ()
M₃₂ₗ239-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ239-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ239-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ239-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ239-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ239-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ239-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ239-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ239-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ239-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ239-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ239-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ239-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ239-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ239-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ239-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ239-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ239-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ239-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 240: 路径 (12, 10, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ240 : Fin 2 → Fin 1
s₃₂ₗ240 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 241: 路径 (12, 10, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ241 : Fin 1 → Fin 1
s₃₂ₗ241 = (λ { fzero → fzero })

--   叶 242: 路径 (12, 10, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ242 : Fin 1 → Fin 1
s₃₂ₗ242 = (λ { fzero → fzero })

--   叶 243: 路径 (12, 10, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ243 : Fin 1 → Fin 3 → Trit
A₃₂ₗ243 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ243 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ243 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ243 fzero fzero = refl
orth₃₂ₗ243 fzero (fsuc fzero) = refl
hyp₃₂ₗ243 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ243 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ243 = line-bound≡ B₃₂ A₃₂ₗ243 9 refl

--   叶 244: 路径 (12, 10, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ244 : Fin 1 → Fin 3 → Trit
A₃₂ₗ244 fzero = vec₃ T₁ T₂ T₁
orth₃₂ₗ244 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ244 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ244 fzero fzero = refl
orth₃₂ₗ244 fzero (fsuc fzero) = refl
hyp₃₂ₗ244 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ244 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ244 = line-bound≡ B₃₂ A₃₂ₗ244 9 refl

--   叶 245: 路径 (12, 10, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ245 : Fin 1 → Fin 3 → Trit
A₃₂ₗ245 fzero = vec₃ T₂ T₁ T₁
orth₃₂ₗ245 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ245 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ245 fzero fzero = refl
orth₃₂ₗ245 fzero (fsuc fzero) = refl
hyp₃₂ₗ245 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ245 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ245 = line-bound≡ B₃₂ A₃₂ₗ245 9 refl

--   叶 246: 路径 (12, 10, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ246 : Fin 1 → Fin 3 → Trit
A₃₂ₗ246 fzero = vec₃ T₁ T₂ T₁
orth₃₂ₗ246 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ246 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ246 fzero fzero = refl
orth₃₂ₗ246 fzero (fsuc fzero) = refl
hyp₃₂ₗ246 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ246 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ246 = line-bound≡ B₃₂ A₃₂ₗ246 9 refl

--   叶 247: 路径 (12, 10, 8), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ247 : Fin 1 → Fin 3 → Trit
A₃₂ₗ247 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ247 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ247 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ247 fzero fzero = refl
orth₃₂ₗ247 fzero (fsuc fzero) = refl
hyp₃₂ₗ247 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ247 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ247 = line-bound≡ B₃₂ A₃₂ₗ247 9 refl

--   叶 248: 路径 (12, 10, 9), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ248 : Fin 1 → Fin 3 → Trit
A₃₂ₗ248 fzero = vec₃ T₁ T₁ T₁
orth₃₂ₗ248 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ248 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ248 fzero fzero = refl
orth₃₂ₗ248 fzero (fsuc fzero) = refl
hyp₃₂ₗ248 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ248 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ248 = line-bound≡ B₃₂ A₃₂ₗ248 9 refl

--   叶 249: 路径 (12, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ249 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ10 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ249 fzero fzero = refl
orth₃₂ₗ249 fzero (fsuc fzero) = refl
orth₃₂ₗ249 (fsuc fzero) fzero = refl
orth₃₂ₗ249 (fsuc fzero) (fsuc fzero) = refl

--   叶 250: 路径 (12, 11, 0, 0, 0, 0, 0), 选格 [2, 3, 4, 5, 6], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ250 : Fin 5 → Fin 7
M₃₂ₗ250 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ250 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ250 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ250 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ250 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ250 : Fin 5 → Fin 1
s₃₂ₗ250 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ250-inj : ∀ q q′ → M₃₂ₗ250 q ≡ M₃₂ₗ250 q′ → q ≡ q′
M₃₂ₗ250-inj fzero fzero refl = refl
M₃₂ₗ250-inj fzero (fsuc fzero) ()
M₃₂ₗ250-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ250-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ250-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ250-inj (fsuc fzero) fzero ()
M₃₂ₗ250-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ250-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ250-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ250-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ250-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ250-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ250-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ250-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ250-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ250-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ250-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ250-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ250-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ250-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ250-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ250-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ250-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ250-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ250-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 251: 路径 (12, 11, 1, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ251 : Fin 5 → Fin 8
M₃₂ₗ251 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ251 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ251 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ251 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ251 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ251 : Fin 5 → Fin 1
s₃₂ₗ251 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ251-inj : ∀ q q′ → M₃₂ₗ251 q ≡ M₃₂ₗ251 q′ → q ≡ q′
M₃₂ₗ251-inj fzero fzero refl = refl
M₃₂ₗ251-inj fzero (fsuc fzero) ()
M₃₂ₗ251-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ251-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ251-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ251-inj (fsuc fzero) fzero ()
M₃₂ₗ251-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ251-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ251-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ251-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ251-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ251-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ251-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ251-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ251-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ251-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ251-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ251-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ251-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ251-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ251-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ251-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ251-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ251-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ251-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 252: 路径 (12, 11, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ252 : Fin 2 → Fin 1
s₃₂ₗ252 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 253: 路径 (12, 11, 2), 选格 [2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ253 : Fin 1 → Fin 1
s₃₂ₗ253 = (λ { fzero → fzero })

--   叶 254: 路径 (12, 11, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ254 : Fin 1 → Fin 1
s₃₂ₗ254 = (λ { fzero → fzero })

--   叶 255: 路径 (12, 11, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ255 : Fin 1 → Fin 3 → Trit
A₃₂ₗ255 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ255 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ255 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ255 fzero fzero = refl
orth₃₂ₗ255 fzero (fsuc fzero) = refl
hyp₃₂ₗ255 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ255 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ255 = line-bound≡ B₃₂ A₃₂ₗ255 9 refl

--   叶 256: 路径 (12, 11, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ256 : Fin 1 → Fin 3 → Trit
A₃₂ₗ256 fzero = vec₃ T₁ T₂ T₁
orth₃₂ₗ256 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ256 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ256 fzero fzero = refl
orth₃₂ₗ256 fzero (fsuc fzero) = refl
hyp₃₂ₗ256 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ256 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ256 = line-bound≡ B₃₂ A₃₂ₗ256 9 refl

--   叶 257: 路径 (12, 11, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ257 : Fin 1 → Fin 3 → Trit
A₃₂ₗ257 fzero = vec₃ T₂ T₂ T₁
orth₃₂ₗ257 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ257 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ257 fzero fzero = refl
orth₃₂ₗ257 fzero (fsuc fzero) = refl
hyp₃₂ₗ257 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ257 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ257 = line-bound≡ B₃₂ A₃₂ₗ257 9 refl

--   叶 258: 路径 (12, 11, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ258 : Fin 1 → Fin 3 → Trit
A₃₂ₗ258 fzero = vec₃ T₁ T₂ T₁
orth₃₂ₗ258 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ258 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ258 fzero fzero = refl
orth₃₂ₗ258 fzero (fsuc fzero) = refl
hyp₃₂ₗ258 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ258 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ258 = line-bound≡ B₃₂ A₃₂ₗ258 9 refl

--   叶 259: 路径 (12, 11, 8), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ259 : Fin 1 → Fin 3 → Trit
A₃₂ₗ259 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ259 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ259 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ259 fzero fzero = refl
orth₃₂ₗ259 fzero (fsuc fzero) = refl
hyp₃₂ₗ259 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ259 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ259 = line-bound≡ B₃₂ A₃₂ₗ259 9 refl

--   叶 260: 路径 (12, 11, 9), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ260 : Fin 1 → Fin 3 → Trit
A₃₂ₗ260 fzero = vec₃ T₂ T₁ T₀
orth₃₂ₗ260 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ260 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ260 fzero fzero = refl
orth₃₂ₗ260 fzero (fsuc fzero) = refl
hyp₃₂ₗ260 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ260 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ260 = line-bound≡ B₃₂ A₃₂ₗ260 9 refl

--   叶 261: 路径 (12, 11, 10, 0, 0, 0, 0, 0), 选格 [3, 4, 5, 6, 7], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ261 : Fin 5 → Fin 8
M₃₂ₗ261 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ261 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ261 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ261 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ261 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ261 : Fin 5 → Fin 1
s₃₂ₗ261 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ261-inj : ∀ q q′ → M₃₂ₗ261 q ≡ M₃₂ₗ261 q′ → q ≡ q′
M₃₂ₗ261-inj fzero fzero refl = refl
M₃₂ₗ261-inj fzero (fsuc fzero) ()
M₃₂ₗ261-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ261-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ261-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ261-inj (fsuc fzero) fzero ()
M₃₂ₗ261-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ261-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ261-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ261-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ261-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ261-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ261-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ261-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ261-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ261-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ261-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ261-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ261-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ261-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ261-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ261-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ261-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ261-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ261-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 262: 路径 (12, 11, 10, 1, 0, 0, 0, 0, 0), 选格 [4, 5, 6, 7, 8], 平面, 块 0; 证书: 轨道 4（flatten, 6）
M₃₂ₗ262 : Fin 5 → Fin 9
M₃₂ₗ262 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₂ₗ262 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₃₂ₗ262 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₃₂ₗ262 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₃₂ₗ262 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero
--   格 → 编号: [0, 0, 0, 0, 0]
s₃₂ₗ262 : Fin 5 → Fin 1
s₃₂ₗ262 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero ; (fsuc (fsuc (fsuc fzero))) → fzero ; (fsuc (fsuc (fsuc (fsuc fzero)))) → fzero })
M₃₂ₗ262-inj : ∀ q q′ → M₃₂ₗ262 q ≡ M₃₂ₗ262 q′ → q ≡ q′
M₃₂ₗ262-inj fzero fzero refl = refl
M₃₂ₗ262-inj fzero (fsuc fzero) ()
M₃₂ₗ262-inj fzero (fsuc (fsuc fzero)) ()
M₃₂ₗ262-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ262-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ262-inj (fsuc fzero) fzero ()
M₃₂ₗ262-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₂ₗ262-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₂ₗ262-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ262-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ262-inj (fsuc (fsuc fzero)) fzero ()
M₃₂ₗ262-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₂ₗ262-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₂ₗ262-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ262-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ262-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₂ₗ262-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₂ₗ262-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₂ₗ262-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₂ₗ262-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₂ₗ262-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₂ₗ262-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₂ₗ262-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₂ₗ262-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₂ₗ262-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

--   叶 263: 路径 (12, 11, 10, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₃₂ₗ263 : Fin 2 → Fin 1
s₃₂ₗ263 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 264: 路径 (12, 11, 10, 2), 选格 [3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ264 : Fin 1 → Fin 1
s₃₂ₗ264 = (λ { fzero → fzero })

--   叶 265: 路径 (12, 11, 10, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₃₂ₗ265 : Fin 1 → Fin 1
s₃₂ₗ265 = (λ { fzero → fzero })

--   叶 266: 路径 (12, 11, 10, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ266 : Fin 1 → Fin 3 → Trit
A₃₂ₗ266 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ266 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ266 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₂ₗ266 fzero fzero = refl
orth₃₂ₗ266 fzero (fsuc fzero) = refl
hyp₃₂ₗ266 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ266 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ266 = line-bound≡ B₃₂ A₃₂ₗ266 9 refl

--   叶 267: 路径 (12, 11, 10, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ267 : Fin 1 → Fin 3 → Trit
A₃₂ₗ267 fzero = vec₃ T₁ T₂ T₁
orth₃₂ₗ267 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ267 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₂ₗ267 fzero fzero = refl
orth₃₂ₗ267 fzero (fsuc fzero) = refl
hyp₃₂ₗ267 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ267 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ267 = line-bound≡ B₃₂ A₃₂ₗ267 9 refl

--   叶 268: 路径 (12, 11, 10, 6), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ268 : Fin 1 → Fin 3 → Trit
A₃₂ₗ268 fzero = vec₃ T₂ T₂ T₁
orth₃₂ₗ268 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ268 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ268 fzero fzero = refl
orth₃₂ₗ268 fzero (fsuc fzero) = refl
hyp₃₂ₗ268 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ268 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ268 = line-bound≡ B₃₂ A₃₂ₗ268 9 refl

--   叶 269: 路径 (12, 11, 10, 7), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ269 : Fin 1 → Fin 3 → Trit
A₃₂ₗ269 fzero = vec₃ T₁ T₂ T₁
orth₃₂ₗ269 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ269 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₂ₗ269 fzero fzero = refl
orth₃₂ₗ269 fzero (fsuc fzero) = refl
hyp₃₂ₗ269 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ269 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ269 = line-bound≡ B₃₂ A₃₂ₗ269 9 refl

--   叶 270: 路径 (12, 11, 10, 8), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ270 : Fin 1 → Fin 3 → Trit
A₃₂ₗ270 fzero = vec₃ T₁ T₁ T₀
orth₃₂ₗ270 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ270 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₂ₗ270 fzero fzero = refl
orth₃₂ₗ270 fzero (fsuc fzero) = refl
hyp₃₂ₗ270 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ270 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ270 = line-bound≡ B₃₂ A₃₂ₗ270 9 refl

--   叶 271: 路径 (12, 11, 10, 9), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₂ₗ271 : Fin 1 → Fin 3 → Trit
A₃₂ₗ271 fzero = vec₃ T₂ T₁ T₀
orth₃₂ₗ271 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₃₂ₗ271 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₂ₗ271 fzero fzero = refl
orth₃₂ₗ271 fzero (fsuc fzero) = refl
hyp₃₂ₗ271 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₂ₗ271 c k) ⊗ (T₃₂ k y z))) r → 9 ≤ r
hyp₃₂ₗ271 = line-bound≡ B₃₂ A₃₂ₗ271 9 refl

--   叶 272: 路径 (12, 11, 10, 10), 选格 [2, 3], 平面, 块 10; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ272 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ10 c k) ⊗ (ω₃₂ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ272 fzero fzero = refl
orth₃₂ₗ272 fzero (fsuc fzero) = refl
orth₃₂ₗ272 (fsuc fzero) fzero = refl
orth₃₂ₗ272 (fsuc fzero) (fsuc fzero) = refl

--   叶 273: 路径 (12, 11, 11), 选格 [1, 2], 平面, 块 11; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ273 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ11 c k) ⊗ (ω₃₂ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ273 fzero fzero = refl
orth₃₂ₗ273 fzero (fsuc fzero) = refl
orth₃₂ₗ273 (fsuc fzero) fzero = refl
orth₃₂ₗ273 (fsuc fzero) (fsuc fzero) = refl

--   叶 274: 路径 (12, 12), 选格 [0, 1], 平面, 块 12; 证书: 轨道 12（flatten, 9）
orth₃₂ₗ274 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₂ₚ12 c k) ⊗ (ω₃₂ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₂ₗ274 fzero fzero = refl
orth₃₂ₗ274 fzero (fsuc fzero) = refl
orth₃₂ₗ274 (fsuc fzero) fzero = refl
orth₃₂ₗ274 (fsuc fzero) (fsuc fzero) = refl

-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）
tree₃₂ : BT 13 11 3 ω₃₂ (Pos 3) (Out 3) T₃₂ zero ε 13
tree₃₂ = node (s≤s (s≤s z≤n))
  (λ {
    fzero h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₃₂ₚ0 (M₃₂ₗ0) (M₃₂ₗ0-inj) s₃₂ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
               )
            )
         )
      )
  ; (fsuc fzero) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₃₂ₚ0 (M₃₂ₗ1) (M₃₂ₗ1-inj) s₃₂ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                  )
               )
            )
         )
      )
  ; (fsuc (fsuc fzero)) h → (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ3 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc fzero))) h → (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ4 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₃₂ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ9 (λ { fzero → refl }) ≤-refl)
       , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ8 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ6) (M₃₂ₗ6-inj) s₃₂ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₃₂ₚ0 (M₃₂ₗ5) (M₃₂ₗ5-inj) s₃₂ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                  )
               )
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₃₂ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ22 9 hyp₃₂ₚ5 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₃₂ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ20 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ19 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ18 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ17) (M₃₂ₗ17-inj) s₃₂ₗ17 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ16) (M₃₂ₗ16-inj) s₃₂ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ15 (λ { fzero → refl }) ≤-refl)
       , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ14 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ13 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ12) (M₃₂ₗ12-inj) s₃₂ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₃₂ₚ0 (M₃₂ₗ11) (M₃₂ₗ11-inj) s₃₂ₗ11 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                  )
               )
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₃₂ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ46 9 hyp₃₂ₚ6 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₃₂ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ45 9 hyp₃₂ₚ5 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ43 (λ { fzero → refl }) ≤-refl)
             , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ42 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ41 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₃₂ₚ0 (M₃₂ₗ40) (M₃₂ₗ40-inj) s₃₂ₗ40 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                           )
                        )
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ39) (M₃₂ₗ39-inj) s₃₂ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ38 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ37 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ35) (M₃₂ₗ35-inj) s₃₂ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ34) (M₃₂ₗ34-inj) s₃₂ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₃₂ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ33 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ32 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ31 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ29) (M₃₂ₗ29-inj) s₃₂ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ28) (M₃₂ₗ28-inj) s₃₂ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ27 (λ { fzero → refl }) ≤-refl)
       , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ26 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ24) (M₃₂ₗ24-inj) s₃₂ₗ24 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₃₂ₚ0 (M₃₂ₗ23) (M₃₂ₗ23-inj) s₃₂ₗ23 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                  )
               )
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₃₂ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ60 9 hyp₃₂ₚ7 ≤-refl
       , leaf 1 2 A₃₂ₗ59 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ59 9 hyp₃₂ₗ59 ≤-refl
       , leaf 1 2 A₃₂ₗ58 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ58 9 hyp₃₂ₗ58 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₃₂ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ56 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ55 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ54 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ53) (M₃₂ₗ53-inj) s₃₂ₗ53 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ52) (M₃₂ₗ52-inj) s₃₂ₗ52 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ51 (λ { fzero → refl }) ≤-refl)
       , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ50 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ48) (M₃₂ₗ48-inj) s₃₂ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₃₂ₚ0 (M₃₂ₗ47) (M₃₂ₗ47-inj) s₃₂ₗ47 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                  )
               )
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₃₂ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ84 9 hyp₃₂ₚ8 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₃₂ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ83 9 hyp₃₂ₚ7 ≤-refl
          , leaf 1 2 A₃₂ₗ82 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ82 9 hyp₃₂ₗ82 ≤-refl
          , leaf 1 2 A₃₂ₗ81 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ81 9 hyp₃₂ₗ81 ≤-refl
          , leaf 1 2 A₃₂ₗ80 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ80 9 hyp₃₂ₗ80 ≤-refl
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ79 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ78 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ77 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ76) (M₃₂ₗ76-inj) s₃₂ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ75) (M₃₂ₗ75-inj) s₃₂ₗ75 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , leaf 1 2 A₃₂ₗ74 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ74 9 hyp₃₂ₗ74 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₃₂ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ73 9 hyp₃₂ₚ5 ≤-refl
          , leaf 1 2 A₃₂ₗ72 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ72 9 hyp₃₂ₗ72 ≤-refl
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ71 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ70 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ69 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ68) (M₃₂ₗ68-inj) s₃₂ₗ68 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ67) (M₃₂ₗ67-inj) s₃₂ₗ67 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , leaf 1 2 A₃₂ₗ66 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ66 9 hyp₃₂ₗ66 ≤-refl
       , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ65 (λ { fzero → refl }) ≤-refl)
       , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ64 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ63 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ62) (M₃₂ₗ62-inj) s₃₂ₗ62 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₃₂ₚ0 (M₃₂ₗ61) (M₃₂ₗ61-inj) s₃₂ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                  )
               )
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₃₂ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ127 9 hyp₃₂ₚ9 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₃₂ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ126 9 hyp₃₂ₚ8 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₃₂ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ125 9 hyp₃₂ₚ7 ≤-refl
             , leaf 1 2 A₃₂ₗ124 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ124 9 hyp₃₂ₗ124 ≤-refl
             , leaf 1 2 A₃₂ₗ123 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₃₂ₗ123 9 hyp₃₂ₗ123 ≤-refl
             , leaf 1 2 A₃₂ₗ122 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₃₂ₗ122 9 hyp₃₂ₗ122 ≤-refl
             , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ121 (λ { fzero → refl }) ≤-refl)
             , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ120 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ119 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₃₂ₚ0 (M₃₂ₗ118) (M₃₂ₗ118-inj) s₃₂ₗ118 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                           )
                        )
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ117) (M₃₂ₗ117-inj) s₃₂ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , leaf 1 2 A₃₂ₗ116 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ116 9 hyp₃₂ₗ116 ≤-refl
          , leaf 1 2 A₃₂ₗ115 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ115 9 hyp₃₂ₗ115 ≤-refl
          , leaf 1 2 A₃₂ₗ114 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ114 9 hyp₃₂ₗ114 ≤-refl
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ113 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ112 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ111 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ110) (M₃₂ₗ110-inj) s₃₂ₗ110 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ109) (M₃₂ₗ109-inj) s₃₂ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₃₂ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ108 9 hyp₃₂ₚ7 ≤-refl
          , leaf 1 2 A₃₂ₗ107 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ107 9 hyp₃₂ₗ107 ≤-refl
          , leaf 1 2 A₃₂ₗ106 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ106 9 hyp₃₂ₗ106 ≤-refl
          , leaf 1 2 A₃₂ₗ105 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ105 9 hyp₃₂ₗ105 ≤-refl
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ104 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ103 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ101) (M₃₂ₗ101-inj) s₃₂ₗ101 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ100) (M₃₂ₗ100-inj) s₃₂ₗ100 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₃₂ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ99 9 hyp₃₂ₚ6 ≤-refl
          , leaf 1 2 A₃₂ₗ98 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ98 9 hyp₃₂ₗ98 ≤-refl
          , leaf 1 2 A₃₂ₗ97 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ97 9 hyp₃₂ₗ97 ≤-refl
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ96 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ95 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ93) (M₃₂ₗ93-inj) s₃₂ₗ93 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ92) (M₃₂ₗ92-inj) s₃₂ₗ92 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , leaf 1 2 A₃₂ₗ91 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ91 9 hyp₃₂ₗ91 ≤-refl
       , leaf 1 2 A₃₂ₗ90 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ90 9 hyp₃₂ₗ90 ≤-refl
       , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ89 (λ { fzero → refl }) ≤-refl)
       , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ88 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ87 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ86) (M₃₂ₗ86-inj) s₃₂ₗ86 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₃₂ₚ0 (M₃₂ₗ85) (M₃₂ₗ85-inj) s₃₂ₗ85 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                  )
               )
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₃₂ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ157 9 hyp₃₂ₚ10 ≤-refl
       , leaf 1 2 A₃₂ₗ156 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ156 9 hyp₃₂ₗ156 ≤-refl
       , leaf 1 2 A₃₂ₗ155 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ155 9 hyp₃₂ₗ155 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₃₂ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ154 9 hyp₃₂ₚ7 ≤-refl
          , leaf 1 2 A₃₂ₗ153 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ153 9 hyp₃₂ₗ153 ≤-refl
          , leaf 1 2 A₃₂ₗ152 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ152 9 hyp₃₂ₗ152 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ151 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ150 (λ { fzero → refl }) ≤-refl)
             , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ149 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ148 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₃₂ₚ0 (M₃₂ₗ147) (M₃₂ₗ147-inj) s₃₂ₗ147 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                           )
                        )
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ146) (M₃₂ₗ146-inj) s₃₂ₗ146 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ145 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ144 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ143 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ142) (M₃₂ₗ142-inj) s₃₂ₗ142 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ141) (M₃₂ₗ141-inj) s₃₂ₗ141 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , leaf 1 2 A₃₂ₗ140 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ140 9 hyp₃₂ₗ140 ≤-refl
       , leaf 1 2 A₃₂ₗ139 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ139 9 hyp₃₂ₗ139 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₃₂ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ138 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ137 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ136 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ134) (M₃₂ₗ134-inj) s₃₂ₗ134 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ133) (M₃₂ₗ133-inj) s₃₂ₗ133 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ132 (λ { fzero → refl }) ≤-refl)
       , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ131 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ130 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ129) (M₃₂ₗ129-inj) s₃₂ₗ129 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₃₂ₚ0 (M₃₂ₗ128) (M₃₂ₗ128-inj) s₃₂ₗ128 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                  )
               )
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₃₂ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ202 9 hyp₃₂ₚ11 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₃₂ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ201 9 hyp₃₂ₚ10 ≤-refl
          , leaf 1 2 A₃₂ₗ200 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ200 9 hyp₃₂ₗ200 ≤-refl
          , leaf 1 2 A₃₂ₗ199 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ199 9 hyp₃₂ₗ199 ≤-refl
          , leaf 1 2 A₃₂ₗ198 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ198 9 hyp₃₂ₗ198 ≤-refl
          , leaf 1 2 A₃₂ₗ197 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ197 9 hyp₃₂ₗ197 ≤-refl
          , leaf 1 2 A₃₂ₗ196 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ196 9 hyp₃₂ₗ196 ≤-refl
          , leaf 1 2 A₃₂ₗ195 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ195 9 hyp₃₂ₗ195 ≤-refl
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ194 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ193 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ192 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ191) (M₃₂ₗ191-inj) s₃₂ₗ191 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ190) (M₃₂ₗ190-inj) s₃₂ₗ190 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , leaf 1 2 A₃₂ₗ189 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ189 9 hyp₃₂ₗ189 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₃₂ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ188 9 hyp₃₂ₚ8 ≤-refl
          , leaf 1 2 A₃₂ₗ187 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ187 9 hyp₃₂ₗ187 ≤-refl
          , leaf 1 2 A₃₂ₗ186 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ186 9 hyp₃₂ₗ186 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₃₂ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ185 9 hyp₃₂ₚ5 ≤-refl
             , leaf 1 2 A₃₂ₗ184 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₃₂ₗ184 9 hyp₃₂ₗ184 ≤-refl
             , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ183 (λ { fzero → refl }) ≤-refl)
             , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ182 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ181 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₃₂ₚ0 (M₃₂ₗ180) (M₃₂ₗ180-inj) s₃₂ₗ180 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                           )
                        )
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ179) (M₃₂ₗ179-inj) s₃₂ₗ179 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , leaf 1 2 A₃₂ₗ178 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ178 9 hyp₃₂ₗ178 ≤-refl
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ177 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ176 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ175 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ174) (M₃₂ₗ174-inj) s₃₂ₗ174 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ173) (M₃₂ₗ173-inj) s₃₂ₗ173 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , leaf 1 2 A₃₂ₗ172 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ172 9 hyp₃₂ₗ172 ≤-refl
       , leaf 1 2 A₃₂ₗ171 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ171 9 hyp₃₂ₗ171 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₃₂ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ170 9 hyp₃₂ₚ5 ≤-refl
          , leaf 1 2 A₃₂ₗ169 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ169 9 hyp₃₂ₗ169 ≤-refl
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ168 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ167 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ166 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ165) (M₃₂ₗ165-inj) s₃₂ₗ165 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ164) (M₃₂ₗ164-inj) s₃₂ₗ164 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , leaf 1 2 A₃₂ₗ163 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ163 9 hyp₃₂ₗ163 ≤-refl
       , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ162 (λ { fzero → refl }) ≤-refl)
       , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ161 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ160 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ159) (M₃₂ₗ159-inj) s₃₂ₗ159 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₃₂ₚ0 (M₃₂ₗ158) (M₃₂ₗ158-inj) s₃₂ₗ158 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                  )
               )
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₃₂ₚ12 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ274 9 hyp₃₂ₚ12 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₃₂ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ273 9 hyp₃₂ₚ11 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₃₂ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ272 9 hyp₃₂ₚ10 ≤-refl
             , leaf 1 2 A₃₂ₗ271 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ271 9 hyp₃₂ₗ271 ≤-refl
             , leaf 1 2 A₃₂ₗ270 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₃₂ₗ270 9 hyp₃₂ₗ270 ≤-refl
             , leaf 1 2 A₃₂ₗ269 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₃₂ₗ269 9 hyp₃₂ₗ269 ≤-refl
             , leaf 1 2 A₃₂ₗ268 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ268 9 hyp₃₂ₗ268 ≤-refl
             , leaf 1 2 A₃₂ₗ267 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₃₂ₗ267 9 hyp₃₂ₗ267 ≤-refl
             , leaf 1 2 A₃₂ₗ266 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₃₂ₗ266 9 hyp₃₂ₗ266 ≤-refl
             , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ265 (λ { fzero → refl }) ≤-refl)
             , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ264 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ263 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₃₂ₚ0 (M₃₂ₗ262) (M₃₂ₗ262-inj) s₃₂ₗ262 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                           )
                        )
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ261) (M₃₂ₗ261-inj) s₃₂ₗ261 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , leaf 1 2 A₃₂ₗ260 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ260 9 hyp₃₂ₗ260 ≤-refl
          , leaf 1 2 A₃₂ₗ259 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ259 9 hyp₃₂ₗ259 ≤-refl
          , leaf 1 2 A₃₂ₗ258 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ258 9 hyp₃₂ₗ258 ≤-refl
          , leaf 1 2 A₃₂ₗ257 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ257 9 hyp₃₂ₗ257 ≤-refl
          , leaf 1 2 A₃₂ₗ256 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ256 9 hyp₃₂ₗ256 ≤-refl
          , leaf 1 2 A₃₂ₗ255 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ255 9 hyp₃₂ₗ255 ≤-refl
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ254 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ253 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ252 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ251) (M₃₂ₗ251-inj) s₃₂ₗ251 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ250) (M₃₂ₗ250-inj) s₃₂ₗ250 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₃₂ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ249 9 hyp₃₂ₚ10 ≤-refl
          , leaf 1 2 A₃₂ₗ248 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ248 9 hyp₃₂ₗ248 ≤-refl
          , leaf 1 2 A₃₂ₗ247 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ247 9 hyp₃₂ₗ247 ≤-refl
          , leaf 1 2 A₃₂ₗ246 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ246 9 hyp₃₂ₗ246 ≤-refl
          , leaf 1 2 A₃₂ₗ245 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ245 9 hyp₃₂ₗ245 ≤-refl
          , leaf 1 2 A₃₂ₗ244 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ244 9 hyp₃₂ₗ244 ≤-refl
          , leaf 1 2 A₃₂ₗ243 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ243 9 hyp₃₂ₗ243 ≤-refl
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ242 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ241 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ240 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ239) (M₃₂ₗ239-inj) s₃₂ₗ239 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ238) (M₃₂ₗ238-inj) s₃₂ₗ238 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₃₂ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ237 9 hyp₃₂ₚ9 ≤-refl
          , leaf 1 2 A₃₂ₗ236 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ236 9 hyp₃₂ₗ236 ≤-refl
          , leaf 1 2 A₃₂ₗ235 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ235 9 hyp₃₂ₗ235 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₃₂ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ234 9 hyp₃₂ₚ6 ≤-refl
             , leaf 1 2 A₃₂ₗ233 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₃₂ₗ233 9 hyp₃₂ₗ233 ≤-refl
             , leaf 1 2 A₃₂ₗ232 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₃₂ₗ232 9 hyp₃₂ₗ232 ≤-refl
             , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ231 (λ { fzero → refl }) ≤-refl)
             , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ230 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ229 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₃₂ₚ0 (M₃₂ₗ228) (M₃₂ₗ228-inj) s₃₂ₗ228 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                           )
                        )
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ227) (M₃₂ₗ227-inj) s₃₂ₗ227 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , leaf 1 2 A₃₂ₗ226 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ226 9 hyp₃₂ₗ226 ≤-refl
          , leaf 1 2 A₃₂ₗ225 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ225 9 hyp₃₂ₗ225 ≤-refl
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ224 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ223 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ222 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ221) (M₃₂ₗ221-inj) s₃₂ₗ221 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ220) (M₃₂ₗ220-inj) s₃₂ₗ220 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , leaf 1 2 A₃₂ₗ219 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ219 9 hyp₃₂ₗ219 ≤-refl
       , leaf 1 2 A₃₂ₗ218 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ218 9 hyp₃₂ₗ218 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₃₂ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ217 9 hyp₃₂ₚ6 ≤-refl
          , leaf 1 2 A₃₂ₗ216 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ216 9 hyp₃₂ₗ216 ≤-refl
          , leaf 1 2 A₃₂ₗ215 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₃₂ₗ215 9 hyp₃₂ₗ215 ≤-refl
          , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ214 (λ { fzero → refl }) ≤-refl)
          , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ213 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ212 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₃₂ₚ0 (M₃₂ₗ211) (M₃₂ₗ211-inj) s₃₂ₗ211 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                        )
                     )
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ210) (M₃₂ₗ210-inj) s₃₂ₗ210 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , leaf 1 2 A₃₂ₗ209 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ209 9 hyp₃₂ₗ209 ≤-refl
       , leaf 1 2 A₃₂ₗ208 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₂ₗ208 9 hyp₃₂ₗ208 ≤-refl
       , (lf₃₂ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ207 (λ { fzero → refl }) ≤-refl)
       , (lf₃₂ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₃₂ₗ206 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₃₂ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₂ₗ205 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₃₂ₚ0 (M₃₂ₗ204) (M₃₂ₗ204-inj) s₃₂ₗ204 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                     )
                  )
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₃₂ₚ0 (M₃₂ₗ203) (M₃₂ₗ203-inj) s₃₂ₗ203 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl ; (fsuc (fsuc (fsuc fzero))) → refl ; (fsuc (fsuc (fsuc (fsuc fzero)))) → refl }) ≤-refl)
                  )
               )
            )
         )
      )
  })

-- ★★ 轨道 32 上的张量至少 11 项
V₃₂-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₂) r → 11 ≤ r
V₃₂-bound r ρ = bt-sound ω₃₂ (Pos 3) (Out 3) T₃₂ fzero cov₃₂ tree₃₂ r (rank-ix B₃₂ ρ)
