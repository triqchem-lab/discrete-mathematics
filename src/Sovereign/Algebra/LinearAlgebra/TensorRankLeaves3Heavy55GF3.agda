{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy55GF3
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 55, 界 12）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: 847 片叶子（直线 252、平面 595）、1035 个内部节点、13 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 0 个）;
--   树里有叶子只选路径的一部分（一般 mask）; mask 的格数分布 {1: 62, 2: 151, 3: 631, 6: 3}; 8 个块用共用的正交性表, 其余逐片写。
--   目标平面: 轨道 7（flatten, 9）; 轨道 11（backtracking, 10）; 轨道 12（flatten, 9）; 轨道 13（backtracking, 11）; 轨道 14（backtracking, 10）; 轨道 15（flatten, 9）; 轨道 16（backtracking, 11）。
--   模块的组织: 847 片叶子, 不超过 1000, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V₅₅-bound 都在这里。
--   理由是编译的峰值内存: 叶子少的条目一个模块就够了, 峰值不大（读数见 PROVEN §三十九）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V₅₅-bound: 轨道 55 上的张量至少 12 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（9491 行）, 不打算手读; 要读的话从 V₅₅-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy55GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₂; V₁₂-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₃; V₁₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₅; V₁₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₆; V₁₆-bound)

--------------------------------------------------------------------------------
-- §1 轨道 55: 000000100; 002100010; 000020001, 界 12
--------------------------------------------------------------------------------

B₅₅ : Fin 3 → Mat₃
B₅₅ fzero i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))
B₅₅ (fsuc fzero) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₅₅ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

T₅₅ : Fin 3 → Pos 3 → Out 3 → Trit
T₅₅ = ix B₅₅

-- 十三条候选限制到 V 上的泛函
ω₅₅ : Fin 13 → Fin 3 → Trit
ω₅₅ fzero = vec₃ T₀ T₂ T₀
ω₅₅ (fsuc fzero) = vec₃ T₀ T₀ T₂
ω₅₅ (fsuc (fsuc fzero)) = vec₃ T₀ T₂ T₂
ω₅₅ (fsuc (fsuc (fsuc fzero))) = vec₃ T₀ T₁ T₂
ω₅₅ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₁ T₀ T₀
ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₁ T₂ T₀
ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₁ T₁ T₀
ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₁ T₀ T₂
ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₁ T₂ T₂
ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₁ T₁ T₂
ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₁ T₀ T₁
ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₁ T₂ T₁
ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₁ T₁ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₅₅ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₅₅ i k))))
go₅₅ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₅₅ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₂ (ω₅₅ (fsuc fzero)) refl refl refl k))
go₅₅ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₁ (ω₅₅ (fsuc fzero)) refl refl refl k))
go₅₅ T₀ T₁ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₂ (ω₅₅ fzero) refl refl refl k))
go₅₅ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₂ (ω₅₅ (fsuc (fsuc fzero))) refl refl refl k))
go₅₅ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₁ (ω₅₅ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₅₅ T₀ T₂ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₁ (ω₅₅ fzero) refl refl refl k))
go₅₅ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₂ (ω₅₅ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₅₅ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₁ (ω₅₅ (fsuc (fsuc fzero))) refl refl refl k))
go₅₅ T₁ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₁ (ω₅₅ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₅₅ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₁ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₅₅ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₁ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₅₅ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₁ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₅₅ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₁ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₅₅ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₁ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₅₅ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₁ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₅₅ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₁ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₅₅ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₁ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₅₅ T₂ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₂ (ω₅₅ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₅₅ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₂ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₅₅ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₂ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₅₅ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₂ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₅₅ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₂ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₅₅ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₂ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₅₅ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₂ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₅₅ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₂ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₅₅ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₂ (ω₅₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))

cov₅₅ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₅₅ i k))))
cov₅₅ a (k , hk) = go₅₅ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 002202020（无转置）
L₅₅ₚ0 : Mat₃
L₅₅ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₅ₚ0 : Mat₃
R₅₅ₚ0 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₅₅ₚ0 : Mat₃
L̂₅₅ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₅ₚ0 : Mat₃
R̂₅₅ₚ0 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₅₅ₚ0 : Fin 2 → Mat₃
C₅₅ₚ0 k = (mm₃ L₅₅ₚ0 (mm₃ (B₇ k) R₅₅ₚ0))
A₅₅ₚ0 : Fin 2 → Fin 3 → Trit
A₅₅ₚ0 fzero = vec₃ T₁ T₀ T₂
A₅₅ₚ0 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₅₅ₚ0 : ∀ k i j → sumFin (λ l → (A₅₅ₚ0 k l) ⊗ (B₅₅ l i j)) ≡ (C₅₅ₚ0 k i j)
eqA₅₅ₚ0 fzero fzero fzero = refl
eqA₅₅ₚ0 fzero fzero (fsuc fzero) = refl
eqA₅₅ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ0 fzero (fsuc fzero) fzero = refl
eqA₅₅ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ0 (fsuc fzero) fzero fzero = refl
eqA₅₅ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₅ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₅₅ₚ0 (C₅₅ₚ0 k)) R̂₅₅ₚ0) i j ≡ (B₇ k i j)
eqB₅₅ₚ0 fzero fzero fzero = refl
eqB₅₅ₚ0 fzero fzero (fsuc fzero) = refl
eqB₅₅ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ0 fzero (fsuc fzero) fzero = refl
eqB₅₅ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ0 (fsuc fzero) fzero fzero = refl
eqB₅₅ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₅ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₅ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₚ0 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₚ0 {r} ρ = V₇-bound r (transport-mat C₅₅ₚ0 L̂₅₅ₚ0 R̂₅₅ₚ0 B₇ eqB₅₅ₚ0 (to-basis C₅₅ₚ0 (leaf-coef B₅₅ A₅₅ₚ0 C₅₅ₚ0 eqA₅₅ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 345 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₅ₚ0 : Fin 1 → Fin 13
Sel₅₅ₚ0 fzero = fzero
o₅₅ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₅ₚ0 q ≡ i)) → sumFin (λ k → (A₅₅ₚ0 c k) ⊗ (ω₅₅ i k)) ≡ T₀
o₅₅ₚ0 fzero .(Sel₅₅ₚ0 fzero) (fzero , refl) = refl
o₅₅ₚ0 (fsuc fzero) .(Sel₅₅ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₅ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₅ₚ0 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₅₅ (Pos 3) (Out 3) T₅₅ (suc j) p b
lf₅₅ₚ0 pos pos-inj s pick h =
  leaf′ A₅₅ₚ0 pos pos-inj (λ q → Sel₅₅ₚ0 (s q)) pick (λ c q → o₅₅ₚ0 c (Sel₅₅ₚ0 (s q)) (s q , refl)) 9 hyp₅₅ₚ0 h

--   块 1: 目标轨道 11（backtracking, 界 10）, 见证 q_l = 010100001, q_t = 000000000, s_r = 010002220（无转置）
L₅₅ₚ1 : Mat₃
L₅₅ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₅ₚ1 : Mat₃
R₅₅ₚ1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₅₅ₚ1 : Mat₃
L̂₅₅ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₅ₚ1 : Mat₃
R̂₅₅ₚ1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₅₅ₚ1 : Fin 2 → Mat₃
C₅₅ₚ1 k = (mm₃ L₅₅ₚ1 (mm₃ (B₁₁ k) R₅₅ₚ1))
A₅₅ₚ1 : Fin 2 → Fin 3 → Trit
A₅₅ₚ1 fzero = vec₃ T₂ T₁ T₀
A₅₅ₚ1 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₅₅ₚ1 : ∀ k i j → sumFin (λ l → (A₅₅ₚ1 k l) ⊗ (B₅₅ l i j)) ≡ (C₅₅ₚ1 k i j)
eqA₅₅ₚ1 fzero fzero fzero = refl
eqA₅₅ₚ1 fzero fzero (fsuc fzero) = refl
eqA₅₅ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ1 fzero (fsuc fzero) fzero = refl
eqA₅₅ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ1 (fsuc fzero) fzero fzero = refl
eqA₅₅ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₅ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₅₅ₚ1 (C₅₅ₚ1 k)) R̂₅₅ₚ1) i j ≡ (B₁₁ k i j)
eqB₅₅ₚ1 fzero fzero fzero = refl
eqB₅₅ₚ1 fzero fzero (fsuc fzero) = refl
eqB₅₅ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ1 fzero (fsuc fzero) fzero = refl
eqB₅₅ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ1 (fsuc fzero) fzero fzero = refl
eqB₅₅ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₅ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₅ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₚ1 c k) ⊗ (T₅₅ k y z))) r → 10 ≤ r
hyp₅₅ₚ1 {r} ρ = V₁₁-bound r (transport-mat C₅₅ₚ1 L̂₅₅ₚ1 R̂₅₅ₚ1 B₁₁ eqB₅₅ₚ1 (to-basis C₅₅ₚ1 (leaf-coef B₅₅ A₅₅ₚ1 C₅₅ₚ1 eqA₅₅ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 106 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₅ₚ1 : Fin 1 → Fin 13
Sel₅₅ₚ1 fzero = (fsuc fzero)
o₅₅ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₅ₚ1 q ≡ i)) → sumFin (λ k → (A₅₅ₚ1 c k) ⊗ (ω₅₅ i k)) ≡ T₀
o₅₅ₚ1 fzero .(Sel₅₅ₚ1 fzero) (fzero , refl) = refl
o₅₅ₚ1 (fsuc fzero) .(Sel₅₅ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₅ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₅ₚ1 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₅₅ (Pos 3) (Out 3) T₅₅ (suc j) p b
lf₅₅ₚ1 pos pos-inj s pick h =
  leaf′ A₅₅ₚ1 pos pos-inj (λ q → Sel₅₅ₚ1 (s q)) pick (λ c q → o₅₅ₚ1 c (Sel₅₅ₚ1 (s q)) (s q , refl)) 10 hyp₅₅ₚ1 h

--   块 2: 目标轨道 12（flatten, 界 9）, 见证 q_l = 101210001, q_t = 000000000, s_r = 120022002（无转置）
L₅₅ₚ2 : Mat₃
L₅₅ₚ2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₅ₚ2 : Mat₃
R₅₅ₚ2 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₅ₚ2 : Mat₃
L̂₅₅ₚ2 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₅ₚ2 : Mat₃
R̂₅₅ₚ2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₅ₚ2 : Fin 2 → Mat₃
C₅₅ₚ2 k = (mm₃ L₅₅ₚ2 (mm₃ (B₁₂ k) R₅₅ₚ2))
A₅₅ₚ2 : Fin 2 → Fin 3 → Trit
A₅₅ₚ2 fzero = vec₃ T₂ T₂ T₁
A₅₅ₚ2 (fsuc fzero) = vec₃ T₁ T₀ T₀
eqA₅₅ₚ2 : ∀ k i j → sumFin (λ l → (A₅₅ₚ2 k l) ⊗ (B₅₅ l i j)) ≡ (C₅₅ₚ2 k i j)
eqA₅₅ₚ2 fzero fzero fzero = refl
eqA₅₅ₚ2 fzero fzero (fsuc fzero) = refl
eqA₅₅ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ2 fzero (fsuc fzero) fzero = refl
eqA₅₅ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ2 (fsuc fzero) fzero fzero = refl
eqA₅₅ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₅ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₅₅ₚ2 (C₅₅ₚ2 k)) R̂₅₅ₚ2) i j ≡ (B₁₂ k i j)
eqB₅₅ₚ2 fzero fzero fzero = refl
eqB₅₅ₚ2 fzero fzero (fsuc fzero) = refl
eqB₅₅ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ2 fzero (fsuc fzero) fzero = refl
eqB₅₅ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ2 (fsuc fzero) fzero fzero = refl
eqB₅₅ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₅ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₅ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₚ2 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₚ2 {r} ρ = V₁₂-bound r (transport-mat C₅₅ₚ2 L̂₅₅ₚ2 R̂₅₅ₚ2 B₁₂ eqB₅₅ₚ2 (to-basis C₅₅ₚ2 (leaf-coef B₅₅ A₅₅ₚ2 C₅₅ₚ2 eqA₅₅ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 25 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₅ₚ2 : Fin 1 → Fin 13
Sel₅₅ₚ2 fzero = (fsuc (fsuc fzero))
o₅₅ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₅ₚ2 q ≡ i)) → sumFin (λ k → (A₅₅ₚ2 c k) ⊗ (ω₅₅ i k)) ≡ T₀
o₅₅ₚ2 fzero .(Sel₅₅ₚ2 fzero) (fzero , refl) = refl
o₅₅ₚ2 (fsuc fzero) .(Sel₅₅ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₅ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₅ₚ2 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₅₅ (Pos 3) (Out 3) T₅₅ (suc j) p b
lf₅₅ₚ2 pos pos-inj s pick h =
  leaf′ A₅₅ₚ2 pos pos-inj (λ q → Sel₅₅ₚ2 (s q)) pick (λ c q → o₅₅ₚ2 c (Sel₅₅ₚ2 (s q)) (s q , refl)) 9 hyp₅₅ₚ2 h

--   块 3: 目标轨道 12（flatten, 界 9）, 见证 q_l = 201210001, q_t = 000000000, s_r = 220021002（无转置）
L₅₅ₚ3 : Mat₃
L₅₅ₚ3 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₅ₚ3 : Mat₃
R₅₅ₚ3 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₅ₚ3 : Mat₃
L̂₅₅ₚ3 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₅ₚ3 : Mat₃
R̂₅₅ₚ3 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₅ₚ3 : Fin 2 → Mat₃
C₅₅ₚ3 k = (mm₃ L₅₅ₚ3 (mm₃ (B₁₂ k) R₅₅ₚ3))
A₅₅ₚ3 : Fin 2 → Fin 3 → Trit
A₅₅ₚ3 fzero = vec₃ T₂ T₁ T₁
A₅₅ₚ3 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₅₅ₚ3 : ∀ k i j → sumFin (λ l → (A₅₅ₚ3 k l) ⊗ (B₅₅ l i j)) ≡ (C₅₅ₚ3 k i j)
eqA₅₅ₚ3 fzero fzero fzero = refl
eqA₅₅ₚ3 fzero fzero (fsuc fzero) = refl
eqA₅₅ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ3 fzero (fsuc fzero) fzero = refl
eqA₅₅ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ3 (fsuc fzero) fzero fzero = refl
eqA₅₅ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₅ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₅₅ₚ3 (C₅₅ₚ3 k)) R̂₅₅ₚ3) i j ≡ (B₁₂ k i j)
eqB₅₅ₚ3 fzero fzero fzero = refl
eqB₅₅ₚ3 fzero fzero (fsuc fzero) = refl
eqB₅₅ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ3 fzero (fsuc fzero) fzero = refl
eqB₅₅ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ3 (fsuc fzero) fzero fzero = refl
eqB₅₅ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₅ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₅ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₚ3 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₚ3 {r} ρ = V₁₂-bound r (transport-mat C₅₅ₚ3 L̂₅₅ₚ3 R̂₅₅ₚ3 B₁₂ eqB₅₅ₚ3 (to-basis C₅₅ₚ3 (leaf-coef B₅₅ A₅₅ₚ3 C₅₅ₚ3 eqA₅₅ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 11 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₅ₚ3 : Fin 1 → Fin 13
Sel₅₅ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₅₅ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₅ₚ3 q ≡ i)) → sumFin (λ k → (A₅₅ₚ3 c k) ⊗ (ω₅₅ i k)) ≡ T₀
o₅₅ₚ3 fzero .(Sel₅₅ₚ3 fzero) (fzero , refl) = refl
o₅₅ₚ3 (fsuc fzero) .(Sel₅₅ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₅ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₅ₚ3 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₅₅ (Pos 3) (Out 3) T₅₅ (suc j) p b
lf₅₅ₚ3 pos pos-inj s pick h =
  leaf′ A₅₅ₚ3 pos pos-inj (λ q → Sel₅₅ₚ3 (s q)) pick (λ c q → o₅₅ₚ3 c (Sel₅₅ₚ3 (s q)) (s q , refl)) 9 hyp₅₅ₚ3 h

--   块 4: 目标轨道 13（backtracking, 界 11）, 见证 q_l = 100001010, q_t = 000000000, s_r = 200020002（无转置）
L₅₅ₚ4 : Mat₃
L₅₅ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₅ₚ4 : Mat₃
R₅₅ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₅ₚ4 : Mat₃
L̂₅₅ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₅₅ₚ4 : Mat₃
R̂₅₅ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₅ₚ4 : Fin 2 → Mat₃
C₅₅ₚ4 k = (mm₃ L₅₅ₚ4 (mm₃ (B₁₃ k) R₅₅ₚ4))
A₅₅ₚ4 : Fin 2 → Fin 3 → Trit
A₅₅ₚ4 fzero = vec₃ T₀ T₂ T₀
A₅₅ₚ4 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₅₅ₚ4 : ∀ k i j → sumFin (λ l → (A₅₅ₚ4 k l) ⊗ (B₅₅ l i j)) ≡ (C₅₅ₚ4 k i j)
eqA₅₅ₚ4 fzero fzero fzero = refl
eqA₅₅ₚ4 fzero fzero (fsuc fzero) = refl
eqA₅₅ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ4 fzero (fsuc fzero) fzero = refl
eqA₅₅ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ4 (fsuc fzero) fzero fzero = refl
eqA₅₅ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₅ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₅₅ₚ4 (C₅₅ₚ4 k)) R̂₅₅ₚ4) i j ≡ (B₁₃ k i j)
eqB₅₅ₚ4 fzero fzero fzero = refl
eqB₅₅ₚ4 fzero fzero (fsuc fzero) = refl
eqB₅₅ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ4 fzero (fsuc fzero) fzero = refl
eqB₅₅ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ4 (fsuc fzero) fzero fzero = refl
eqB₅₅ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₅ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₅ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₚ4 c k) ⊗ (T₅₅ k y z))) r → 11 ≤ r
hyp₅₅ₚ4 {r} ρ = V₁₃-bound r (transport-mat C₅₅ₚ4 L̂₅₅ₚ4 R̂₅₅ₚ4 B₁₃ eqB₅₅ₚ4 (to-basis C₅₅ₚ4 (leaf-coef B₅₅ A₅₅ₚ4 C₅₅ₚ4 eqA₅₅ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 48 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₅ₚ4 : Fin 1 → Fin 13
Sel₅₅ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₅₅ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₅ₚ4 q ≡ i)) → sumFin (λ k → (A₅₅ₚ4 c k) ⊗ (ω₅₅ i k)) ≡ T₀
o₅₅ₚ4 fzero .(Sel₅₅ₚ4 fzero) (fzero , refl) = refl
o₅₅ₚ4 (fsuc fzero) .(Sel₅₅ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₅ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₅ₚ4 (s q)) → 12 ≤ m + 11 → BT 13 12 3 ω₅₅ (Pos 3) (Out 3) T₅₅ (suc j) p b
lf₅₅ₚ4 pos pos-inj s pick h =
  leaf′ A₅₅ₚ4 pos pos-inj (λ q → Sel₅₅ₚ4 (s q)) pick (λ c q → o₅₅ₚ4 c (Sel₅₅ₚ4 (s q)) (s q , refl)) 11 hyp₅₅ₚ4 h

--   块 5: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 210011010, q_t = 000000000, s_r = 120100112（无转置）
L₅₅ₚ5 : Mat₃
L₅₅ₚ5 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₅ₚ5 : Mat₃
R₅₅ₚ5 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₅ₚ5 : Mat₃
L̂₅₅ₚ5 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₅ₚ5 : Mat₃
R̂₅₅ₚ5 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₅ₚ5 : Fin 2 → Mat₃
C₅₅ₚ5 k = (mm₃ L₅₅ₚ5 (mm₃ (B₁₄ k) R₅₅ₚ5))
A₅₅ₚ5 : Fin 2 → Fin 3 → Trit
A₅₅ₚ5 fzero = vec₃ T₁ T₁ T₂
A₅₅ₚ5 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₅₅ₚ5 : ∀ k i j → sumFin (λ l → (A₅₅ₚ5 k l) ⊗ (B₅₅ l i j)) ≡ (C₅₅ₚ5 k i j)
eqA₅₅ₚ5 fzero fzero fzero = refl
eqA₅₅ₚ5 fzero fzero (fsuc fzero) = refl
eqA₅₅ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ5 fzero (fsuc fzero) fzero = refl
eqA₅₅ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ5 (fsuc fzero) fzero fzero = refl
eqA₅₅ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₅ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₅₅ₚ5 (C₅₅ₚ5 k)) R̂₅₅ₚ5) i j ≡ (B₁₄ k i j)
eqB₅₅ₚ5 fzero fzero fzero = refl
eqB₅₅ₚ5 fzero fzero (fsuc fzero) = refl
eqB₅₅ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ5 fzero (fsuc fzero) fzero = refl
eqB₅₅ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ5 (fsuc fzero) fzero fzero = refl
eqB₅₅ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₅ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₅ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₚ5 c k) ⊗ (T₅₅ k y z))) r → 10 ≤ r
hyp₅₅ₚ5 {r} ρ = V₁₄-bound r (transport-mat C₅₅ₚ5 L̂₅₅ₚ5 R̂₅₅ₚ5 B₁₄ eqB₅₅ₚ5 (to-basis C₅₅ₚ5 (leaf-coef B₅₅ A₅₅ₚ5 C₅₅ₚ5 eqA₅₅ₚ5 ρ)))

--   这一块的叶子用到的候选编号（升序）[5], 叶子 24 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₅ₚ5 : Fin 1 → Fin 13
Sel₅₅ₚ5 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
o₅₅ₚ5 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₅ₚ5 q ≡ i)) → sumFin (λ k → (A₅₅ₚ5 c k) ⊗ (ω₅₅ i k)) ≡ T₀
o₅₅ₚ5 fzero .(Sel₅₅ₚ5 fzero) (fzero , refl) = refl
o₅₅ₚ5 (fsuc fzero) .(Sel₅₅ₚ5 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₅ₚ5 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₅ₚ5 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₅₅ (Pos 3) (Out 3) T₅₅ (suc j) p b
lf₅₅ₚ5 pos pos-inj s pick h =
  leaf′ A₅₅ₚ5 pos pos-inj (λ q → Sel₅₅ₚ5 (s q)) pick (λ c q → o₅₅ₚ5 c (Sel₅₅ₚ5 (s q)) (s q , refl)) 10 hyp₅₅ₚ5 h

--   块 6: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 210021010, q_t = 000000000, s_r = 220200122（无转置）
L₅₅ₚ6 : Mat₃
L₅₅ₚ6 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₅ₚ6 : Mat₃
R₅₅ₚ6 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₅ₚ6 : Mat₃
L̂₅₅ₚ6 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₅ₚ6 : Mat₃
R̂₅₅ₚ6 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₅ₚ6 : Fin 2 → Mat₃
C₅₅ₚ6 k = (mm₃ L₅₅ₚ6 (mm₃ (B₁₄ k) R₅₅ₚ6))
A₅₅ₚ6 : Fin 2 → Fin 3 → Trit
A₅₅ₚ6 fzero = vec₃ T₂ T₁ T₁
A₅₅ₚ6 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₅₅ₚ6 : ∀ k i j → sumFin (λ l → (A₅₅ₚ6 k l) ⊗ (B₅₅ l i j)) ≡ (C₅₅ₚ6 k i j)
eqA₅₅ₚ6 fzero fzero fzero = refl
eqA₅₅ₚ6 fzero fzero (fsuc fzero) = refl
eqA₅₅ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ6 fzero (fsuc fzero) fzero = refl
eqA₅₅ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ6 (fsuc fzero) fzero fzero = refl
eqA₅₅ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₅ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₅₅ₚ6 (C₅₅ₚ6 k)) R̂₅₅ₚ6) i j ≡ (B₁₄ k i j)
eqB₅₅ₚ6 fzero fzero fzero = refl
eqB₅₅ₚ6 fzero fzero (fsuc fzero) = refl
eqB₅₅ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ6 fzero (fsuc fzero) fzero = refl
eqB₅₅ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ6 (fsuc fzero) fzero fzero = refl
eqB₅₅ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₅ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₅ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₚ6 c k) ⊗ (T₅₅ k y z))) r → 10 ≤ r
hyp₅₅ₚ6 {r} ρ = V₁₄-bound r (transport-mat C₅₅ₚ6 L̂₅₅ₚ6 R̂₅₅ₚ6 B₁₄ eqB₅₅ₚ6 (to-basis C₅₅ₚ6 (leaf-coef B₅₅ A₅₅ₚ6 C₅₅ₚ6 eqA₅₅ₚ6 ρ)))

--   这一块的叶子用到的候选编号（升序）[6], 叶子 12 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₅ₚ6 : Fin 1 → Fin 13
Sel₅₅ₚ6 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
o₅₅ₚ6 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₅ₚ6 q ≡ i)) → sumFin (λ k → (A₅₅ₚ6 c k) ⊗ (ω₅₅ i k)) ≡ T₀
o₅₅ₚ6 fzero .(Sel₅₅ₚ6 fzero) (fzero , refl) = refl
o₅₅ₚ6 (fsuc fzero) .(Sel₅₅ₚ6 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₅ₚ6 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₅ₚ6 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₅₅ (Pos 3) (Out 3) T₅₅ (suc j) p b
lf₅₅ₚ6 pos pos-inj s pick h =
  leaf′ A₅₅ₚ6 pos pos-inj (λ q → Sel₅₅ₚ6 (s q)) pick (λ c q → o₅₅ₚ6 c (Sel₅₅ₚ6 (s q)) (s q , refl)) 10 hyp₅₅ₚ6 h

--   块 7: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 110001010, q_t = 000000000, s_r = 020200102（无转置）
L₅₅ₚ7 : Mat₃
L₅₅ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₅ₚ7 : Mat₃
R₅₅ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₅ₚ7 : Mat₃
L̂₅₅ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₅₅ₚ7 : Mat₃
R̂₅₅ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₅ₚ7 : Fin 2 → Mat₃
C₅₅ₚ7 k = (mm₃ L₅₅ₚ7 (mm₃ (B₁₆ k) R₅₅ₚ7))
A₅₅ₚ7 : Fin 2 → Fin 3 → Trit
A₅₅ₚ7 fzero = vec₃ T₁ T₀ T₁
A₅₅ₚ7 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₅₅ₚ7 : ∀ k i j → sumFin (λ l → (A₅₅ₚ7 k l) ⊗ (B₅₅ l i j)) ≡ (C₅₅ₚ7 k i j)
eqA₅₅ₚ7 fzero fzero fzero = refl
eqA₅₅ₚ7 fzero fzero (fsuc fzero) = refl
eqA₅₅ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ7 fzero (fsuc fzero) fzero = refl
eqA₅₅ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ7 (fsuc fzero) fzero fzero = refl
eqA₅₅ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₅ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₅₅ₚ7 (C₅₅ₚ7 k)) R̂₅₅ₚ7) i j ≡ (B₁₆ k i j)
eqB₅₅ₚ7 fzero fzero fzero = refl
eqB₅₅ₚ7 fzero fzero (fsuc fzero) = refl
eqB₅₅ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ7 fzero (fsuc fzero) fzero = refl
eqB₅₅ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ7 (fsuc fzero) fzero fzero = refl
eqB₅₅ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₅ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₅ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₚ7 c k) ⊗ (T₅₅ k y z))) r → 11 ≤ r
hyp₅₅ₚ7 {r} ρ = V₁₆-bound r (transport-mat C₅₅ₚ7 L̂₅₅ₚ7 R̂₅₅ₚ7 B₁₆ eqB₅₅ₚ7 (to-basis C₅₅ₚ7 (leaf-coef B₅₅ A₅₅ₚ7 C₅₅ₚ7 eqA₅₅ₚ7 ρ)))


--   块 8: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010021111, q_t = 000000000, s_r = 102220020（无转置）
L₅₅ₚ8 : Mat₃
L₅₅ₚ8 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₅ₚ8 : Mat₃
R₅₅ₚ8 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₅ₚ8 : Mat₃
L̂₅₅ₚ8 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₅₅ₚ8 : Mat₃
R̂₅₅ₚ8 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₅₅ₚ8 : Fin 2 → Mat₃
C₅₅ₚ8 k = (mm₃ L₅₅ₚ8 (mm₃ (B₁₄ k) R₅₅ₚ8))
A₅₅ₚ8 : Fin 2 → Fin 3 → Trit
A₅₅ₚ8 fzero = vec₃ T₂ T₀ T₂
A₅₅ₚ8 (fsuc fzero) = vec₃ T₂ T₁ T₁
eqA₅₅ₚ8 : ∀ k i j → sumFin (λ l → (A₅₅ₚ8 k l) ⊗ (B₅₅ l i j)) ≡ (C₅₅ₚ8 k i j)
eqA₅₅ₚ8 fzero fzero fzero = refl
eqA₅₅ₚ8 fzero fzero (fsuc fzero) = refl
eqA₅₅ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ8 fzero (fsuc fzero) fzero = refl
eqA₅₅ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ8 (fsuc fzero) fzero fzero = refl
eqA₅₅ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₅ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₅₅ₚ8 (C₅₅ₚ8 k)) R̂₅₅ₚ8) i j ≡ (B₁₄ k i j)
eqB₅₅ₚ8 fzero fzero fzero = refl
eqB₅₅ₚ8 fzero fzero (fsuc fzero) = refl
eqB₅₅ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ8 fzero (fsuc fzero) fzero = refl
eqB₅₅ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ8 (fsuc fzero) fzero fzero = refl
eqB₅₅ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₅ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₅ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₚ8 c k) ⊗ (T₅₅ k y z))) r → 10 ≤ r
hyp₅₅ₚ8 {r} ρ = V₁₄-bound r (transport-mat C₅₅ₚ8 L̂₅₅ₚ8 R̂₅₅ₚ8 B₁₄ eqB₅₅ₚ8 (to-basis C₅₅ₚ8 (leaf-coef B₅₅ A₅₅ₚ8 C₅₅ₚ8 eqA₅₅ₚ8 ρ)))

--   这一块的叶子用到的候选编号（升序）[8], 叶子 6 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₅ₚ8 : Fin 1 → Fin 13
Sel₅₅ₚ8 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
o₅₅ₚ8 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₅ₚ8 q ≡ i)) → sumFin (λ k → (A₅₅ₚ8 c k) ⊗ (ω₅₅ i k)) ≡ T₀
o₅₅ₚ8 fzero .(Sel₅₅ₚ8 fzero) (fzero , refl) = refl
o₅₅ₚ8 (fsuc fzero) .(Sel₅₅ₚ8 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₅ₚ8 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₅ₚ8 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₅₅ (Pos 3) (Out 3) T₅₅ (suc j) p b
lf₅₅ₚ8 pos pos-inj s pick h =
  leaf′ A₅₅ₚ8 pos pos-inj (λ q → Sel₅₅ₚ8 (s q)) pick (λ c q → o₅₅ₚ8 c (Sel₅₅ₚ8 (s q)) (s q , refl)) 10 hyp₅₅ₚ8 h

--   块 9: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010011221, q_t = 000000000, s_r = 201210020（无转置）
L₅₅ₚ9 : Mat₃
L₅₅ₚ9 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₅ₚ9 : Mat₃
R₅₅ₚ9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₅ₚ9 : Mat₃
L̂₅₅ₚ9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₅₅ₚ9 : Mat₃
R̂₅₅ₚ9 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₅₅ₚ9 : Fin 2 → Mat₃
C₅₅ₚ9 k = (mm₃ L₅₅ₚ9 (mm₃ (B₁₄ k) R₅₅ₚ9))
A₅₅ₚ9 : Fin 2 → Fin 3 → Trit
A₅₅ₚ9 fzero = vec₃ T₂ T₀ T₂
A₅₅ₚ9 (fsuc fzero) = vec₃ T₁ T₁ T₂
eqA₅₅ₚ9 : ∀ k i j → sumFin (λ l → (A₅₅ₚ9 k l) ⊗ (B₅₅ l i j)) ≡ (C₅₅ₚ9 k i j)
eqA₅₅ₚ9 fzero fzero fzero = refl
eqA₅₅ₚ9 fzero fzero (fsuc fzero) = refl
eqA₅₅ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ9 fzero (fsuc fzero) fzero = refl
eqA₅₅ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ9 (fsuc fzero) fzero fzero = refl
eqA₅₅ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₅ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₅₅ₚ9 (C₅₅ₚ9 k)) R̂₅₅ₚ9) i j ≡ (B₁₄ k i j)
eqB₅₅ₚ9 fzero fzero fzero = refl
eqB₅₅ₚ9 fzero fzero (fsuc fzero) = refl
eqB₅₅ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ9 fzero (fsuc fzero) fzero = refl
eqB₅₅ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ9 (fsuc fzero) fzero fzero = refl
eqB₅₅ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₅ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₅ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₚ9 c k) ⊗ (T₅₅ k y z))) r → 10 ≤ r
hyp₅₅ₚ9 {r} ρ = V₁₄-bound r (transport-mat C₅₅ₚ9 L̂₅₅ₚ9 R̂₅₅ₚ9 B₁₄ eqB₅₅ₚ9 (to-basis C₅₅ₚ9 (leaf-coef B₅₅ A₅₅ₚ9 C₅₅ₚ9 eqA₅₅ₚ9 ρ)))


--   块 10: 目标轨道 15（flatten, 界 9）, 见证 q_l = 021011210, q_t = 000000000, s_r = 202220120（无转置）
L₅₅ₚ10 : Mat₃
L₅₅ₚ10 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₅ₚ10 : Mat₃
R₅₅ₚ10 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₅ₚ10 : Mat₃
L̂₅₅ₚ10 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₅₅ₚ10 : Mat₃
R̂₅₅ₚ10 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₅₅ₚ10 : Fin 2 → Mat₃
C₅₅ₚ10 k = (mm₃ L₅₅ₚ10 (mm₃ (B₁₅ k) R₅₅ₚ10))
A₅₅ₚ10 : Fin 2 → Fin 3 → Trit
A₅₅ₚ10 fzero = vec₃ T₂ T₀ T₁
A₅₅ₚ10 (fsuc fzero) = vec₃ T₁ T₂ T₂
eqA₅₅ₚ10 : ∀ k i j → sumFin (λ l → (A₅₅ₚ10 k l) ⊗ (B₅₅ l i j)) ≡ (C₅₅ₚ10 k i j)
eqA₅₅ₚ10 fzero fzero fzero = refl
eqA₅₅ₚ10 fzero fzero (fsuc fzero) = refl
eqA₅₅ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ10 fzero (fsuc fzero) fzero = refl
eqA₅₅ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ10 (fsuc fzero) fzero fzero = refl
eqA₅₅ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₅ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₅₅ₚ10 (C₅₅ₚ10 k)) R̂₅₅ₚ10) i j ≡ (B₁₅ k i j)
eqB₅₅ₚ10 fzero fzero fzero = refl
eqB₅₅ₚ10 fzero fzero (fsuc fzero) = refl
eqB₅₅ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ10 fzero (fsuc fzero) fzero = refl
eqB₅₅ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ10 (fsuc fzero) fzero fzero = refl
eqB₅₅ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₅ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₅ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₚ10 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₚ10 {r} ρ = V₁₅-bound r (transport-mat C₅₅ₚ10 L̂₅₅ₚ10 R̂₅₅ₚ10 B₁₅ eqB₅₅ₚ10 (to-basis C₅₅ₚ10 (leaf-coef B₅₅ A₅₅ₚ10 C₅₅ₚ10 eqA₅₅ₚ10 ρ)))


--   块 11: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 211011010, q_t = 000000000, s_r = 010220202（无转置）
L₅₅ₚ11 : Mat₃
L₅₅ₚ11 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₅ₚ11 : Mat₃
R₅₅ₚ11 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₅ₚ11 : Mat₃
L̂₅₅ₚ11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₅ₚ11 : Mat₃
R̂₅₅ₚ11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₅ₚ11 : Fin 2 → Mat₃
C₅₅ₚ11 k = (mm₃ L₅₅ₚ11 (mm₃ (B₁₆ k) R₅₅ₚ11))
A₅₅ₚ11 : Fin 2 → Fin 3 → Trit
A₅₅ₚ11 fzero = vec₃ T₁ T₀ T₂
A₅₅ₚ11 (fsuc fzero) = vec₃ T₂ T₁ T₂
eqA₅₅ₚ11 : ∀ k i j → sumFin (λ l → (A₅₅ₚ11 k l) ⊗ (B₅₅ l i j)) ≡ (C₅₅ₚ11 k i j)
eqA₅₅ₚ11 fzero fzero fzero = refl
eqA₅₅ₚ11 fzero fzero (fsuc fzero) = refl
eqA₅₅ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ11 fzero (fsuc fzero) fzero = refl
eqA₅₅ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ11 (fsuc fzero) fzero fzero = refl
eqA₅₅ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₅ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₅₅ₚ11 (C₅₅ₚ11 k)) R̂₅₅ₚ11) i j ≡ (B₁₆ k i j)
eqB₅₅ₚ11 fzero fzero fzero = refl
eqB₅₅ₚ11 fzero fzero (fsuc fzero) = refl
eqB₅₅ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ11 fzero (fsuc fzero) fzero = refl
eqB₅₅ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ11 (fsuc fzero) fzero fzero = refl
eqB₅₅ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₅ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₅ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₚ11 c k) ⊗ (T₅₅ k y z))) r → 11 ≤ r
hyp₅₅ₚ11 {r} ρ = V₁₆-bound r (transport-mat C₅₅ₚ11 L̂₅₅ₚ11 R̂₅₅ₚ11 B₁₆ eqB₅₅ₚ11 (to-basis C₅₅ₚ11 (leaf-coef B₅₅ A₅₅ₚ11 C₅₅ₚ11 eqA₅₅ₚ11 ρ)))


--   块 12: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 121021010, q_t = 000000000, s_r = 020120202（无转置）
L₅₅ₚ12 : Mat₃
L₅₅ₚ12 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₅ₚ12 : Mat₃
R₅₅ₚ12 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₅ₚ12 : Mat₃
L̂₅₅ₚ12 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₅ₚ12 : Mat₃
R̂₅₅ₚ12 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₅ₚ12 : Fin 2 → Mat₃
C₅₅ₚ12 k = (mm₃ L₅₅ₚ12 (mm₃ (B₁₆ k) R₅₅ₚ12))
A₅₅ₚ12 : Fin 2 → Fin 3 → Trit
A₅₅ₚ12 fzero = vec₃ T₂ T₀ T₁
A₅₅ₚ12 (fsuc fzero) = vec₃ T₂ T₂ T₂
eqA₅₅ₚ12 : ∀ k i j → sumFin (λ l → (A₅₅ₚ12 k l) ⊗ (B₅₅ l i j)) ≡ (C₅₅ₚ12 k i j)
eqA₅₅ₚ12 fzero fzero fzero = refl
eqA₅₅ₚ12 fzero fzero (fsuc fzero) = refl
eqA₅₅ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ12 fzero (fsuc fzero) fzero = refl
eqA₅₅ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ12 (fsuc fzero) fzero fzero = refl
eqA₅₅ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₅ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₅₅ₚ12 (C₅₅ₚ12 k)) R̂₅₅ₚ12) i j ≡ (B₁₆ k i j)
eqB₅₅ₚ12 fzero fzero fzero = refl
eqB₅₅ₚ12 fzero fzero (fsuc fzero) = refl
eqB₅₅ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ12 fzero (fsuc fzero) fzero = refl
eqB₅₅ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ12 (fsuc fzero) fzero fzero = refl
eqB₅₅ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₅ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₅ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₅ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₅ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₚ12 c k) ⊗ (T₅₅ k y z))) r → 11 ≤ r
hyp₅₅ₚ12 {r} ρ = V₁₆-bound r (transport-mat C₅₅ₚ12 L̂₅₅ₚ12 R̂₅₅ₚ12 B₁₆ eqB₅₅ₚ12 (to-basis C₅₅ₚ12 (leaf-coef B₅₅ A₅₅ₚ12 C₅₅ₚ12 eqA₅₅ₚ12 ρ)))


-- 叶子（847 片: 直线 252、平面 595）: 路径、mask 选中的格（证书从最早的一格数起; 内核的 path-nth 从最新数起, 所以格取 n−1−格）
--   叶 0: 路径 (0, 0, 0), 选格 [0, 1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ0 : Fin 3 → Fin 1
s₅₅ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1: 路径 (1, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ1 : Fin 3 → Fin 1
s₅₅ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2: 路径 (1, 1), 选格 [0, 1], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ2 : Fin 2 → Fin 1
s₅₅ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 3: 路径 (2, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ3 : Fin 3 → Fin 1
s₅₅ₗ3 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 4: 路径 (2, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ4 : Fin 3 → Fin 1
s₅₅ₗ4 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 5: 路径 (2, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ5 : Fin 2 → Fin 1
s₅₅ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 6: 路径 (2, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ6 : Fin 3 → Fin 1
s₅₅ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 7: 路径 (2, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ7 : Fin 3 → Fin 1
s₅₅ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 8: 路径 (2, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ8 : Fin 2 → Fin 1
s₅₅ₗ8 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 9: 路径 (2, 2, 2), 选格 [0, 1, 2], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ9 : Fin 3 → Fin 1
s₅₅ₗ9 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 10: 路径 (3, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ10 : Fin 3 → Fin 1
s₅₅ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 11: 路径 (3, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ11 : Fin 3 → Fin 1
s₅₅ₗ11 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 12: 路径 (3, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ12 : Fin 2 → Fin 1
s₅₅ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 13: 路径 (3, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ13 : Fin 3 → Fin 1
s₅₅ₗ13 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 14: 路径 (3, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ14 : Fin 3 → Fin 1
s₅₅ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 15: 路径 (3, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ15 : Fin 2 → Fin 1
s₅₅ₗ15 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 16: 路径 (3, 2, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ16 : Fin 3 → Fin 1
s₅₅ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 17: 路径 (3, 2, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ17 : Fin 3 → Fin 1
s₅₅ₗ17 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 18: 路径 (3, 2, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ18 : Fin 2 → Fin 1
s₅₅ₗ18 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 19: 路径 (3, 2, 2, 2), 选格 [1, 2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ19 : Fin 3 → Fin 1
s₅₅ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 20: 路径 (3, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ20 : Fin 3 → Fin 1
s₅₅ₗ20 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 21: 路径 (3, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ21 : Fin 3 → Fin 1
s₅₅ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 22: 路径 (3, 3, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ22 : Fin 2 → Fin 1
s₅₅ₗ22 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 23: 路径 (3, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ23 : Fin 3 → Fin 1
s₅₅ₗ23 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 24: 路径 (3, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ24 : Fin 3 → Fin 1
s₅₅ₗ24 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 25: 路径 (3, 3, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ25 : Fin 2 → Fin 1
s₅₅ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 26: 路径 (3, 3, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ26 : Fin 3 → Fin 1
s₅₅ₗ26 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 27: 路径 (3, 3, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ27 : Fin 3 → Fin 1
s₅₅ₗ27 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 28: 路径 (3, 3, 2, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ28 : Fin 2 → Fin 1
s₅₅ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 29: 路径 (3, 3, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ29 : Fin 3 → Fin 1
s₅₅ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 30: 路径 (3, 3, 3), 选格 [0, 1, 2], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ30 : Fin 3 → Fin 1
s₅₅ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 31: 路径 (4), 选格 [0], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ31 : Fin 1 → Fin 1
s₅₅ₗ31 = (λ { fzero → fzero })

--   叶 32: 路径 (5, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ32 : Fin 3 → Fin 1
s₅₅ₗ32 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 33: 路径 (5, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ33 : Fin 3 → Fin 1
s₅₅ₗ33 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 34: 路径 (5, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ34 : Fin 2 → Fin 1
s₅₅ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 35: 路径 (5, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ35 : Fin 3 → Fin 1
s₅₅ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 36: 路径 (5, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ36 : Fin 3 → Fin 1
s₅₅ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 37: 路径 (5, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ37 : Fin 2 → Fin 1
s₅₅ₗ37 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 38: 路径 (5, 2, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ38 : Fin 3 → Fin 1
s₅₅ₗ38 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 39: 路径 (5, 2, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ39 : Fin 3 → Fin 1
s₅₅ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 40: 路径 (5, 2, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ40 : Fin 2 → Fin 1
s₅₅ₗ40 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 41: 路径 (5, 2, 2, 2), 选格 [1, 2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ41 : Fin 3 → Fin 1
s₅₅ₗ41 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 42: 路径 (5, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ42 : Fin 3 → Fin 1
s₅₅ₗ42 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 43: 路径 (5, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ43 : Fin 3 → Fin 1
s₅₅ₗ43 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 44: 路径 (5, 3, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ44 : Fin 2 → Fin 1
s₅₅ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 45: 路径 (5, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ45 : Fin 3 → Fin 1
s₅₅ₗ45 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 46: 路径 (5, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ46 : Fin 3 → Fin 1
s₅₅ₗ46 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 47: 路径 (5, 3, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ47 : Fin 2 → Fin 1
s₅₅ₗ47 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 48: 路径 (5, 3, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ48 : Fin 3 → Fin 1
s₅₅ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 49: 路径 (5, 3, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ49 : Fin 3 → Fin 1
s₅₅ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 50: 路径 (5, 3, 2, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ50 : Fin 2 → Fin 1
s₅₅ₗ50 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 51: 路径 (5, 3, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ51 : Fin 3 → Fin 1
s₅₅ₗ51 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 52: 路径 (5, 3, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ52 : Fin 1 → Fin 3 → Trit
A₅₅ₗ52 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ52 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ52 c k) ⊗ (ω₅₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ52 fzero fzero = refl
orth₅₅ₗ52 fzero (fsuc fzero) = refl
orth₅₅ₗ52 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ52 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ52 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ52 = line-bound≡ B₅₅ A₅₅ₗ52 9 refl

--   叶 53: 路径 (5, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ53 : Fin 1 → Fin 1
s₅₅ₗ53 = (λ { fzero → fzero })

--   叶 54: 路径 (5, 5), 选格 [0, 1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ54 : Fin 2 → Fin 1
s₅₅ₗ54 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 55: 路径 (6, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ55 : Fin 3 → Fin 1
s₅₅ₗ55 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 56: 路径 (6, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ56 : Fin 3 → Fin 1
s₅₅ₗ56 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 57: 路径 (6, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ57 : Fin 2 → Fin 1
s₅₅ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 58: 路径 (6, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ58 : Fin 3 → Fin 1
s₅₅ₗ58 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 59: 路径 (6, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ59 : Fin 3 → Fin 1
s₅₅ₗ59 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 60: 路径 (6, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ60 : Fin 2 → Fin 1
s₅₅ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 61: 路径 (6, 2, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ61 : Fin 1 → Fin 3 → Trit
A₅₅ₗ61 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ61 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ61 c k) ⊗ (ω₅₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ61 fzero fzero = refl
orth₅₅ₗ61 fzero (fsuc fzero) = refl
orth₅₅ₗ61 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ61 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ61 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ61 = line-bound≡ B₅₅ A₅₅ₗ61 9 refl

--   叶 62: 路径 (6, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ62 : Fin 3 → Fin 1
s₅₅ₗ62 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 63: 路径 (6, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ63 : Fin 3 → Fin 1
s₅₅ₗ63 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 64: 路径 (6, 3, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ64 : Fin 2 → Fin 1
s₅₅ₗ64 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 65: 路径 (6, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ65 : Fin 3 → Fin 1
s₅₅ₗ65 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 66: 路径 (6, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ66 : Fin 3 → Fin 1
s₅₅ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 67: 路径 (6, 3, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ67 : Fin 2 → Fin 1
s₅₅ₗ67 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 68: 路径 (6, 3, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ68 : Fin 1 → Fin 3 → Trit
A₅₅ₗ68 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ68 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ68 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ68 fzero fzero = refl
orth₅₅ₗ68 fzero (fsuc fzero) = refl
orth₅₅ₗ68 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ68 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ68 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ68 = line-bound≡ B₅₅ A₅₅ₗ68 9 refl

--   叶 69: 路径 (6, 3, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ69 : Fin 3 → Fin 1
s₅₅ₗ69 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 70: 路径 (6, 3, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ70 : Fin 3 → Fin 1
s₅₅ₗ70 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 71: 路径 (6, 3, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ71 : Fin 2 → Fin 1
s₅₅ₗ71 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 72: 路径 (6, 3, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ72 : Fin 3 → Fin 1
s₅₅ₗ72 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 73: 路径 (6, 3, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ73 : Fin 3 → Fin 1
s₅₅ₗ73 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 74: 路径 (6, 3, 3, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ74 : Fin 2 → Fin 1
s₅₅ₗ74 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 75: 路径 (6, 3, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ75 : Fin 1 → Fin 3 → Trit
A₅₅ₗ75 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ75 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ75 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ75 fzero fzero = refl
orth₅₅ₗ75 fzero (fsuc fzero) = refl
orth₅₅ₗ75 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ75 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ75 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ75 = line-bound≡ B₅₅ A₅₅ₗ75 9 refl

--   叶 76: 路径 (6, 3, 3, 3), 选格 [1, 2, 3], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ76 : Fin 3 → Fin 1
s₅₅ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 77: 路径 (6, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ77 : Fin 1 → Fin 1
s₅₅ₗ77 = (λ { fzero → fzero })

--   叶 78: 路径 (6, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ78 : Fin 3 → Fin 1
s₅₅ₗ78 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 79: 路径 (6, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ79 : Fin 3 → Fin 1
s₅₅ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 80: 路径 (6, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ80 : Fin 2 → Fin 1
s₅₅ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 81: 路径 (6, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ81 : Fin 3 → Fin 1
s₅₅ₗ81 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 82: 路径 (6, 5, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ82 : Fin 3 → Fin 1
s₅₅ₗ82 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 83: 路径 (6, 5, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ83 : Fin 2 → Fin 1
s₅₅ₗ83 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 84: 路径 (6, 5, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ84 : Fin 1 → Fin 3 → Trit
A₅₅ₗ84 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ84 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ84 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ84 fzero fzero = refl
orth₅₅ₗ84 fzero (fsuc fzero) = refl
orth₅₅ₗ84 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ84 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ84 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ84 = line-bound≡ B₅₅ A₅₅ₗ84 9 refl

--   叶 85: 路径 (6, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ85 : Fin 3 → Fin 1
s₅₅ₗ85 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 86: 路径 (6, 5, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ86 : Fin 3 → Fin 1
s₅₅ₗ86 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 87: 路径 (6, 5, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ87 : Fin 2 → Fin 1
s₅₅ₗ87 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 88: 路径 (6, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ88 : Fin 3 → Fin 1
s₅₅ₗ88 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 89: 路径 (6, 5, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ89 : Fin 3 → Fin 1
s₅₅ₗ89 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 90: 路径 (6, 5, 3, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ90 : Fin 2 → Fin 1
s₅₅ₗ90 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 91: 路径 (6, 5, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ91 : Fin 1 → Fin 3 → Trit
A₅₅ₗ91 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ91 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ91 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ91 fzero fzero = refl
orth₅₅ₗ91 fzero (fsuc fzero) = refl
orth₅₅ₗ91 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ91 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ91 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ91 = line-bound≡ B₅₅ A₅₅ₗ91 9 refl

--   叶 92: 路径 (6, 5, 3, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ92 : Fin 1 → Fin 3 → Trit
A₅₅ₗ92 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ92 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ92 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ92 fzero fzero = refl
orth₅₅ₗ92 fzero (fsuc fzero) = refl
orth₅₅ₗ92 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ92 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ92 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ92 = line-bound≡ B₅₅ A₅₅ₗ92 9 refl

--   叶 93: 路径 (6, 5, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ93 : Fin 1 → Fin 1
s₅₅ₗ93 = (λ { fzero → fzero })

--   叶 94: 路径 (6, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ94 : Fin 2 → Fin 1
s₅₅ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 95: 路径 (6, 6), 选格 [0, 1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ95 : Fin 2 → Fin 1
s₅₅ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 96: 路径 (7), 选格 [0], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₅₅ₗ96 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₅ₚ7 c k) ⊗ (ω₅₅ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₅ₗ96 fzero fzero = refl
orth₅₅ₗ96 (fsuc fzero) fzero = refl

--   叶 97: 路径 (8, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ97 : Fin 3 → Fin 1
s₅₅ₗ97 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 98: 路径 (8, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ98 : Fin 3 → Fin 1
s₅₅ₗ98 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 99: 路径 (8, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ99 : Fin 2 → Fin 1
s₅₅ₗ99 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 100: 路径 (8, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ100 : Fin 3 → Fin 1
s₅₅ₗ100 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 101: 路径 (8, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ101 : Fin 3 → Fin 1
s₅₅ₗ101 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 102: 路径 (8, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ102 : Fin 2 → Fin 1
s₅₅ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 103: 路径 (8, 2, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ103 : Fin 1 → Fin 3 → Trit
A₅₅ₗ103 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ103 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ103 c k) ⊗ (ω₅₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ103 fzero fzero = refl
orth₅₅ₗ103 fzero (fsuc fzero) = refl
orth₅₅ₗ103 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ103 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ103 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ103 = line-bound≡ B₅₅ A₅₅ₗ103 9 refl

--   叶 104: 路径 (8, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ104 : Fin 3 → Fin 1
s₅₅ₗ104 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 105: 路径 (8, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ105 : Fin 3 → Fin 1
s₅₅ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 106: 路径 (8, 3, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ106 : Fin 2 → Fin 1
s₅₅ₗ106 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 107: 路径 (8, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ107 : Fin 3 → Fin 1
s₅₅ₗ107 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 108: 路径 (8, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ108 : Fin 3 → Fin 1
s₅₅ₗ108 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 109: 路径 (8, 3, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ109 : Fin 2 → Fin 1
s₅₅ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 110: 路径 (8, 3, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ110 : Fin 1 → Fin 3 → Trit
A₅₅ₗ110 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ110 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ110 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ110 fzero fzero = refl
orth₅₅ₗ110 fzero (fsuc fzero) = refl
orth₅₅ₗ110 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ110 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ110 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ110 = line-bound≡ B₅₅ A₅₅ₗ110 9 refl

--   叶 111: 路径 (8, 3, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ111 : Fin 3 → Fin 1
s₅₅ₗ111 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 112: 路径 (8, 3, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ112 : Fin 3 → Fin 1
s₅₅ₗ112 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 113: 路径 (8, 3, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ113 : Fin 2 → Fin 1
s₅₅ₗ113 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 114: 路径 (8, 3, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ114 : Fin 3 → Fin 1
s₅₅ₗ114 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 115: 路径 (8, 3, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ115 : Fin 3 → Fin 1
s₅₅ₗ115 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 116: 路径 (8, 3, 3, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ116 : Fin 2 → Fin 1
s₅₅ₗ116 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 117: 路径 (8, 3, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ117 : Fin 1 → Fin 3 → Trit
A₅₅ₗ117 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ117 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ117 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ117 fzero fzero = refl
orth₅₅ₗ117 fzero (fsuc fzero) = refl
orth₅₅ₗ117 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ117 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ117 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ117 = line-bound≡ B₅₅ A₅₅ₗ117 9 refl

--   叶 118: 路径 (8, 3, 3, 3), 选格 [1, 2, 3], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ118 : Fin 3 → Fin 1
s₅₅ₗ118 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 119: 路径 (8, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ119 : Fin 1 → Fin 1
s₅₅ₗ119 = (λ { fzero → fzero })

--   叶 120: 路径 (8, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ120 : Fin 3 → Fin 1
s₅₅ₗ120 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 121: 路径 (8, 5, 1), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ121 : Fin 1 → Fin 3 → Trit
A₅₅ₗ121 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ121 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ121 c k) ⊗ (ω₅₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ121 fzero fzero = refl
orth₅₅ₗ121 fzero (fsuc fzero) = refl
orth₅₅ₗ121 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ121 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ121 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ121 = line-bound≡ B₅₅ A₅₅ₗ121 9 refl

--   叶 122: 路径 (8, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ122 : Fin 3 → Fin 1
s₅₅ₗ122 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 123: 路径 (8, 5, 2, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ123 : Fin 1 → Fin 3 → Trit
A₅₅ₗ123 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ123 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ123 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ123 fzero fzero = refl
orth₅₅ₗ123 fzero (fsuc fzero) = refl
orth₅₅ₗ123 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ123 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ123 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ123 = line-bound≡ B₅₅ A₅₅ₗ123 9 refl

--   叶 124: 路径 (8, 5, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ124 : Fin 1 → Fin 3 → Trit
A₅₅ₗ124 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ124 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ124 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ124 fzero fzero = refl
orth₅₅ₗ124 fzero (fsuc fzero) = refl
orth₅₅ₗ124 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ124 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ124 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ124 = line-bound≡ B₅₅ A₅₅ₗ124 9 refl

--   叶 125: 路径 (8, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ125 : Fin 3 → Fin 1
s₅₅ₗ125 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 126: 路径 (8, 5, 3, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ126 : Fin 1 → Fin 3 → Trit
A₅₅ₗ126 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ126 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ126 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ126 fzero fzero = refl
orth₅₅ₗ126 fzero (fsuc fzero) = refl
orth₅₅ₗ126 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ126 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ126 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ126 = line-bound≡ B₅₅ A₅₅ₗ126 9 refl

--   叶 127: 路径 (8, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ127 : Fin 3 → Fin 1
s₅₅ₗ127 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 128: 路径 (8, 5, 3, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ128 : Fin 1 → Fin 3 → Trit
A₅₅ₗ128 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ128 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ128 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ128 fzero fzero = refl
orth₅₅ₗ128 fzero (fsuc fzero) = refl
orth₅₅ₗ128 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ128 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ128 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ128 = line-bound≡ B₅₅ A₅₅ₗ128 9 refl

--   叶 129: 路径 (8, 5, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ129 : Fin 1 → Fin 3 → Trit
A₅₅ₗ129 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ129 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ129 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ129 fzero fzero = refl
orth₅₅ₗ129 fzero (fsuc fzero) = refl
orth₅₅ₗ129 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ129 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ129 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ129 = line-bound≡ B₅₅ A₅₅ₗ129 9 refl

--   叶 130: 路径 (8, 5, 3, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ130 : Fin 1 → Fin 3 → Trit
A₅₅ₗ130 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ130 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ130 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ130 fzero fzero = refl
orth₅₅ₗ130 fzero (fsuc fzero) = refl
orth₅₅ₗ130 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ130 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ130 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ130 = line-bound≡ B₅₅ A₅₅ₗ130 9 refl

--   叶 131: 路径 (8, 5, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ131 : Fin 1 → Fin 1
s₅₅ₗ131 = (λ { fzero → fzero })

--   叶 132: 路径 (8, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ132 : Fin 2 → Fin 1
s₅₅ₗ132 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 133: 路径 (8, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ133 : Fin 3 → Fin 1
s₅₅ₗ133 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 134: 路径 (8, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ134 : Fin 3 → Fin 1
s₅₅ₗ134 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 135: 路径 (8, 6, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ135 : Fin 2 → Fin 1
s₅₅ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 136: 路径 (8, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ136 : Fin 3 → Fin 1
s₅₅ₗ136 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 137: 路径 (8, 6, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ137 : Fin 3 → Fin 1
s₅₅ₗ137 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 138: 路径 (8, 6, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ138 : Fin 2 → Fin 1
s₅₅ₗ138 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 139: 路径 (8, 6, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ139 : Fin 1 → Fin 3 → Trit
A₅₅ₗ139 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ139 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ139 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ139 fzero fzero = refl
orth₅₅ₗ139 fzero (fsuc fzero) = refl
orth₅₅ₗ139 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ139 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ139 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ139 = line-bound≡ B₅₅ A₅₅ₗ139 9 refl

--   叶 140: 路径 (8, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ140 : Fin 3 → Fin 1
s₅₅ₗ140 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 141: 路径 (8, 6, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ141 : Fin 3 → Fin 1
s₅₅ₗ141 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 142: 路径 (8, 6, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ142 : Fin 2 → Fin 1
s₅₅ₗ142 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 143: 路径 (8, 6, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ143 : Fin 3 → Fin 1
s₅₅ₗ143 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 144: 路径 (8, 6, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ144 : Fin 3 → Fin 1
s₅₅ₗ144 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 145: 路径 (8, 6, 3, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ145 : Fin 2 → Fin 1
s₅₅ₗ145 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 146: 路径 (8, 6, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ146 : Fin 1 → Fin 3 → Trit
A₅₅ₗ146 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ146 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ146 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ146 fzero fzero = refl
orth₅₅ₗ146 fzero (fsuc fzero) = refl
orth₅₅ₗ146 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ146 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ146 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ146 = line-bound≡ B₅₅ A₅₅ₗ146 9 refl

--   叶 147: 路径 (8, 6, 3, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ147 : Fin 3 → Fin 1
s₅₅ₗ147 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 148: 路径 (8, 6, 3, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ148 : Fin 3 → Fin 1
s₅₅ₗ148 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 149: 路径 (8, 6, 3, 3, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ149 : Fin 2 → Fin 1
s₅₅ₗ149 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 150: 路径 (8, 6, 3, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ150 : Fin 3 → Fin 1
s₅₅ₗ150 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 151: 路径 (8, 6, 3, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ151 : Fin 3 → Fin 1
s₅₅ₗ151 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 152: 路径 (8, 6, 3, 3, 2, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ152 : Fin 2 → Fin 1
s₅₅ₗ152 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 153: 路径 (8, 6, 3, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ153 : Fin 1 → Fin 3 → Trit
A₅₅ₗ153 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ153 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ153 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ153 fzero fzero = refl
orth₅₅ₗ153 fzero (fsuc fzero) = refl
orth₅₅ₗ153 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ153 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ153 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ153 = line-bound≡ B₅₅ A₅₅ₗ153 9 refl

--   叶 154: 路径 (8, 6, 3, 3, 3), 选格 [2, 3, 4], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ154 : Fin 3 → Fin 1
s₅₅ₗ154 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 155: 路径 (8, 6, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ155 : Fin 1 → Fin 1
s₅₅ₗ155 = (λ { fzero → fzero })

--   叶 156: 路径 (8, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ156 : Fin 3 → Fin 1
s₅₅ₗ156 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 157: 路径 (8, 6, 5, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ157 : Fin 1 → Fin 3 → Trit
A₅₅ₗ157 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ157 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ157 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ157 fzero fzero = refl
orth₅₅ₗ157 fzero (fsuc fzero) = refl
orth₅₅ₗ157 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ157 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ157 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ157 = line-bound≡ B₅₅ A₅₅ₗ157 9 refl

--   叶 158: 路径 (8, 6, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ158 : Fin 3 → Fin 1
s₅₅ₗ158 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 159: 路径 (8, 6, 5, 2, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ159 : Fin 1 → Fin 3 → Trit
A₅₅ₗ159 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ159 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ159 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ159 fzero fzero = refl
orth₅₅ₗ159 fzero (fsuc fzero) = refl
orth₅₅ₗ159 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ159 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ159 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ159 = line-bound≡ B₅₅ A₅₅ₗ159 9 refl

--   叶 160: 路径 (8, 6, 5, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ160 : Fin 1 → Fin 3 → Trit
A₅₅ₗ160 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ160 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ160 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ160 fzero fzero = refl
orth₅₅ₗ160 fzero (fsuc fzero) = refl
orth₅₅ₗ160 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ160 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ160 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ160 = line-bound≡ B₅₅ A₅₅ₗ160 9 refl

--   叶 161: 路径 (8, 6, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ161 : Fin 3 → Fin 1
s₅₅ₗ161 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 162: 路径 (8, 6, 5, 3, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ162 : Fin 1 → Fin 3 → Trit
A₅₅ₗ162 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ162 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ162 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ162 fzero fzero = refl
orth₅₅ₗ162 fzero (fsuc fzero) = refl
orth₅₅ₗ162 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ162 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ162 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ162 = line-bound≡ B₅₅ A₅₅ₗ162 9 refl

--   叶 163: 路径 (8, 6, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ163 : Fin 3 → Fin 1
s₅₅ₗ163 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 164: 路径 (8, 6, 5, 3, 2, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ164 : Fin 1 → Fin 3 → Trit
A₅₅ₗ164 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ164 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ164 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ164 fzero fzero = refl
orth₅₅ₗ164 fzero (fsuc fzero) = refl
orth₅₅ₗ164 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ164 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ164 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ164 = line-bound≡ B₅₅ A₅₅ₗ164 9 refl

--   叶 165: 路径 (8, 6, 5, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ165 : Fin 1 → Fin 3 → Trit
A₅₅ₗ165 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ165 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ165 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ165 fzero fzero = refl
orth₅₅ₗ165 fzero (fsuc fzero) = refl
orth₅₅ₗ165 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ165 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ165 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ165 = line-bound≡ B₅₅ A₅₅ₗ165 9 refl

--   叶 166: 路径 (8, 6, 5, 3, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ166 : Fin 1 → Fin 3 → Trit
A₅₅ₗ166 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ166 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ166 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ166 fzero fzero = refl
orth₅₅ₗ166 fzero (fsuc fzero) = refl
orth₅₅ₗ166 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ166 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ166 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ166 = line-bound≡ B₅₅ A₅₅ₗ166 9 refl

--   叶 167: 路径 (8, 6, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ167 : Fin 1 → Fin 1
s₅₅ₗ167 = (λ { fzero → fzero })

--   叶 168: 路径 (8, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ168 : Fin 2 → Fin 1
s₅₅ₗ168 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 169: 路径 (8, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ169 : Fin 2 → Fin 1
s₅₅ₗ169 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 170: 路径 (8, 7), 选格 [1], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₅₅ₗ170 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₅ₚ7 c k) ⊗ (ω₅₅ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₅ₗ170 fzero fzero = refl
orth₅₅ₗ170 (fsuc fzero) fzero = refl

--   叶 171: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ171 : Fin 2 → Fin 1
s₅₅ₗ171 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 172: 路径 (9, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ172 : Fin 3 → Fin 1
s₅₅ₗ172 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 173: 路径 (9, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ173 : Fin 3 → Fin 1
s₅₅ₗ173 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 174: 路径 (9, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ174 : Fin 2 → Fin 1
s₅₅ₗ174 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 175: 路径 (9, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ175 : Fin 3 → Fin 1
s₅₅ₗ175 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 176: 路径 (9, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ176 : Fin 3 → Fin 1
s₅₅ₗ176 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 177: 路径 (9, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ177 : Fin 2 → Fin 1
s₅₅ₗ177 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 178: 路径 (9, 2, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ178 : Fin 3 → Fin 1
s₅₅ₗ178 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 179: 路径 (9, 2, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ179 : Fin 3 → Fin 1
s₅₅ₗ179 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 180: 路径 (9, 2, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ180 : Fin 2 → Fin 1
s₅₅ₗ180 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 181: 路径 (9, 2, 2, 2), 选格 [1, 2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ181 : Fin 3 → Fin 1
s₅₅ₗ181 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 182: 路径 (9, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ182 : Fin 3 → Fin 1
s₅₅ₗ182 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 183: 路径 (9, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ183 : Fin 3 → Fin 1
s₅₅ₗ183 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 184: 路径 (9, 3, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ184 : Fin 2 → Fin 1
s₅₅ₗ184 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 185: 路径 (9, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ185 : Fin 3 → Fin 1
s₅₅ₗ185 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 186: 路径 (9, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ186 : Fin 3 → Fin 1
s₅₅ₗ186 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 187: 路径 (9, 3, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ187 : Fin 2 → Fin 1
s₅₅ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 188: 路径 (9, 3, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ188 : Fin 3 → Fin 1
s₅₅ₗ188 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 189: 路径 (9, 3, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ189 : Fin 3 → Fin 1
s₅₅ₗ189 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 190: 路径 (9, 3, 2, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ190 : Fin 2 → Fin 1
s₅₅ₗ190 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 191: 路径 (9, 3, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ191 : Fin 3 → Fin 1
s₅₅ₗ191 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 192: 路径 (9, 3, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ192 : Fin 1 → Fin 3 → Trit
A₅₅ₗ192 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ192 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ192 c k) ⊗ (ω₅₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ192 fzero fzero = refl
orth₅₅ₗ192 fzero (fsuc fzero) = refl
orth₅₅ₗ192 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ192 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ192 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ192 = line-bound≡ B₅₅ A₅₅ₗ192 9 refl

--   叶 193: 路径 (9, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ193 : Fin 1 → Fin 1
s₅₅ₗ193 = (λ { fzero → fzero })

--   叶 194: 路径 (9, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ194 : Fin 3 → Fin 1
s₅₅ₗ194 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 195: 路径 (9, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ195 : Fin 3 → Fin 1
s₅₅ₗ195 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 196: 路径 (9, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ196 : Fin 2 → Fin 1
s₅₅ₗ196 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 197: 路径 (9, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ197 : Fin 3 → Fin 1
s₅₅ₗ197 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 198: 路径 (9, 5, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ198 : Fin 3 → Fin 1
s₅₅ₗ198 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 199: 路径 (9, 5, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ199 : Fin 2 → Fin 1
s₅₅ₗ199 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 200: 路径 (9, 5, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ200 : Fin 3 → Fin 1
s₅₅ₗ200 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 201: 路径 (9, 5, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ201 : Fin 3 → Fin 1
s₅₅ₗ201 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 202: 路径 (9, 5, 2, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ202 : Fin 2 → Fin 1
s₅₅ₗ202 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 203: 路径 (9, 5, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ203 : Fin 3 → Fin 1
s₅₅ₗ203 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 204: 路径 (9, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ204 : Fin 3 → Fin 1
s₅₅ₗ204 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 205: 路径 (9, 5, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ205 : Fin 3 → Fin 1
s₅₅ₗ205 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 206: 路径 (9, 5, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ206 : Fin 2 → Fin 1
s₅₅ₗ206 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 207: 路径 (9, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ207 : Fin 3 → Fin 1
s₅₅ₗ207 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 208: 路径 (9, 5, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ208 : Fin 3 → Fin 1
s₅₅ₗ208 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 209: 路径 (9, 5, 3, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ209 : Fin 2 → Fin 1
s₅₅ₗ209 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 210: 路径 (9, 5, 3, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ210 : Fin 3 → Fin 1
s₅₅ₗ210 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 211: 路径 (9, 5, 3, 2, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ211 : Fin 3 → Fin 1
s₅₅ₗ211 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 212: 路径 (9, 5, 3, 2, 2, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ212 : Fin 2 → Fin 1
s₅₅ₗ212 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 213: 路径 (9, 5, 3, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ213 : Fin 3 → Fin 1
s₅₅ₗ213 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 214: 路径 (9, 5, 3, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ214 : Fin 1 → Fin 3 → Trit
A₅₅ₗ214 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ214 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ214 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ214 fzero fzero = refl
orth₅₅ₗ214 fzero (fsuc fzero) = refl
orth₅₅ₗ214 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ214 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ214 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ214 = line-bound≡ B₅₅ A₅₅ₗ214 9 refl

--   叶 215: 路径 (9, 5, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ215 : Fin 1 → Fin 1
s₅₅ₗ215 = (λ { fzero → fzero })

--   叶 216: 路径 (9, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ216 : Fin 2 → Fin 1
s₅₅ₗ216 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 217: 路径 (9, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ217 : Fin 3 → Fin 1
s₅₅ₗ217 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 218: 路径 (9, 6, 1), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ218 : Fin 1 → Fin 3 → Trit
A₅₅ₗ218 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ218 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ218 c k) ⊗ (ω₅₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ218 fzero fzero = refl
orth₅₅ₗ218 fzero (fsuc fzero) = refl
orth₅₅ₗ218 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ218 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ218 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ218 = line-bound≡ B₅₅ A₅₅ₗ218 9 refl

--   叶 219: 路径 (9, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ219 : Fin 3 → Fin 1
s₅₅ₗ219 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 220: 路径 (9, 6, 2, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ220 : Fin 1 → Fin 3 → Trit
A₅₅ₗ220 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ220 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ220 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ220 fzero fzero = refl
orth₅₅ₗ220 fzero (fsuc fzero) = refl
orth₅₅ₗ220 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ220 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ220 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ220 = line-bound≡ B₅₅ A₅₅ₗ220 9 refl

--   叶 221: 路径 (9, 6, 2, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ221 : Fin 1 → Fin 3 → Trit
A₅₅ₗ221 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ221 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ221 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ221 fzero fzero = refl
orth₅₅ₗ221 fzero (fsuc fzero) = refl
orth₅₅ₗ221 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ221 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ221 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ221 = line-bound≡ B₅₅ A₅₅ₗ221 9 refl

--   叶 222: 路径 (9, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ222 : Fin 3 → Fin 1
s₅₅ₗ222 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 223: 路径 (9, 6, 3, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ223 : Fin 1 → Fin 3 → Trit
A₅₅ₗ223 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ223 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ223 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ223 fzero fzero = refl
orth₅₅ₗ223 fzero (fsuc fzero) = refl
orth₅₅ₗ223 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ223 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ223 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ223 = line-bound≡ B₅₅ A₅₅ₗ223 9 refl

--   叶 224: 路径 (9, 6, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ224 : Fin 3 → Fin 1
s₅₅ₗ224 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 225: 路径 (9, 6, 3, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ225 : Fin 1 → Fin 3 → Trit
A₅₅ₗ225 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ225 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ225 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ225 fzero fzero = refl
orth₅₅ₗ225 fzero (fsuc fzero) = refl
orth₅₅ₗ225 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ225 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ225 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ225 = line-bound≡ B₅₅ A₅₅ₗ225 9 refl

--   叶 226: 路径 (9, 6, 3, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ226 : Fin 1 → Fin 3 → Trit
A₅₅ₗ226 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ226 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ226 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ226 fzero fzero = refl
orth₅₅ₗ226 fzero (fsuc fzero) = refl
orth₅₅ₗ226 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ226 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ226 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ226 = line-bound≡ B₅₅ A₅₅ₗ226 9 refl

--   叶 227: 路径 (9, 6, 3, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ227 : Fin 1 → Fin 3 → Trit
A₅₅ₗ227 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ227 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ227 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ227 fzero fzero = refl
orth₅₅ₗ227 fzero (fsuc fzero) = refl
orth₅₅ₗ227 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ227 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ227 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ227 = line-bound≡ B₅₅ A₅₅ₗ227 9 refl

--   叶 228: 路径 (9, 6, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ228 : Fin 1 → Fin 1
s₅₅ₗ228 = (λ { fzero → fzero })

--   叶 229: 路径 (9, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ229 : Fin 3 → Fin 1
s₅₅ₗ229 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 230: 路径 (9, 6, 5, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ230 : Fin 1 → Fin 3 → Trit
A₅₅ₗ230 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ230 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ230 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ230 fzero fzero = refl
orth₅₅ₗ230 fzero (fsuc fzero) = refl
orth₅₅ₗ230 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ230 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ230 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ230 = line-bound≡ B₅₅ A₅₅ₗ230 9 refl

--   叶 231: 路径 (9, 6, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ231 : Fin 3 → Fin 1
s₅₅ₗ231 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 232: 路径 (9, 6, 5, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ232 : Fin 1 → Fin 3 → Trit
A₅₅ₗ232 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ232 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ232 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ232 fzero fzero = refl
orth₅₅ₗ232 fzero (fsuc fzero) = refl
orth₅₅ₗ232 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ232 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ232 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ232 = line-bound≡ B₅₅ A₅₅ₗ232 9 refl

--   叶 233: 路径 (9, 6, 5, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ233 : Fin 1 → Fin 3 → Trit
A₅₅ₗ233 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ233 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ233 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ233 fzero fzero = refl
orth₅₅ₗ233 fzero (fsuc fzero) = refl
orth₅₅ₗ233 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ233 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ233 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ233 = line-bound≡ B₅₅ A₅₅ₗ233 9 refl

--   叶 234: 路径 (9, 6, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ234 : Fin 3 → Fin 1
s₅₅ₗ234 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 235: 路径 (9, 6, 5, 3, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ235 : Fin 1 → Fin 3 → Trit
A₅₅ₗ235 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ235 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ235 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ235 fzero fzero = refl
orth₅₅ₗ235 fzero (fsuc fzero) = refl
orth₅₅ₗ235 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ235 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ235 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ235 = line-bound≡ B₅₅ A₅₅ₗ235 9 refl

--   叶 236: 路径 (9, 6, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ236 : Fin 3 → Fin 1
s₅₅ₗ236 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 237: 路径 (9, 6, 5, 3, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ237 : Fin 1 → Fin 3 → Trit
A₅₅ₗ237 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ237 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ237 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ237 fzero fzero = refl
orth₅₅ₗ237 fzero (fsuc fzero) = refl
orth₅₅ₗ237 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ237 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ237 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ237 = line-bound≡ B₅₅ A₅₅ₗ237 9 refl

--   叶 238: 路径 (9, 6, 5, 3, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ238 : Fin 1 → Fin 3 → Trit
A₅₅ₗ238 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ238 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ238 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ238 fzero fzero = refl
orth₅₅ₗ238 fzero (fsuc fzero) = refl
orth₅₅ₗ238 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ238 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ238 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ238 = line-bound≡ B₅₅ A₅₅ₗ238 9 refl

--   叶 239: 路径 (9, 6, 5, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ239 : Fin 1 → Fin 3 → Trit
A₅₅ₗ239 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ239 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ239 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ239 fzero fzero = refl
orth₅₅ₗ239 fzero (fsuc fzero) = refl
orth₅₅ₗ239 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ239 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ239 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ239 = line-bound≡ B₅₅ A₅₅ₗ239 9 refl

--   叶 240: 路径 (9, 6, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ240 : Fin 1 → Fin 1
s₅₅ₗ240 = (λ { fzero → fzero })

--   叶 241: 路径 (9, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ241 : Fin 2 → Fin 1
s₅₅ₗ241 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 242: 路径 (9, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ242 : Fin 2 → Fin 1
s₅₅ₗ242 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 243: 路径 (9, 7), 选格 [1], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₅₅ₗ243 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₅ₚ7 c k) ⊗ (ω₅₅ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₅ₗ243 fzero fzero = refl
orth₅₅ₗ243 (fsuc fzero) fzero = refl

--   叶 244: 路径 (9, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ244 : Fin 3 → Fin 1
s₅₅ₗ244 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 245: 路径 (9, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ245 : Fin 3 → Fin 1
s₅₅ₗ245 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 246: 路径 (9, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ246 : Fin 2 → Fin 1
s₅₅ₗ246 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 247: 路径 (9, 8, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ247 : Fin 3 → Fin 1
s₅₅ₗ247 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 248: 路径 (9, 8, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ248 : Fin 3 → Fin 1
s₅₅ₗ248 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 249: 路径 (9, 8, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ249 : Fin 2 → Fin 1
s₅₅ₗ249 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 250: 路径 (9, 8, 2, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ250 : Fin 1 → Fin 3 → Trit
A₅₅ₗ250 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ250 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ250 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ250 fzero fzero = refl
orth₅₅ₗ250 fzero (fsuc fzero) = refl
orth₅₅ₗ250 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ250 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ250 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ250 = line-bound≡ B₅₅ A₅₅ₗ250 9 refl

--   叶 251: 路径 (9, 8, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ251 : Fin 3 → Fin 1
s₅₅ₗ251 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 252: 路径 (9, 8, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ252 : Fin 3 → Fin 1
s₅₅ₗ252 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 253: 路径 (9, 8, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ253 : Fin 2 → Fin 1
s₅₅ₗ253 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 254: 路径 (9, 8, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ254 : Fin 3 → Fin 1
s₅₅ₗ254 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 255: 路径 (9, 8, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ255 : Fin 3 → Fin 1
s₅₅ₗ255 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 256: 路径 (9, 8, 3, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ256 : Fin 2 → Fin 1
s₅₅ₗ256 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 257: 路径 (9, 8, 3, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ257 : Fin 1 → Fin 3 → Trit
A₅₅ₗ257 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ257 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ257 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ257 fzero fzero = refl
orth₅₅ₗ257 fzero (fsuc fzero) = refl
orth₅₅ₗ257 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ257 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ257 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ257 = line-bound≡ B₅₅ A₅₅ₗ257 9 refl

--   叶 258: 路径 (9, 8, 3, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ258 : Fin 1 → Fin 3 → Trit
A₅₅ₗ258 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ258 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ258 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ258 fzero fzero = refl
orth₅₅ₗ258 fzero (fsuc fzero) = refl
orth₅₅ₗ258 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ258 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ258 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ258 = line-bound≡ B₅₅ A₅₅ₗ258 9 refl

--   叶 259: 路径 (9, 8, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ259 : Fin 1 → Fin 1
s₅₅ₗ259 = (λ { fzero → fzero })

--   叶 260: 路径 (9, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ260 : Fin 3 → Fin 1
s₅₅ₗ260 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 261: 路径 (9, 8, 5, 1), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ261 : Fin 1 → Fin 3 → Trit
A₅₅ₗ261 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ261 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ261 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ261 fzero fzero = refl
orth₅₅ₗ261 fzero (fsuc fzero) = refl
orth₅₅ₗ261 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ261 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ261 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ261 = line-bound≡ B₅₅ A₅₅ₗ261 9 refl

--   叶 262: 路径 (9, 8, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ262 : Fin 3 → Fin 1
s₅₅ₗ262 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 263: 路径 (9, 8, 5, 2, 1), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ263 : Fin 1 → Fin 3 → Trit
A₅₅ₗ263 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ263 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ263 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ263 fzero fzero = refl
orth₅₅ₗ263 fzero (fsuc fzero) = refl
orth₅₅ₗ263 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ263 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ263 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ263 = line-bound≡ B₅₅ A₅₅ₗ263 9 refl

--   叶 264: 路径 (9, 8, 5, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ264 : Fin 1 → Fin 3 → Trit
A₅₅ₗ264 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ264 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ264 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ264 fzero fzero = refl
orth₅₅ₗ264 fzero (fsuc fzero) = refl
orth₅₅ₗ264 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ264 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ264 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ264 = line-bound≡ B₅₅ A₅₅ₗ264 9 refl

--   叶 265: 路径 (9, 8, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ265 : Fin 3 → Fin 1
s₅₅ₗ265 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 266: 路径 (9, 8, 5, 3, 1), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ266 : Fin 1 → Fin 3 → Trit
A₅₅ₗ266 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ266 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ266 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ266 fzero fzero = refl
orth₅₅ₗ266 fzero (fsuc fzero) = refl
orth₅₅ₗ266 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ266 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ266 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ266 = line-bound≡ B₅₅ A₅₅ₗ266 9 refl

--   叶 267: 路径 (9, 8, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ267 : Fin 3 → Fin 1
s₅₅ₗ267 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 268: 路径 (9, 8, 5, 3, 2, 1), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ268 : Fin 1 → Fin 3 → Trit
A₅₅ₗ268 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ268 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ268 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ268 fzero fzero = refl
orth₅₅ₗ268 fzero (fsuc fzero) = refl
orth₅₅ₗ268 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ268 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ268 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ268 = line-bound≡ B₅₅ A₅₅ₗ268 9 refl

--   叶 269: 路径 (9, 8, 5, 3, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ269 : Fin 1 → Fin 3 → Trit
A₅₅ₗ269 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ269 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ269 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ269 fzero fzero = refl
orth₅₅ₗ269 fzero (fsuc fzero) = refl
orth₅₅ₗ269 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ269 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ269 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ269 = line-bound≡ B₅₅ A₅₅ₗ269 9 refl

--   叶 270: 路径 (9, 8, 5, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ270 : Fin 1 → Fin 3 → Trit
A₅₅ₗ270 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ270 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ270 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ270 fzero fzero = refl
orth₅₅ₗ270 fzero (fsuc fzero) = refl
orth₅₅ₗ270 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ270 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ270 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ270 = line-bound≡ B₅₅ A₅₅ₗ270 9 refl

--   叶 271: 路径 (9, 8, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ271 : Fin 1 → Fin 1
s₅₅ₗ271 = (λ { fzero → fzero })

--   叶 272: 路径 (9, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ272 : Fin 2 → Fin 1
s₅₅ₗ272 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 273: 路径 (9, 8, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ273 : Fin 3 → Fin 1
s₅₅ₗ273 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 274: 路径 (9, 8, 6, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ274 : Fin 1 → Fin 3 → Trit
A₅₅ₗ274 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ274 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ274 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ274 fzero fzero = refl
orth₅₅ₗ274 fzero (fsuc fzero) = refl
orth₅₅ₗ274 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ274 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ274 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ274 = line-bound≡ B₅₅ A₅₅ₗ274 9 refl

--   叶 275: 路径 (9, 8, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ275 : Fin 3 → Fin 1
s₅₅ₗ275 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 276: 路径 (9, 8, 6, 2, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ276 : Fin 1 → Fin 3 → Trit
A₅₅ₗ276 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ276 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ276 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ276 fzero fzero = refl
orth₅₅ₗ276 fzero (fsuc fzero) = refl
orth₅₅ₗ276 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ276 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ276 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ276 = line-bound≡ B₅₅ A₅₅ₗ276 9 refl

--   叶 277: 路径 (9, 8, 6, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ277 : Fin 1 → Fin 3 → Trit
A₅₅ₗ277 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ277 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ277 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ277 fzero fzero = refl
orth₅₅ₗ277 fzero (fsuc fzero) = refl
orth₅₅ₗ277 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ277 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ277 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ277 = line-bound≡ B₅₅ A₅₅ₗ277 9 refl

--   叶 278: 路径 (9, 8, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ278 : Fin 3 → Fin 1
s₅₅ₗ278 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 279: 路径 (9, 8, 6, 3, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ279 : Fin 1 → Fin 3 → Trit
A₅₅ₗ279 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ279 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ279 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ279 fzero fzero = refl
orth₅₅ₗ279 fzero (fsuc fzero) = refl
orth₅₅ₗ279 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ279 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ279 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ279 = line-bound≡ B₅₅ A₅₅ₗ279 9 refl

--   叶 280: 路径 (9, 8, 6, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ280 : Fin 3 → Fin 1
s₅₅ₗ280 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 281: 路径 (9, 8, 6, 3, 2, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ281 : Fin 1 → Fin 3 → Trit
A₅₅ₗ281 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ281 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ281 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ281 fzero fzero = refl
orth₅₅ₗ281 fzero (fsuc fzero) = refl
orth₅₅ₗ281 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ281 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ281 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ281 = line-bound≡ B₅₅ A₅₅ₗ281 9 refl

--   叶 282: 路径 (9, 8, 6, 3, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ282 : Fin 1 → Fin 3 → Trit
A₅₅ₗ282 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ282 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ282 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ282 fzero fzero = refl
orth₅₅ₗ282 fzero (fsuc fzero) = refl
orth₅₅ₗ282 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ282 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ282 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ282 = line-bound≡ B₅₅ A₅₅ₗ282 9 refl

--   叶 283: 路径 (9, 8, 6, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ283 : Fin 1 → Fin 3 → Trit
A₅₅ₗ283 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ283 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ283 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ283 fzero fzero = refl
orth₅₅ₗ283 fzero (fsuc fzero) = refl
orth₅₅ₗ283 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ283 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ283 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ283 = line-bound≡ B₅₅ A₅₅ₗ283 9 refl

--   叶 284: 路径 (9, 8, 6, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ284 : Fin 1 → Fin 1
s₅₅ₗ284 = (λ { fzero → fzero })

--   叶 285: 路径 (9, 8, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ285 : Fin 3 → Fin 1
s₅₅ₗ285 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 286: 路径 (9, 8, 6, 5, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ286 : Fin 1 → Fin 3 → Trit
A₅₅ₗ286 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ286 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ286 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ286 fzero fzero = refl
orth₅₅ₗ286 fzero (fsuc fzero) = refl
orth₅₅ₗ286 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ286 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ286 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ286 = line-bound≡ B₅₅ A₅₅ₗ286 9 refl

--   叶 287: 路径 (9, 8, 6, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ287 : Fin 3 → Fin 1
s₅₅ₗ287 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 288: 路径 (9, 8, 6, 5, 2, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ288 : Fin 1 → Fin 3 → Trit
A₅₅ₗ288 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ288 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ288 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ288 fzero fzero = refl
orth₅₅ₗ288 fzero (fsuc fzero) = refl
orth₅₅ₗ288 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ288 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ288 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ288 = line-bound≡ B₅₅ A₅₅ₗ288 9 refl

--   叶 289: 路径 (9, 8, 6, 5, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ289 : Fin 1 → Fin 3 → Trit
A₅₅ₗ289 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ289 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ289 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ289 fzero fzero = refl
orth₅₅ₗ289 fzero (fsuc fzero) = refl
orth₅₅ₗ289 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ289 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ289 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ289 = line-bound≡ B₅₅ A₅₅ₗ289 9 refl

--   叶 290: 路径 (9, 8, 6, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ290 : Fin 3 → Fin 1
s₅₅ₗ290 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 291: 路径 (9, 8, 6, 5, 3, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ291 : Fin 1 → Fin 3 → Trit
A₅₅ₗ291 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ291 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ291 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ291 fzero fzero = refl
orth₅₅ₗ291 fzero (fsuc fzero) = refl
orth₅₅ₗ291 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ291 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ291 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ291 = line-bound≡ B₅₅ A₅₅ₗ291 9 refl

--   叶 292: 路径 (9, 8, 6, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ292 : Fin 3 → Fin 1
s₅₅ₗ292 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 293: 路径 (9, 8, 6, 5, 3, 2, 1), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ293 : Fin 1 → Fin 3 → Trit
A₅₅ₗ293 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ293 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ293 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ293 fzero fzero = refl
orth₅₅ₗ293 fzero (fsuc fzero) = refl
orth₅₅ₗ293 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ293 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ293 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ293 = line-bound≡ B₅₅ A₅₅ₗ293 9 refl

--   叶 294: 路径 (9, 8, 6, 5, 3, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ294 : Fin 1 → Fin 3 → Trit
A₅₅ₗ294 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ294 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ294 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ294 fzero fzero = refl
orth₅₅ₗ294 fzero (fsuc fzero) = refl
orth₅₅ₗ294 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ294 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ294 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ294 = line-bound≡ B₅₅ A₅₅ₗ294 9 refl

--   叶 295: 路径 (9, 8, 6, 5, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ295 : Fin 1 → Fin 3 → Trit
A₅₅ₗ295 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ295 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ295 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ295 fzero fzero = refl
orth₅₅ₗ295 fzero (fsuc fzero) = refl
orth₅₅ₗ295 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ295 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ295 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ295 = line-bound≡ B₅₅ A₅₅ₗ295 9 refl

--   叶 296: 路径 (9, 8, 6, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ296 : Fin 1 → Fin 1
s₅₅ₗ296 = (λ { fzero → fzero })

--   叶 297: 路径 (9, 8, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ297 : Fin 2 → Fin 1
s₅₅ₗ297 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 298: 路径 (9, 8, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ298 : Fin 2 → Fin 1
s₅₅ₗ298 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 299: 路径 (9, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₅₅ₗ299 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₅ₚ7 c k) ⊗ (ω₅₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₅ₗ299 fzero fzero = refl
orth₅₅ₗ299 (fsuc fzero) fzero = refl

--   叶 300: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ300 : Fin 2 → Fin 1
s₅₅ₗ300 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 301: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
orth₅₅ₗ301 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₅₅ₚ9 c k) ⊗ (ω₅₅ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ301 fzero fzero = refl
orth₅₅ₗ301 fzero (fsuc fzero) = refl
orth₅₅ₗ301 (fsuc fzero) fzero = refl
orth₅₅ₗ301 (fsuc fzero) (fsuc fzero) = refl

--   叶 302: 路径 (10, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ302 : Fin 3 → Fin 1
s₅₅ₗ302 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 303: 路径 (10, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ303 : Fin 3 → Fin 1
s₅₅ₗ303 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 304: 路径 (10, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ304 : Fin 2 → Fin 1
s₅₅ₗ304 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 305: 路径 (10, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ305 : Fin 3 → Fin 1
s₅₅ₗ305 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 306: 路径 (10, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ306 : Fin 3 → Fin 1
s₅₅ₗ306 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 307: 路径 (10, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ307 : Fin 2 → Fin 1
s₅₅ₗ307 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 308: 路径 (10, 2, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ308 : Fin 3 → Fin 1
s₅₅ₗ308 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 309: 路径 (10, 2, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ309 : Fin 3 → Fin 1
s₅₅ₗ309 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 310: 路径 (10, 2, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ310 : Fin 2 → Fin 1
s₅₅ₗ310 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 311: 路径 (10, 2, 2, 2), 选格 [1, 2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ311 : Fin 3 → Fin 1
s₅₅ₗ311 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 312: 路径 (10, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ312 : Fin 3 → Fin 1
s₅₅ₗ312 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 313: 路径 (10, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ313 : Fin 3 → Fin 1
s₅₅ₗ313 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 314: 路径 (10, 3, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ314 : Fin 2 → Fin 1
s₅₅ₗ314 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 315: 路径 (10, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ315 : Fin 3 → Fin 1
s₅₅ₗ315 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 316: 路径 (10, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ316 : Fin 3 → Fin 1
s₅₅ₗ316 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 317: 路径 (10, 3, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ317 : Fin 2 → Fin 1
s₅₅ₗ317 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 318: 路径 (10, 3, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ318 : Fin 3 → Fin 1
s₅₅ₗ318 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 319: 路径 (10, 3, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ319 : Fin 3 → Fin 1
s₅₅ₗ319 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 320: 路径 (10, 3, 2, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ320 : Fin 2 → Fin 1
s₅₅ₗ320 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 321: 路径 (10, 3, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ321 : Fin 3 → Fin 1
s₅₅ₗ321 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 322: 路径 (10, 3, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ322 : Fin 3 → Fin 1
s₅₅ₗ322 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 323: 路径 (10, 3, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ323 : Fin 3 → Fin 1
s₅₅ₗ323 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 324: 路径 (10, 3, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ324 : Fin 2 → Fin 1
s₅₅ₗ324 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 325: 路径 (10, 3, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ325 : Fin 3 → Fin 1
s₅₅ₗ325 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 326: 路径 (10, 3, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ326 : Fin 3 → Fin 1
s₅₅ₗ326 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 327: 路径 (10, 3, 3, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ327 : Fin 2 → Fin 1
s₅₅ₗ327 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 328: 路径 (10, 3, 3, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ328 : Fin 3 → Fin 1
s₅₅ₗ328 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 329: 路径 (10, 3, 3, 2, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ329 : Fin 3 → Fin 1
s₅₅ₗ329 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 330: 路径 (10, 3, 3, 2, 2, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ330 : Fin 2 → Fin 1
s₅₅ₗ330 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 331: 路径 (10, 3, 3, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ331 : Fin 3 → Fin 1
s₅₅ₗ331 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 332: 路径 (10, 3, 3, 3), 选格 [1, 2, 3], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ332 : Fin 3 → Fin 1
s₅₅ₗ332 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 333: 路径 (10, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ333 : Fin 1 → Fin 1
s₅₅ₗ333 = (λ { fzero → fzero })

--   叶 334: 路径 (10, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ334 : Fin 3 → Fin 1
s₅₅ₗ334 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 335: 路径 (10, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ335 : Fin 3 → Fin 1
s₅₅ₗ335 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 336: 路径 (10, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ336 : Fin 2 → Fin 1
s₅₅ₗ336 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 337: 路径 (10, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ337 : Fin 3 → Fin 1
s₅₅ₗ337 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 338: 路径 (10, 5, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ338 : Fin 3 → Fin 1
s₅₅ₗ338 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 339: 路径 (10, 5, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ339 : Fin 2 → Fin 1
s₅₅ₗ339 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 340: 路径 (10, 5, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ340 : Fin 3 → Fin 1
s₅₅ₗ340 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 341: 路径 (10, 5, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ341 : Fin 3 → Fin 1
s₅₅ₗ341 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 342: 路径 (10, 5, 2, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ342 : Fin 2 → Fin 1
s₅₅ₗ342 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 343: 路径 (10, 5, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ343 : Fin 3 → Fin 1
s₅₅ₗ343 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 344: 路径 (10, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ344 : Fin 3 → Fin 1
s₅₅ₗ344 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 345: 路径 (10, 5, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ345 : Fin 3 → Fin 1
s₅₅ₗ345 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 346: 路径 (10, 5, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ346 : Fin 2 → Fin 1
s₅₅ₗ346 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 347: 路径 (10, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ347 : Fin 3 → Fin 1
s₅₅ₗ347 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 348: 路径 (10, 5, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ348 : Fin 3 → Fin 1
s₅₅ₗ348 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 349: 路径 (10, 5, 3, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ349 : Fin 2 → Fin 1
s₅₅ₗ349 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 350: 路径 (10, 5, 3, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ350 : Fin 3 → Fin 1
s₅₅ₗ350 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 351: 路径 (10, 5, 3, 2, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ351 : Fin 3 → Fin 1
s₅₅ₗ351 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 352: 路径 (10, 5, 3, 2, 2, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ352 : Fin 2 → Fin 1
s₅₅ₗ352 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 353: 路径 (10, 5, 3, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ353 : Fin 3 → Fin 1
s₅₅ₗ353 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 354: 路径 (10, 5, 3, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ354 : Fin 1 → Fin 3 → Trit
A₅₅ₗ354 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ354 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ354 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ354 fzero fzero = refl
orth₅₅ₗ354 fzero (fsuc fzero) = refl
orth₅₅ₗ354 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ354 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ354 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ354 = line-bound≡ B₅₅ A₅₅ₗ354 9 refl

--   叶 355: 路径 (10, 5, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ355 : Fin 1 → Fin 1
s₅₅ₗ355 = (λ { fzero → fzero })

--   叶 356: 路径 (10, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ356 : Fin 2 → Fin 1
s₅₅ₗ356 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 357: 路径 (10, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ357 : Fin 3 → Fin 1
s₅₅ₗ357 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 358: 路径 (10, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ358 : Fin 3 → Fin 1
s₅₅ₗ358 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 359: 路径 (10, 6, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ359 : Fin 2 → Fin 1
s₅₅ₗ359 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 360: 路径 (10, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ360 : Fin 3 → Fin 1
s₅₅ₗ360 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 361: 路径 (10, 6, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ361 : Fin 3 → Fin 1
s₅₅ₗ361 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 362: 路径 (10, 6, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ362 : Fin 2 → Fin 1
s₅₅ₗ362 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 363: 路径 (10, 6, 2, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ363 : Fin 1 → Fin 3 → Trit
A₅₅ₗ363 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ363 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ363 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ363 fzero fzero = refl
orth₅₅ₗ363 fzero (fsuc fzero) = refl
orth₅₅ₗ363 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ363 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ363 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ363 = line-bound≡ B₅₅ A₅₅ₗ363 9 refl

--   叶 364: 路径 (10, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ364 : Fin 3 → Fin 1
s₅₅ₗ364 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 365: 路径 (10, 6, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ365 : Fin 3 → Fin 1
s₅₅ₗ365 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 366: 路径 (10, 6, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ366 : Fin 2 → Fin 1
s₅₅ₗ366 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 367: 路径 (10, 6, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ367 : Fin 3 → Fin 1
s₅₅ₗ367 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 368: 路径 (10, 6, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ368 : Fin 3 → Fin 1
s₅₅ₗ368 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 369: 路径 (10, 6, 3, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ369 : Fin 2 → Fin 1
s₅₅ₗ369 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 370: 路径 (10, 6, 3, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ370 : Fin 1 → Fin 3 → Trit
A₅₅ₗ370 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ370 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ370 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ370 fzero fzero = refl
orth₅₅ₗ370 fzero (fsuc fzero) = refl
orth₅₅ₗ370 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ370 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ370 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ370 = line-bound≡ B₅₅ A₅₅ₗ370 9 refl

--   叶 371: 路径 (10, 6, 3, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ371 : Fin 3 → Fin 1
s₅₅ₗ371 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 372: 路径 (10, 6, 3, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ372 : Fin 3 → Fin 1
s₅₅ₗ372 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 373: 路径 (10, 6, 3, 3, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ373 : Fin 2 → Fin 1
s₅₅ₗ373 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 374: 路径 (10, 6, 3, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ374 : Fin 3 → Fin 1
s₅₅ₗ374 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 375: 路径 (10, 6, 3, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ375 : Fin 3 → Fin 1
s₅₅ₗ375 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 376: 路径 (10, 6, 3, 3, 2, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ376 : Fin 2 → Fin 1
s₅₅ₗ376 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 377: 路径 (10, 6, 3, 3, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ377 : Fin 1 → Fin 3 → Trit
A₅₅ₗ377 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ377 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ377 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ377 fzero fzero = refl
orth₅₅ₗ377 fzero (fsuc fzero) = refl
orth₅₅ₗ377 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ377 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ377 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ377 = line-bound≡ B₅₅ A₅₅ₗ377 9 refl

--   叶 378: 路径 (10, 6, 3, 3, 3), 选格 [2, 3, 4], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ378 : Fin 3 → Fin 1
s₅₅ₗ378 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 379: 路径 (10, 6, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ379 : Fin 1 → Fin 1
s₅₅ₗ379 = (λ { fzero → fzero })

--   叶 380: 路径 (10, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ380 : Fin 3 → Fin 1
s₅₅ₗ380 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 381: 路径 (10, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ381 : Fin 3 → Fin 1
s₅₅ₗ381 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 382: 路径 (10, 6, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ382 : Fin 2 → Fin 1
s₅₅ₗ382 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 383: 路径 (10, 6, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ383 : Fin 3 → Fin 1
s₅₅ₗ383 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 384: 路径 (10, 6, 5, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ384 : Fin 3 → Fin 1
s₅₅ₗ384 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 385: 路径 (10, 6, 5, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ385 : Fin 2 → Fin 1
s₅₅ₗ385 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 386: 路径 (10, 6, 5, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ386 : Fin 1 → Fin 3 → Trit
A₅₅ₗ386 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ386 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ386 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ386 fzero fzero = refl
orth₅₅ₗ386 fzero (fsuc fzero) = refl
orth₅₅ₗ386 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ386 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ386 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ386 = line-bound≡ B₅₅ A₅₅ₗ386 9 refl

--   叶 387: 路径 (10, 6, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ387 : Fin 3 → Fin 1
s₅₅ₗ387 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 388: 路径 (10, 6, 5, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ388 : Fin 3 → Fin 1
s₅₅ₗ388 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 389: 路径 (10, 6, 5, 3, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ389 : Fin 2 → Fin 1
s₅₅ₗ389 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 390: 路径 (10, 6, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ390 : Fin 3 → Fin 1
s₅₅ₗ390 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 391: 路径 (10, 6, 5, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ391 : Fin 3 → Fin 1
s₅₅ₗ391 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 392: 路径 (10, 6, 5, 3, 2, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ392 : Fin 2 → Fin 1
s₅₅ₗ392 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 393: 路径 (10, 6, 5, 3, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ393 : Fin 1 → Fin 3 → Trit
A₅₅ₗ393 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ393 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ393 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ393 fzero fzero = refl
orth₅₅ₗ393 fzero (fsuc fzero) = refl
orth₅₅ₗ393 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ393 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ393 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ393 = line-bound≡ B₅₅ A₅₅ₗ393 9 refl

--   叶 394: 路径 (10, 6, 5, 3, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ394 : Fin 1 → Fin 3 → Trit
A₅₅ₗ394 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ394 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ394 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ394 fzero fzero = refl
orth₅₅ₗ394 fzero (fsuc fzero) = refl
orth₅₅ₗ394 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ394 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ394 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ394 = line-bound≡ B₅₅ A₅₅ₗ394 9 refl

--   叶 395: 路径 (10, 6, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ395 : Fin 1 → Fin 1
s₅₅ₗ395 = (λ { fzero → fzero })

--   叶 396: 路径 (10, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ396 : Fin 2 → Fin 1
s₅₅ₗ396 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 397: 路径 (10, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ397 : Fin 2 → Fin 1
s₅₅ₗ397 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 398: 路径 (10, 7), 选格 [1], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₅₅ₗ398 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₅ₚ7 c k) ⊗ (ω₅₅ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₅ₗ398 fzero fzero = refl
orth₅₅ₗ398 (fsuc fzero) fzero = refl

--   叶 399: 路径 (10, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ399 : Fin 3 → Fin 1
s₅₅ₗ399 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 400: 路径 (10, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ400 : Fin 3 → Fin 1
s₅₅ₗ400 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 401: 路径 (10, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ401 : Fin 2 → Fin 1
s₅₅ₗ401 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 402: 路径 (10, 8, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ402 : Fin 3 → Fin 1
s₅₅ₗ402 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 403: 路径 (10, 8, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ403 : Fin 3 → Fin 1
s₅₅ₗ403 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 404: 路径 (10, 8, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ404 : Fin 2 → Fin 1
s₅₅ₗ404 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 405: 路径 (10, 8, 2, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ405 : Fin 1 → Fin 3 → Trit
A₅₅ₗ405 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ405 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ405 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ405 fzero fzero = refl
orth₅₅ₗ405 fzero (fsuc fzero) = refl
orth₅₅ₗ405 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ405 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ405 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ405 = line-bound≡ B₅₅ A₅₅ₗ405 9 refl

--   叶 406: 路径 (10, 8, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ406 : Fin 3 → Fin 1
s₅₅ₗ406 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 407: 路径 (10, 8, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ407 : Fin 3 → Fin 1
s₅₅ₗ407 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 408: 路径 (10, 8, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ408 : Fin 2 → Fin 1
s₅₅ₗ408 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 409: 路径 (10, 8, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ409 : Fin 3 → Fin 1
s₅₅ₗ409 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 410: 路径 (10, 8, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ410 : Fin 3 → Fin 1
s₅₅ₗ410 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 411: 路径 (10, 8, 3, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ411 : Fin 2 → Fin 1
s₅₅ₗ411 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 412: 路径 (10, 8, 3, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ412 : Fin 1 → Fin 3 → Trit
A₅₅ₗ412 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ412 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ412 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ412 fzero fzero = refl
orth₅₅ₗ412 fzero (fsuc fzero) = refl
orth₅₅ₗ412 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ412 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ412 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ412 = line-bound≡ B₅₅ A₅₅ₗ412 9 refl

--   叶 413: 路径 (10, 8, 3, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ413 : Fin 3 → Fin 1
s₅₅ₗ413 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 414: 路径 (10, 8, 3, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ414 : Fin 3 → Fin 1
s₅₅ₗ414 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 415: 路径 (10, 8, 3, 3, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ415 : Fin 2 → Fin 1
s₅₅ₗ415 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 416: 路径 (10, 8, 3, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ416 : Fin 3 → Fin 1
s₅₅ₗ416 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 417: 路径 (10, 8, 3, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ417 : Fin 3 → Fin 1
s₅₅ₗ417 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 418: 路径 (10, 8, 3, 3, 2, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ418 : Fin 2 → Fin 1
s₅₅ₗ418 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 419: 路径 (10, 8, 3, 3, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ419 : Fin 1 → Fin 3 → Trit
A₅₅ₗ419 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ419 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ419 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ419 fzero fzero = refl
orth₅₅ₗ419 fzero (fsuc fzero) = refl
orth₅₅ₗ419 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ419 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ419 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ419 = line-bound≡ B₅₅ A₅₅ₗ419 9 refl

--   叶 420: 路径 (10, 8, 3, 3, 3), 选格 [2, 3, 4], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ420 : Fin 3 → Fin 1
s₅₅ₗ420 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 421: 路径 (10, 8, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ421 : Fin 1 → Fin 1
s₅₅ₗ421 = (λ { fzero → fzero })

--   叶 422: 路径 (10, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ422 : Fin 3 → Fin 1
s₅₅ₗ422 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 423: 路径 (10, 8, 5, 1), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ423 : Fin 1 → Fin 3 → Trit
A₅₅ₗ423 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ423 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ423 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ423 fzero fzero = refl
orth₅₅ₗ423 fzero (fsuc fzero) = refl
orth₅₅ₗ423 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ423 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ423 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ423 = line-bound≡ B₅₅ A₅₅ₗ423 9 refl

--   叶 424: 路径 (10, 8, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ424 : Fin 3 → Fin 1
s₅₅ₗ424 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 425: 路径 (10, 8, 5, 2, 1), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ425 : Fin 1 → Fin 3 → Trit
A₅₅ₗ425 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ425 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ425 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ425 fzero fzero = refl
orth₅₅ₗ425 fzero (fsuc fzero) = refl
orth₅₅ₗ425 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ425 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ425 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ425 = line-bound≡ B₅₅ A₅₅ₗ425 9 refl

--   叶 426: 路径 (10, 8, 5, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ426 : Fin 1 → Fin 3 → Trit
A₅₅ₗ426 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ426 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ426 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ426 fzero fzero = refl
orth₅₅ₗ426 fzero (fsuc fzero) = refl
orth₅₅ₗ426 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ426 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ426 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ426 = line-bound≡ B₅₅ A₅₅ₗ426 9 refl

--   叶 427: 路径 (10, 8, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ427 : Fin 3 → Fin 1
s₅₅ₗ427 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 428: 路径 (10, 8, 5, 3, 1), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ428 : Fin 1 → Fin 3 → Trit
A₅₅ₗ428 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ428 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ428 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ428 fzero fzero = refl
orth₅₅ₗ428 fzero (fsuc fzero) = refl
orth₅₅ₗ428 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ428 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ428 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ428 = line-bound≡ B₅₅ A₅₅ₗ428 9 refl

--   叶 429: 路径 (10, 8, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ429 : Fin 3 → Fin 1
s₅₅ₗ429 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 430: 路径 (10, 8, 5, 3, 2, 1), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ430 : Fin 1 → Fin 3 → Trit
A₅₅ₗ430 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ430 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ430 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ430 fzero fzero = refl
orth₅₅ₗ430 fzero (fsuc fzero) = refl
orth₅₅ₗ430 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ430 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ430 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ430 = line-bound≡ B₅₅ A₅₅ₗ430 9 refl

--   叶 431: 路径 (10, 8, 5, 3, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ431 : Fin 1 → Fin 3 → Trit
A₅₅ₗ431 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ431 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ431 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ431 fzero fzero = refl
orth₅₅ₗ431 fzero (fsuc fzero) = refl
orth₅₅ₗ431 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ431 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ431 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ431 = line-bound≡ B₅₅ A₅₅ₗ431 9 refl

--   叶 432: 路径 (10, 8, 5, 3, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ432 : Fin 1 → Fin 3 → Trit
A₅₅ₗ432 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ432 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ432 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ432 fzero fzero = refl
orth₅₅ₗ432 fzero (fsuc fzero) = refl
orth₅₅ₗ432 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ432 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ432 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ432 = line-bound≡ B₅₅ A₅₅ₗ432 9 refl

--   叶 433: 路径 (10, 8, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ433 : Fin 1 → Fin 1
s₅₅ₗ433 = (λ { fzero → fzero })

--   叶 434: 路径 (10, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ434 : Fin 2 → Fin 1
s₅₅ₗ434 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 435: 路径 (10, 8, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ435 : Fin 3 → Fin 1
s₅₅ₗ435 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 436: 路径 (10, 8, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ436 : Fin 3 → Fin 1
s₅₅ₗ436 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 437: 路径 (10, 8, 6, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ437 : Fin 2 → Fin 1
s₅₅ₗ437 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 438: 路径 (10, 8, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ438 : Fin 3 → Fin 1
s₅₅ₗ438 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 439: 路径 (10, 8, 6, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ439 : Fin 3 → Fin 1
s₅₅ₗ439 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 440: 路径 (10, 8, 6, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ440 : Fin 2 → Fin 1
s₅₅ₗ440 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 441: 路径 (10, 8, 6, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ441 : Fin 1 → Fin 3 → Trit
A₅₅ₗ441 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ441 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ441 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ441 fzero fzero = refl
orth₅₅ₗ441 fzero (fsuc fzero) = refl
orth₅₅ₗ441 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ441 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ441 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ441 = line-bound≡ B₅₅ A₅₅ₗ441 9 refl

--   叶 442: 路径 (10, 8, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ442 : Fin 3 → Fin 1
s₅₅ₗ442 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 443: 路径 (10, 8, 6, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ443 : Fin 3 → Fin 1
s₅₅ₗ443 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 444: 路径 (10, 8, 6, 3, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ444 : Fin 2 → Fin 1
s₅₅ₗ444 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 445: 路径 (10, 8, 6, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ445 : Fin 3 → Fin 1
s₅₅ₗ445 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 446: 路径 (10, 8, 6, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ446 : Fin 3 → Fin 1
s₅₅ₗ446 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 447: 路径 (10, 8, 6, 3, 2, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ447 : Fin 2 → Fin 1
s₅₅ₗ447 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 448: 路径 (10, 8, 6, 3, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ448 : Fin 1 → Fin 3 → Trit
A₅₅ₗ448 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ448 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ448 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ448 fzero fzero = refl
orth₅₅ₗ448 fzero (fsuc fzero) = refl
orth₅₅ₗ448 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ448 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ448 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ448 = line-bound≡ B₅₅ A₅₅ₗ448 9 refl

--   叶 449: 路径 (10, 8, 6, 3, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ449 : Fin 3 → Fin 1
s₅₅ₗ449 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 450: 路径 (10, 8, 6, 3, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ450 : Fin 3 → Fin 1
s₅₅ₗ450 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 451: 路径 (10, 8, 6, 3, 3, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ451 : Fin 2 → Fin 1
s₅₅ₗ451 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 452: 路径 (10, 8, 6, 3, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ452 : Fin 3 → Fin 1
s₅₅ₗ452 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 453: 路径 (10, 8, 6, 3, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ453 : Fin 3 → Fin 1
s₅₅ₗ453 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 454: 路径 (10, 8, 6, 3, 3, 2, 1, 1), 选格 [6, 7], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ454 : Fin 2 → Fin 1
s₅₅ₗ454 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 455: 路径 (10, 8, 6, 3, 3, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ455 : Fin 1 → Fin 3 → Trit
A₅₅ₗ455 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ455 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ455 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ455 fzero fzero = refl
orth₅₅ₗ455 fzero (fsuc fzero) = refl
orth₅₅ₗ455 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ455 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ455 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ455 = line-bound≡ B₅₅ A₅₅ₗ455 9 refl

--   叶 456: 路径 (10, 8, 6, 3, 3, 3), 选格 [3, 4, 5], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ456 : Fin 3 → Fin 1
s₅₅ₗ456 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 457: 路径 (10, 8, 6, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ457 : Fin 1 → Fin 1
s₅₅ₗ457 = (λ { fzero → fzero })

--   叶 458: 路径 (10, 8, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ458 : Fin 3 → Fin 1
s₅₅ₗ458 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 459: 路径 (10, 8, 6, 5, 1), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ459 : Fin 1 → Fin 3 → Trit
A₅₅ₗ459 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ459 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ459 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ459 fzero fzero = refl
orth₅₅ₗ459 fzero (fsuc fzero) = refl
orth₅₅ₗ459 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ459 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ459 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ459 = line-bound≡ B₅₅ A₅₅ₗ459 9 refl

--   叶 460: 路径 (10, 8, 6, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ460 : Fin 3 → Fin 1
s₅₅ₗ460 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 461: 路径 (10, 8, 6, 5, 2, 1), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ461 : Fin 1 → Fin 3 → Trit
A₅₅ₗ461 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ461 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ461 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ461 fzero fzero = refl
orth₅₅ₗ461 fzero (fsuc fzero) = refl
orth₅₅ₗ461 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ461 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ461 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ461 = line-bound≡ B₅₅ A₅₅ₗ461 9 refl

--   叶 462: 路径 (10, 8, 6, 5, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ462 : Fin 1 → Fin 3 → Trit
A₅₅ₗ462 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ462 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ462 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ462 fzero fzero = refl
orth₅₅ₗ462 fzero (fsuc fzero) = refl
orth₅₅ₗ462 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ462 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ462 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ462 = line-bound≡ B₅₅ A₅₅ₗ462 9 refl

--   叶 463: 路径 (10, 8, 6, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ463 : Fin 3 → Fin 1
s₅₅ₗ463 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 464: 路径 (10, 8, 6, 5, 3, 1), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ464 : Fin 1 → Fin 3 → Trit
A₅₅ₗ464 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ464 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ464 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ464 fzero fzero = refl
orth₅₅ₗ464 fzero (fsuc fzero) = refl
orth₅₅ₗ464 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ464 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ464 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ464 = line-bound≡ B₅₅ A₅₅ₗ464 9 refl

--   叶 465: 路径 (10, 8, 6, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ465 : Fin 3 → Fin 1
s₅₅ₗ465 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 466: 路径 (10, 8, 6, 5, 3, 2, 1), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ466 : Fin 1 → Fin 3 → Trit
A₅₅ₗ466 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ466 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ466 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ466 fzero fzero = refl
orth₅₅ₗ466 fzero (fsuc fzero) = refl
orth₅₅ₗ466 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ466 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ466 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ466 = line-bound≡ B₅₅ A₅₅ₗ466 9 refl

--   叶 467: 路径 (10, 8, 6, 5, 3, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ467 : Fin 1 → Fin 3 → Trit
A₅₅ₗ467 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ467 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ467 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ467 fzero fzero = refl
orth₅₅ₗ467 fzero (fsuc fzero) = refl
orth₅₅ₗ467 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ467 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ467 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ467 = line-bound≡ B₅₅ A₅₅ₗ467 9 refl

--   叶 468: 路径 (10, 8, 6, 5, 3, 3), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ468 : Fin 1 → Fin 3 → Trit
A₅₅ₗ468 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ468 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ468 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ468 fzero fzero = refl
orth₅₅ₗ468 fzero (fsuc fzero) = refl
orth₅₅ₗ468 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ468 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ468 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ468 = line-bound≡ B₅₅ A₅₅ₗ468 9 refl

--   叶 469: 路径 (10, 8, 6, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ469 : Fin 1 → Fin 1
s₅₅ₗ469 = (λ { fzero → fzero })

--   叶 470: 路径 (10, 8, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ470 : Fin 2 → Fin 1
s₅₅ₗ470 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 471: 路径 (10, 8, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ471 : Fin 2 → Fin 1
s₅₅ₗ471 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 472: 路径 (10, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₅₅ₗ472 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₅ₚ7 c k) ⊗ (ω₅₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₅ₗ472 fzero fzero = refl
orth₅₅ₗ472 (fsuc fzero) fzero = refl

--   叶 473: 路径 (10, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ473 : Fin 2 → Fin 1
s₅₅ₗ473 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 474: 路径 (10, 9, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ474 : Fin 3 → Fin 1
s₅₅ₗ474 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 475: 路径 (10, 9, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ475 : Fin 3 → Fin 1
s₅₅ₗ475 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 476: 路径 (10, 9, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ476 : Fin 2 → Fin 1
s₅₅ₗ476 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 477: 路径 (10, 9, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ477 : Fin 3 → Fin 1
s₅₅ₗ477 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 478: 路径 (10, 9, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ478 : Fin 3 → Fin 1
s₅₅ₗ478 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 479: 路径 (10, 9, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ479 : Fin 2 → Fin 1
s₅₅ₗ479 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 480: 路径 (10, 9, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ480 : Fin 3 → Fin 1
s₅₅ₗ480 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 481: 路径 (10, 9, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ481 : Fin 3 → Fin 1
s₅₅ₗ481 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 482: 路径 (10, 9, 2, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ482 : Fin 2 → Fin 1
s₅₅ₗ482 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 483: 路径 (10, 9, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ483 : Fin 3 → Fin 1
s₅₅ₗ483 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 484: 路径 (10, 9, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ484 : Fin 3 → Fin 1
s₅₅ₗ484 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 485: 路径 (10, 9, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ485 : Fin 3 → Fin 1
s₅₅ₗ485 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 486: 路径 (10, 9, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ486 : Fin 2 → Fin 1
s₅₅ₗ486 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 487: 路径 (10, 9, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ487 : Fin 3 → Fin 1
s₅₅ₗ487 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 488: 路径 (10, 9, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ488 : Fin 3 → Fin 1
s₅₅ₗ488 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 489: 路径 (10, 9, 3, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ489 : Fin 2 → Fin 1
s₅₅ₗ489 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 490: 路径 (10, 9, 3, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ490 : Fin 3 → Fin 1
s₅₅ₗ490 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 491: 路径 (10, 9, 3, 2, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ491 : Fin 3 → Fin 1
s₅₅ₗ491 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 492: 路径 (10, 9, 3, 2, 2, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ492 : Fin 2 → Fin 1
s₅₅ₗ492 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 493: 路径 (10, 9, 3, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ493 : Fin 3 → Fin 1
s₅₅ₗ493 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 494: 路径 (10, 9, 3, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ494 : Fin 1 → Fin 3 → Trit
A₅₅ₗ494 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ494 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ494 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ494 fzero fzero = refl
orth₅₅ₗ494 fzero (fsuc fzero) = refl
orth₅₅ₗ494 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ494 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ494 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ494 = line-bound≡ B₅₅ A₅₅ₗ494 9 refl

--   叶 495: 路径 (10, 9, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ495 : Fin 1 → Fin 1
s₅₅ₗ495 = (λ { fzero → fzero })

--   叶 496: 路径 (10, 9, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ496 : Fin 3 → Fin 1
s₅₅ₗ496 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 497: 路径 (10, 9, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ497 : Fin 3 → Fin 1
s₅₅ₗ497 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 498: 路径 (10, 9, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ498 : Fin 2 → Fin 1
s₅₅ₗ498 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 499: 路径 (10, 9, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ499 : Fin 3 → Fin 1
s₅₅ₗ499 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 500: 路径 (10, 9, 5, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ500 : Fin 3 → Fin 1
s₅₅ₗ500 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 501: 路径 (10, 9, 5, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ501 : Fin 2 → Fin 1
s₅₅ₗ501 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 502: 路径 (10, 9, 5, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ502 : Fin 3 → Fin 1
s₅₅ₗ502 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 503: 路径 (10, 9, 5, 2, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ503 : Fin 3 → Fin 1
s₅₅ₗ503 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 504: 路径 (10, 9, 5, 2, 2, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ504 : Fin 2 → Fin 1
s₅₅ₗ504 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 505: 路径 (10, 9, 5, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ505 : Fin 3 → Fin 1
s₅₅ₗ505 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 506: 路径 (10, 9, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ506 : Fin 3 → Fin 1
s₅₅ₗ506 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 507: 路径 (10, 9, 5, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ507 : Fin 3 → Fin 1
s₅₅ₗ507 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 508: 路径 (10, 9, 5, 3, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ508 : Fin 2 → Fin 1
s₅₅ₗ508 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 509: 路径 (10, 9, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ509 : Fin 3 → Fin 1
s₅₅ₗ509 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 510: 路径 (10, 9, 5, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ510 : Fin 3 → Fin 1
s₅₅ₗ510 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 511: 路径 (10, 9, 5, 3, 2, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ511 : Fin 2 → Fin 1
s₅₅ₗ511 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 512: 路径 (10, 9, 5, 3, 2, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ512 : Fin 3 → Fin 1
s₅₅ₗ512 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 513: 路径 (10, 9, 5, 3, 2, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ513 : Fin 3 → Fin 1
s₅₅ₗ513 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 514: 路径 (10, 9, 5, 3, 2, 2, 1, 1), 选格 [6, 7], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ514 : Fin 2 → Fin 1
s₅₅ₗ514 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 515: 路径 (10, 9, 5, 3, 2, 2, 2), 选格 [4, 5, 6], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ515 : Fin 3 → Fin 1
s₅₅ₗ515 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 516: 路径 (10, 9, 5, 3, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ516 : Fin 1 → Fin 3 → Trit
A₅₅ₗ516 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ516 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ516 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ516 fzero fzero = refl
orth₅₅ₗ516 fzero (fsuc fzero) = refl
orth₅₅ₗ516 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ516 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ516 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ516 = line-bound≡ B₅₅ A₅₅ₗ516 9 refl

--   叶 517: 路径 (10, 9, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ517 : Fin 1 → Fin 1
s₅₅ₗ517 = (λ { fzero → fzero })

--   叶 518: 路径 (10, 9, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ518 : Fin 2 → Fin 1
s₅₅ₗ518 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 519: 路径 (10, 9, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ519 : Fin 3 → Fin 1
s₅₅ₗ519 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 520: 路径 (10, 9, 6, 1), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ520 : Fin 1 → Fin 3 → Trit
A₅₅ₗ520 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ520 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ520 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ520 fzero fzero = refl
orth₅₅ₗ520 fzero (fsuc fzero) = refl
orth₅₅ₗ520 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ520 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ520 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ520 = line-bound≡ B₅₅ A₅₅ₗ520 9 refl

--   叶 521: 路径 (10, 9, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ521 : Fin 3 → Fin 1
s₅₅ₗ521 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 522: 路径 (10, 9, 6, 2, 1), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ522 : Fin 1 → Fin 3 → Trit
A₅₅ₗ522 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ522 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ522 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ522 fzero fzero = refl
orth₅₅ₗ522 fzero (fsuc fzero) = refl
orth₅₅ₗ522 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ522 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ522 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ522 = line-bound≡ B₅₅ A₅₅ₗ522 9 refl

--   叶 523: 路径 (10, 9, 6, 2, 2), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ523 : Fin 1 → Fin 3 → Trit
A₅₅ₗ523 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ523 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ523 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ523 fzero fzero = refl
orth₅₅ₗ523 fzero (fsuc fzero) = refl
orth₅₅ₗ523 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ523 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ523 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ523 = line-bound≡ B₅₅ A₅₅ₗ523 9 refl

--   叶 524: 路径 (10, 9, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ524 : Fin 3 → Fin 1
s₅₅ₗ524 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 525: 路径 (10, 9, 6, 3, 1), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ525 : Fin 1 → Fin 3 → Trit
A₅₅ₗ525 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ525 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ525 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ525 fzero fzero = refl
orth₅₅ₗ525 fzero (fsuc fzero) = refl
orth₅₅ₗ525 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ525 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ525 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ525 = line-bound≡ B₅₅ A₅₅ₗ525 9 refl

--   叶 526: 路径 (10, 9, 6, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ526 : Fin 3 → Fin 1
s₅₅ₗ526 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 527: 路径 (10, 9, 6, 3, 2, 1), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ527 : Fin 1 → Fin 3 → Trit
A₅₅ₗ527 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ527 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ527 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ527 fzero fzero = refl
orth₅₅ₗ527 fzero (fsuc fzero) = refl
orth₅₅ₗ527 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ527 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ527 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ527 = line-bound≡ B₅₅ A₅₅ₗ527 9 refl

--   叶 528: 路径 (10, 9, 6, 3, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ528 : Fin 1 → Fin 3 → Trit
A₅₅ₗ528 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ528 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ528 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ528 fzero fzero = refl
orth₅₅ₗ528 fzero (fsuc fzero) = refl
orth₅₅ₗ528 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ528 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ528 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ528 = line-bound≡ B₅₅ A₅₅ₗ528 9 refl

--   叶 529: 路径 (10, 9, 6, 3, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ529 : Fin 1 → Fin 3 → Trit
A₅₅ₗ529 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ529 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ529 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ529 fzero fzero = refl
orth₅₅ₗ529 fzero (fsuc fzero) = refl
orth₅₅ₗ529 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ529 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ529 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ529 = line-bound≡ B₅₅ A₅₅ₗ529 9 refl

--   叶 530: 路径 (10, 9, 6, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ530 : Fin 1 → Fin 1
s₅₅ₗ530 = (λ { fzero → fzero })

--   叶 531: 路径 (10, 9, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ531 : Fin 3 → Fin 1
s₅₅ₗ531 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 532: 路径 (10, 9, 6, 5, 1), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ532 : Fin 1 → Fin 3 → Trit
A₅₅ₗ532 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ532 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ532 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ532 fzero fzero = refl
orth₅₅ₗ532 fzero (fsuc fzero) = refl
orth₅₅ₗ532 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ532 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ532 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ532 = line-bound≡ B₅₅ A₅₅ₗ532 9 refl

--   叶 533: 路径 (10, 9, 6, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ533 : Fin 3 → Fin 1
s₅₅ₗ533 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 534: 路径 (10, 9, 6, 5, 2, 1), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ534 : Fin 1 → Fin 3 → Trit
A₅₅ₗ534 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ534 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ534 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ534 fzero fzero = refl
orth₅₅ₗ534 fzero (fsuc fzero) = refl
orth₅₅ₗ534 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ534 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ534 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ534 = line-bound≡ B₅₅ A₅₅ₗ534 9 refl

--   叶 535: 路径 (10, 9, 6, 5, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ535 : Fin 1 → Fin 3 → Trit
A₅₅ₗ535 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ535 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ535 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ535 fzero fzero = refl
orth₅₅ₗ535 fzero (fsuc fzero) = refl
orth₅₅ₗ535 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ535 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ535 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ535 = line-bound≡ B₅₅ A₅₅ₗ535 9 refl

--   叶 536: 路径 (10, 9, 6, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ536 : Fin 3 → Fin 1
s₅₅ₗ536 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 537: 路径 (10, 9, 6, 5, 3, 1), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ537 : Fin 1 → Fin 3 → Trit
A₅₅ₗ537 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ537 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ537 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ537 fzero fzero = refl
orth₅₅ₗ537 fzero (fsuc fzero) = refl
orth₅₅ₗ537 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ537 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ537 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ537 = line-bound≡ B₅₅ A₅₅ₗ537 9 refl

--   叶 538: 路径 (10, 9, 6, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ538 : Fin 3 → Fin 1
s₅₅ₗ538 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 539: 路径 (10, 9, 6, 5, 3, 2, 1), 选格 [1, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ539 : Fin 1 → Fin 3 → Trit
A₅₅ₗ539 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ539 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ539 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ539 fzero fzero = refl
orth₅₅ₗ539 fzero (fsuc fzero) = refl
orth₅₅ₗ539 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ539 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ539 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ539 = line-bound≡ B₅₅ A₅₅ₗ539 9 refl

--   叶 540: 路径 (10, 9, 6, 5, 3, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ540 : Fin 1 → Fin 3 → Trit
A₅₅ₗ540 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ540 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ540 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ540 fzero fzero = refl
orth₅₅ₗ540 fzero (fsuc fzero) = refl
orth₅₅ₗ540 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ540 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ540 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ540 = line-bound≡ B₅₅ A₅₅ₗ540 9 refl

--   叶 541: 路径 (10, 9, 6, 5, 3, 3), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ541 : Fin 1 → Fin 3 → Trit
A₅₅ₗ541 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ541 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ541 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ541 fzero fzero = refl
orth₅₅ₗ541 fzero (fsuc fzero) = refl
orth₅₅ₗ541 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ541 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ541 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ541 = line-bound≡ B₅₅ A₅₅ₗ541 9 refl

--   叶 542: 路径 (10, 9, 6, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ542 : Fin 1 → Fin 1
s₅₅ₗ542 = (λ { fzero → fzero })

--   叶 543: 路径 (10, 9, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ543 : Fin 2 → Fin 1
s₅₅ₗ543 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 544: 路径 (10, 9, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ544 : Fin 2 → Fin 1
s₅₅ₗ544 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 545: 路径 (10, 9, 7), 选格 [2], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₅₅ₗ545 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₅ₚ7 c k) ⊗ (ω₅₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₅ₗ545 fzero fzero = refl
orth₅₅ₗ545 (fsuc fzero) fzero = refl

--   叶 546: 路径 (10, 9, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ546 : Fin 3 → Fin 1
s₅₅ₗ546 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 547: 路径 (10, 9, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ547 : Fin 3 → Fin 1
s₅₅ₗ547 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 548: 路径 (10, 9, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ548 : Fin 2 → Fin 1
s₅₅ₗ548 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 549: 路径 (10, 9, 8, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ549 : Fin 3 → Fin 1
s₅₅ₗ549 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 550: 路径 (10, 9, 8, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ550 : Fin 3 → Fin 1
s₅₅ₗ550 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 551: 路径 (10, 9, 8, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ551 : Fin 2 → Fin 1
s₅₅ₗ551 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 552: 路径 (10, 9, 8, 2, 2), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ552 : Fin 1 → Fin 3 → Trit
A₅₅ₗ552 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ552 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ552 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ552 fzero fzero = refl
orth₅₅ₗ552 fzero (fsuc fzero) = refl
orth₅₅ₗ552 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ552 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ552 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ552 = line-bound≡ B₅₅ A₅₅ₗ552 9 refl

--   叶 553: 路径 (10, 9, 8, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ553 : Fin 3 → Fin 1
s₅₅ₗ553 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 554: 路径 (10, 9, 8, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ554 : Fin 3 → Fin 1
s₅₅ₗ554 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 555: 路径 (10, 9, 8, 3, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ555 : Fin 2 → Fin 1
s₅₅ₗ555 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 556: 路径 (10, 9, 8, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ556 : Fin 3 → Fin 1
s₅₅ₗ556 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 557: 路径 (10, 9, 8, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ557 : Fin 3 → Fin 1
s₅₅ₗ557 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 558: 路径 (10, 9, 8, 3, 2, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ558 : Fin 2 → Fin 1
s₅₅ₗ558 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 559: 路径 (10, 9, 8, 3, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ559 : Fin 1 → Fin 3 → Trit
A₅₅ₗ559 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ559 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ559 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ559 fzero fzero = refl
orth₅₅ₗ559 fzero (fsuc fzero) = refl
orth₅₅ₗ559 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ559 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ559 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ559 = line-bound≡ B₅₅ A₅₅ₗ559 9 refl

--   叶 560: 路径 (10, 9, 8, 3, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ560 : Fin 1 → Fin 3 → Trit
A₅₅ₗ560 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ560 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ560 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ560 fzero fzero = refl
orth₅₅ₗ560 fzero (fsuc fzero) = refl
orth₅₅ₗ560 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ560 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ560 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ560 = line-bound≡ B₅₅ A₅₅ₗ560 9 refl

--   叶 561: 路径 (10, 9, 8, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ561 : Fin 1 → Fin 1
s₅₅ₗ561 = (λ { fzero → fzero })

--   叶 562: 路径 (10, 9, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ562 : Fin 3 → Fin 1
s₅₅ₗ562 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 563: 路径 (10, 9, 8, 5, 1), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ563 : Fin 1 → Fin 3 → Trit
A₅₅ₗ563 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ563 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ563 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ563 fzero fzero = refl
orth₅₅ₗ563 fzero (fsuc fzero) = refl
orth₅₅ₗ563 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ563 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ563 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ563 = line-bound≡ B₅₅ A₅₅ₗ563 9 refl

--   叶 564: 路径 (10, 9, 8, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ564 : Fin 3 → Fin 1
s₅₅ₗ564 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 565: 路径 (10, 9, 8, 5, 2, 1), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ565 : Fin 1 → Fin 3 → Trit
A₅₅ₗ565 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ565 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ565 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ565 fzero fzero = refl
orth₅₅ₗ565 fzero (fsuc fzero) = refl
orth₅₅ₗ565 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ565 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ565 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ565 = line-bound≡ B₅₅ A₅₅ₗ565 9 refl

--   叶 566: 路径 (10, 9, 8, 5, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ566 : Fin 1 → Fin 3 → Trit
A₅₅ₗ566 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ566 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ566 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ566 fzero fzero = refl
orth₅₅ₗ566 fzero (fsuc fzero) = refl
orth₅₅ₗ566 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ566 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ566 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ566 = line-bound≡ B₅₅ A₅₅ₗ566 9 refl

--   叶 567: 路径 (10, 9, 8, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ567 : Fin 3 → Fin 1
s₅₅ₗ567 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 568: 路径 (10, 9, 8, 5, 3, 1), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ568 : Fin 1 → Fin 3 → Trit
A₅₅ₗ568 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ568 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ568 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ568 fzero fzero = refl
orth₅₅ₗ568 fzero (fsuc fzero) = refl
orth₅₅ₗ568 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ568 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ568 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ568 = line-bound≡ B₅₅ A₅₅ₗ568 9 refl

--   叶 569: 路径 (10, 9, 8, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ569 : Fin 3 → Fin 1
s₅₅ₗ569 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 570: 路径 (10, 9, 8, 5, 3, 2, 1), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ570 : Fin 1 → Fin 3 → Trit
A₅₅ₗ570 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ570 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ570 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ570 fzero fzero = refl
orth₅₅ₗ570 fzero (fsuc fzero) = refl
orth₅₅ₗ570 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ570 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ570 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ570 = line-bound≡ B₅₅ A₅₅ₗ570 9 refl

--   叶 571: 路径 (10, 9, 8, 5, 3, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ571 : Fin 1 → Fin 3 → Trit
A₅₅ₗ571 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ571 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ571 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ571 fzero fzero = refl
orth₅₅ₗ571 fzero (fsuc fzero) = refl
orth₅₅ₗ571 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ571 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ571 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ571 = line-bound≡ B₅₅ A₅₅ₗ571 9 refl

--   叶 572: 路径 (10, 9, 8, 5, 3, 3), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ572 : Fin 1 → Fin 3 → Trit
A₅₅ₗ572 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ572 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ572 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ572 fzero fzero = refl
orth₅₅ₗ572 fzero (fsuc fzero) = refl
orth₅₅ₗ572 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ572 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ572 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ572 = line-bound≡ B₅₅ A₅₅ₗ572 9 refl

--   叶 573: 路径 (10, 9, 8, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ573 : Fin 1 → Fin 1
s₅₅ₗ573 = (λ { fzero → fzero })

--   叶 574: 路径 (10, 9, 8, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ574 : Fin 2 → Fin 1
s₅₅ₗ574 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 575: 路径 (10, 9, 8, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ575 : Fin 3 → Fin 1
s₅₅ₗ575 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 576: 路径 (10, 9, 8, 6, 1), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ576 : Fin 1 → Fin 3 → Trit
A₅₅ₗ576 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ576 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ576 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ576 fzero fzero = refl
orth₅₅ₗ576 fzero (fsuc fzero) = refl
orth₅₅ₗ576 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ576 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ576 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ576 = line-bound≡ B₅₅ A₅₅ₗ576 9 refl

--   叶 577: 路径 (10, 9, 8, 6, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ577 : Fin 3 → Fin 1
s₅₅ₗ577 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 578: 路径 (10, 9, 8, 6, 2, 1), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ578 : Fin 1 → Fin 3 → Trit
A₅₅ₗ578 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ578 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ578 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ578 fzero fzero = refl
orth₅₅ₗ578 fzero (fsuc fzero) = refl
orth₅₅ₗ578 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ578 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ578 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ578 = line-bound≡ B₅₅ A₅₅ₗ578 9 refl

--   叶 579: 路径 (10, 9, 8, 6, 2, 2), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ579 : Fin 1 → Fin 3 → Trit
A₅₅ₗ579 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ579 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ579 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ579 fzero fzero = refl
orth₅₅ₗ579 fzero (fsuc fzero) = refl
orth₅₅ₗ579 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ579 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ579 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ579 = line-bound≡ B₅₅ A₅₅ₗ579 9 refl

--   叶 580: 路径 (10, 9, 8, 6, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ580 : Fin 3 → Fin 1
s₅₅ₗ580 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 581: 路径 (10, 9, 8, 6, 3, 1), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ581 : Fin 1 → Fin 3 → Trit
A₅₅ₗ581 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ581 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ581 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ581 fzero fzero = refl
orth₅₅ₗ581 fzero (fsuc fzero) = refl
orth₅₅ₗ581 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ581 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ581 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ581 = line-bound≡ B₅₅ A₅₅ₗ581 9 refl

--   叶 582: 路径 (10, 9, 8, 6, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ582 : Fin 3 → Fin 1
s₅₅ₗ582 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 583: 路径 (10, 9, 8, 6, 3, 2, 1), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ583 : Fin 1 → Fin 3 → Trit
A₅₅ₗ583 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ583 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ583 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ583 fzero fzero = refl
orth₅₅ₗ583 fzero (fsuc fzero) = refl
orth₅₅ₗ583 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ583 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ583 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ583 = line-bound≡ B₅₅ A₅₅ₗ583 9 refl

--   叶 584: 路径 (10, 9, 8, 6, 3, 2, 2), 选格 [3, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ584 : Fin 1 → Fin 3 → Trit
A₅₅ₗ584 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ584 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ584 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ584 fzero fzero = refl
orth₅₅ₗ584 fzero (fsuc fzero) = refl
orth₅₅ₗ584 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ584 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ584 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ584 = line-bound≡ B₅₅ A₅₅ₗ584 9 refl

--   叶 585: 路径 (10, 9, 8, 6, 3, 3), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ585 : Fin 1 → Fin 3 → Trit
A₅₅ₗ585 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ585 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ585 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ585 fzero fzero = refl
orth₅₅ₗ585 fzero (fsuc fzero) = refl
orth₅₅ₗ585 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ585 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ585 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ585 = line-bound≡ B₅₅ A₅₅ₗ585 9 refl

--   叶 586: 路径 (10, 9, 8, 6, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ586 : Fin 1 → Fin 1
s₅₅ₗ586 = (λ { fzero → fzero })

--   叶 587: 路径 (10, 9, 8, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ587 : Fin 3 → Fin 1
s₅₅ₗ587 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 588: 路径 (10, 9, 8, 6, 5, 1), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ588 : Fin 1 → Fin 3 → Trit
A₅₅ₗ588 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ588 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ588 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ588 fzero fzero = refl
orth₅₅ₗ588 fzero (fsuc fzero) = refl
orth₅₅ₗ588 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ588 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ588 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ588 = line-bound≡ B₅₅ A₅₅ₗ588 9 refl

--   叶 589: 路径 (10, 9, 8, 6, 5, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ589 : Fin 3 → Fin 1
s₅₅ₗ589 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 590: 路径 (10, 9, 8, 6, 5, 2, 1), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ590 : Fin 1 → Fin 3 → Trit
A₅₅ₗ590 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ590 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ590 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ590 fzero fzero = refl
orth₅₅ₗ590 fzero (fsuc fzero) = refl
orth₅₅ₗ590 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ590 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ590 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ590 = line-bound≡ B₅₅ A₅₅ₗ590 9 refl

--   叶 591: 路径 (10, 9, 8, 6, 5, 2, 2), 选格 [3, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ591 : Fin 1 → Fin 3 → Trit
A₅₅ₗ591 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ591 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ591 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ591 fzero fzero = refl
orth₅₅ₗ591 fzero (fsuc fzero) = refl
orth₅₅ₗ591 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ591 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ591 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ591 = line-bound≡ B₅₅ A₅₅ₗ591 9 refl

--   叶 592: 路径 (10, 9, 8, 6, 5, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ592 : Fin 3 → Fin 1
s₅₅ₗ592 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 593: 路径 (10, 9, 8, 6, 5, 3, 1), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ593 : Fin 1 → Fin 3 → Trit
A₅₅ₗ593 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ593 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ593 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ593 fzero fzero = refl
orth₅₅ₗ593 fzero (fsuc fzero) = refl
orth₅₅ₗ593 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ593 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ593 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ593 = line-bound≡ B₅₅ A₅₅ₗ593 9 refl

--   叶 594: 路径 (10, 9, 8, 6, 5, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ594 : Fin 3 → Fin 1
s₅₅ₗ594 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 595: 路径 (10, 9, 8, 6, 5, 3, 2, 1), 选格 [1, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ595 : Fin 1 → Fin 3 → Trit
A₅₅ₗ595 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ595 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ595 c k) ⊗ (ω₅₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ595 fzero fzero = refl
orth₅₅ₗ595 fzero (fsuc fzero) = refl
orth₅₅ₗ595 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ595 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ595 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ595 = line-bound≡ B₅₅ A₅₅ₗ595 9 refl

--   叶 596: 路径 (10, 9, 8, 6, 5, 3, 2, 2), 选格 [3, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ596 : Fin 1 → Fin 3 → Trit
A₅₅ₗ596 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ596 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ596 c k) ⊗ (ω₅₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ596 fzero fzero = refl
orth₅₅ₗ596 fzero (fsuc fzero) = refl
orth₅₅ₗ596 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ596 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ596 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ596 = line-bound≡ B₅₅ A₅₅ₗ596 9 refl

--   叶 597: 路径 (10, 9, 8, 6, 5, 3, 3), 选格 [4, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ597 : Fin 1 → Fin 3 → Trit
A₅₅ₗ597 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ597 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ597 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ597 fzero fzero = refl
orth₅₅ₗ597 fzero (fsuc fzero) = refl
orth₅₅ₗ597 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ597 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ597 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ597 = line-bound≡ B₅₅ A₅₅ₗ597 9 refl

--   叶 598: 路径 (10, 9, 8, 6, 5, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ598 : Fin 1 → Fin 1
s₅₅ₗ598 = (λ { fzero → fzero })

--   叶 599: 路径 (10, 9, 8, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ599 : Fin 2 → Fin 1
s₅₅ₗ599 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 600: 路径 (10, 9, 8, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ600 : Fin 2 → Fin 1
s₅₅ₗ600 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 601: 路径 (10, 9, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₅₅ₗ601 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₅ₚ7 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₅ₗ601 fzero fzero = refl
orth₅₅ₗ601 (fsuc fzero) fzero = refl

--   叶 602: 路径 (10, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ602 : Fin 2 → Fin 1
s₅₅ₗ602 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 603: 路径 (10, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
orth₅₅ₗ603 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₅₅ₚ9 c k) ⊗ (ω₅₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ603 fzero fzero = refl
orth₅₅ₗ603 fzero (fsuc fzero) = refl
orth₅₅ₗ603 (fsuc fzero) fzero = refl
orth₅₅ₗ603 (fsuc fzero) (fsuc fzero) = refl

--   叶 604: 路径 (10, 10, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ604 : Fin 3 → Fin 1
s₅₅ₗ604 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 605: 路径 (10, 10, 1), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ605 : Fin 1 → Fin 3 → Trit
A₅₅ₗ605 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ605 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ605 c k) ⊗ (ω₅₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ605 fzero fzero = refl
orth₅₅ₗ605 fzero (fsuc fzero) = refl
orth₅₅ₗ605 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ605 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ605 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ605 = line-bound≡ B₅₅ A₅₅ₗ605 9 refl

--   叶 606: 路径 (10, 10, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ606 : Fin 3 → Fin 1
s₅₅ₗ606 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 607: 路径 (10, 10, 2, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ607 : Fin 1 → Fin 3 → Trit
A₅₅ₗ607 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ607 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ607 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ607 fzero fzero = refl
orth₅₅ₗ607 fzero (fsuc fzero) = refl
orth₅₅ₗ607 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ607 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ607 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ607 = line-bound≡ B₅₅ A₅₅ₗ607 9 refl

--   叶 608: 路径 (10, 10, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ608 : Fin 3 → Fin 1
s₅₅ₗ608 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 609: 路径 (10, 10, 2, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ609 : Fin 1 → Fin 3 → Trit
A₅₅ₗ609 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ609 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ609 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ609 fzero fzero = refl
orth₅₅ₗ609 fzero (fsuc fzero) = refl
orth₅₅ₗ609 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ609 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ609 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ609 = line-bound≡ B₅₅ A₅₅ₗ609 9 refl

--   叶 610: 路径 (10, 10, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ610 : Fin 3 → Fin 1
s₅₅ₗ610 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 611: 路径 (10, 10, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ611 : Fin 3 → Fin 1
s₅₅ₗ611 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 612: 路径 (10, 10, 3, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ612 : Fin 1 → Fin 3 → Trit
A₅₅ₗ612 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ612 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ612 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ612 fzero fzero = refl
orth₅₅ₗ612 fzero (fsuc fzero) = refl
orth₅₅ₗ612 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ612 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ612 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ612 = line-bound≡ B₅₅ A₅₅ₗ612 9 refl

--   叶 613: 路径 (10, 10, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ613 : Fin 3 → Fin 1
s₅₅ₗ613 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 614: 路径 (10, 10, 3, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ614 : Fin 1 → Fin 3 → Trit
A₅₅ₗ614 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ614 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ614 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ614 fzero fzero = refl
orth₅₅ₗ614 fzero (fsuc fzero) = refl
orth₅₅ₗ614 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ614 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ614 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ614 = line-bound≡ B₅₅ A₅₅ₗ614 9 refl

--   叶 615: 路径 (10, 10, 3, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ615 : Fin 3 → Fin 1
s₅₅ₗ615 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 616: 路径 (10, 10, 3, 2, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ616 : Fin 1 → Fin 3 → Trit
A₅₅ₗ616 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ616 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ616 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ616 fzero fzero = refl
orth₅₅ₗ616 fzero (fsuc fzero) = refl
orth₅₅ₗ616 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ616 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ616 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ616 = line-bound≡ B₅₅ A₅₅ₗ616 9 refl

--   叶 617: 路径 (10, 10, 3, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ617 : Fin 3 → Fin 1
s₅₅ₗ617 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 618: 路径 (10, 10, 3, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ618 : Fin 3 → Fin 1
s₅₅ₗ618 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 619: 路径 (10, 10, 3, 3, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ619 : Fin 1 → Fin 3 → Trit
A₅₅ₗ619 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ619 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ619 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ619 fzero fzero = refl
orth₅₅ₗ619 fzero (fsuc fzero) = refl
orth₅₅ₗ619 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ619 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ619 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ619 = line-bound≡ B₅₅ A₅₅ₗ619 9 refl

--   叶 620: 路径 (10, 10, 3, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ620 : Fin 3 → Fin 1
s₅₅ₗ620 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 621: 路径 (10, 10, 3, 3, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ621 : Fin 1 → Fin 3 → Trit
A₅₅ₗ621 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ621 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ621 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ621 fzero fzero = refl
orth₅₅ₗ621 fzero (fsuc fzero) = refl
orth₅₅ₗ621 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ621 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ621 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ621 = line-bound≡ B₅₅ A₅₅ₗ621 9 refl

--   叶 622: 路径 (10, 10, 3, 3, 2, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ622 : Fin 3 → Fin 1
s₅₅ₗ622 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 623: 路径 (10, 10, 3, 3, 2, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ623 : Fin 1 → Fin 3 → Trit
A₅₅ₗ623 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ623 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ623 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ623 fzero fzero = refl
orth₅₅ₗ623 fzero (fsuc fzero) = refl
orth₅₅ₗ623 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ623 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ623 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ623 = line-bound≡ B₅₅ A₅₅ₗ623 9 refl

--   叶 624: 路径 (10, 10, 3, 3, 2, 2, 2), 选格 [4, 5, 6], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ624 : Fin 3 → Fin 1
s₅₅ₗ624 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 625: 路径 (10, 10, 3, 3, 3), 选格 [2, 3, 4], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ625 : Fin 3 → Fin 1
s₅₅ₗ625 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 626: 路径 (10, 10, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ626 : Fin 1 → Fin 1
s₅₅ₗ626 = (λ { fzero → fzero })

--   叶 627: 路径 (10, 10, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ627 : Fin 3 → Fin 1
s₅₅ₗ627 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 628: 路径 (10, 10, 5, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ628 : Fin 1 → Fin 3 → Trit
A₅₅ₗ628 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ628 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ628 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ628 fzero fzero = refl
orth₅₅ₗ628 fzero (fsuc fzero) = refl
orth₅₅ₗ628 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ628 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ628 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ628 = line-bound≡ B₅₅ A₅₅ₗ628 9 refl

--   叶 629: 路径 (10, 10, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ629 : Fin 3 → Fin 1
s₅₅ₗ629 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 630: 路径 (10, 10, 5, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ630 : Fin 1 → Fin 3 → Trit
A₅₅ₗ630 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ630 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ630 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ630 fzero fzero = refl
orth₅₅ₗ630 fzero (fsuc fzero) = refl
orth₅₅ₗ630 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ630 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ630 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ630 = line-bound≡ B₅₅ A₅₅ₗ630 9 refl

--   叶 631: 路径 (10, 10, 5, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ631 : Fin 3 → Fin 1
s₅₅ₗ631 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 632: 路径 (10, 10, 5, 2, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ632 : Fin 1 → Fin 3 → Trit
A₅₅ₗ632 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ632 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ632 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ632 fzero fzero = refl
orth₅₅ₗ632 fzero (fsuc fzero) = refl
orth₅₅ₗ632 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ632 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ632 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ632 = line-bound≡ B₅₅ A₅₅ₗ632 9 refl

--   叶 633: 路径 (10, 10, 5, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ633 : Fin 3 → Fin 1
s₅₅ₗ633 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 634: 路径 (10, 10, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ634 : Fin 3 → Fin 1
s₅₅ₗ634 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 635: 路径 (10, 10, 5, 3, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ635 : Fin 1 → Fin 3 → Trit
A₅₅ₗ635 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ635 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ635 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ635 fzero fzero = refl
orth₅₅ₗ635 fzero (fsuc fzero) = refl
orth₅₅ₗ635 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ635 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ635 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ635 = line-bound≡ B₅₅ A₅₅ₗ635 9 refl

--   叶 636: 路径 (10, 10, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ636 : Fin 3 → Fin 1
s₅₅ₗ636 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 637: 路径 (10, 10, 5, 3, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ637 : Fin 1 → Fin 3 → Trit
A₅₅ₗ637 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ637 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ637 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ637 fzero fzero = refl
orth₅₅ₗ637 fzero (fsuc fzero) = refl
orth₅₅ₗ637 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ637 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ637 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ637 = line-bound≡ B₅₅ A₅₅ₗ637 9 refl

--   叶 638: 路径 (10, 10, 5, 3, 2, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ638 : Fin 3 → Fin 1
s₅₅ₗ638 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 639: 路径 (10, 10, 5, 3, 2, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ639 : Fin 1 → Fin 3 → Trit
A₅₅ₗ639 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ639 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ639 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ639 fzero fzero = refl
orth₅₅ₗ639 fzero (fsuc fzero) = refl
orth₅₅ₗ639 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ639 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ639 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ639 = line-bound≡ B₅₅ A₅₅ₗ639 9 refl

--   叶 640: 路径 (10, 10, 5, 3, 2, 2, 2), 选格 [4, 5, 6], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ640 : Fin 3 → Fin 1
s₅₅ₗ640 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 641: 路径 (10, 10, 5, 3, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ641 : Fin 1 → Fin 3 → Trit
A₅₅ₗ641 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ641 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ641 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ641 fzero fzero = refl
orth₅₅ₗ641 fzero (fsuc fzero) = refl
orth₅₅ₗ641 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ641 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ641 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ641 = line-bound≡ B₅₅ A₅₅ₗ641 9 refl

--   叶 642: 路径 (10, 10, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ642 : Fin 1 → Fin 1
s₅₅ₗ642 = (λ { fzero → fzero })

--   叶 643: 路径 (10, 10, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ643 : Fin 2 → Fin 1
s₅₅ₗ643 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 644: 路径 (10, 10, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ644 : Fin 3 → Fin 1
s₅₅ₗ644 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 645: 路径 (10, 10, 6, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ645 : Fin 1 → Fin 3 → Trit
A₅₅ₗ645 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ645 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ645 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ645 fzero fzero = refl
orth₅₅ₗ645 fzero (fsuc fzero) = refl
orth₅₅ₗ645 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ645 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ645 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ645 = line-bound≡ B₅₅ A₅₅ₗ645 9 refl

--   叶 646: 路径 (10, 10, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ646 : Fin 3 → Fin 1
s₅₅ₗ646 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 647: 路径 (10, 10, 6, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ647 : Fin 1 → Fin 3 → Trit
A₅₅ₗ647 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ647 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ647 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ647 fzero fzero = refl
orth₅₅ₗ647 fzero (fsuc fzero) = refl
orth₅₅ₗ647 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ647 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ647 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ647 = line-bound≡ B₅₅ A₅₅ₗ647 9 refl

--   叶 648: 路径 (10, 10, 6, 2, 2), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ648 : Fin 1 → Fin 3 → Trit
A₅₅ₗ648 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ648 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ648 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ648 fzero fzero = refl
orth₅₅ₗ648 fzero (fsuc fzero) = refl
orth₅₅ₗ648 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ648 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ648 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ648 = line-bound≡ B₅₅ A₅₅ₗ648 9 refl

--   叶 649: 路径 (10, 10, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ649 : Fin 3 → Fin 1
s₅₅ₗ649 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 650: 路径 (10, 10, 6, 3, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ650 : Fin 1 → Fin 3 → Trit
A₅₅ₗ650 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ650 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ650 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ650 fzero fzero = refl
orth₅₅ₗ650 fzero (fsuc fzero) = refl
orth₅₅ₗ650 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ650 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ650 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ650 = line-bound≡ B₅₅ A₅₅ₗ650 9 refl

--   叶 651: 路径 (10, 10, 6, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ651 : Fin 3 → Fin 1
s₅₅ₗ651 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 652: 路径 (10, 10, 6, 3, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ652 : Fin 1 → Fin 3 → Trit
A₅₅ₗ652 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ652 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ652 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ652 fzero fzero = refl
orth₅₅ₗ652 fzero (fsuc fzero) = refl
orth₅₅ₗ652 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ652 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ652 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ652 = line-bound≡ B₅₅ A₅₅ₗ652 9 refl

--   叶 653: 路径 (10, 10, 6, 3, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ653 : Fin 1 → Fin 3 → Trit
A₅₅ₗ653 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ653 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ653 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ653 fzero fzero = refl
orth₅₅ₗ653 fzero (fsuc fzero) = refl
orth₅₅ₗ653 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ653 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ653 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ653 = line-bound≡ B₅₅ A₅₅ₗ653 9 refl

--   叶 654: 路径 (10, 10, 6, 3, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ654 : Fin 3 → Fin 1
s₅₅ₗ654 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 655: 路径 (10, 10, 6, 3, 3, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ655 : Fin 1 → Fin 3 → Trit
A₅₅ₗ655 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ655 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ655 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ655 fzero fzero = refl
orth₅₅ₗ655 fzero (fsuc fzero) = refl
orth₅₅ₗ655 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ655 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ655 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ655 = line-bound≡ B₅₅ A₅₅ₗ655 9 refl

--   叶 656: 路径 (10, 10, 6, 3, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ656 : Fin 3 → Fin 1
s₅₅ₗ656 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 657: 路径 (10, 10, 6, 3, 3, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ657 : Fin 1 → Fin 3 → Trit
A₅₅ₗ657 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ657 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ657 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ657 fzero fzero = refl
orth₅₅ₗ657 fzero (fsuc fzero) = refl
orth₅₅ₗ657 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ657 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ657 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ657 = line-bound≡ B₅₅ A₅₅ₗ657 9 refl

--   叶 658: 路径 (10, 10, 6, 3, 3, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ658 : Fin 1 → Fin 3 → Trit
A₅₅ₗ658 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ658 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ658 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ658 fzero fzero = refl
orth₅₅ₗ658 fzero (fsuc fzero) = refl
orth₅₅ₗ658 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ658 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ658 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ658 = line-bound≡ B₅₅ A₅₅ₗ658 9 refl

--   叶 659: 路径 (10, 10, 6, 3, 3, 3), 选格 [3, 4, 5], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ659 : Fin 3 → Fin 1
s₅₅ₗ659 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 660: 路径 (10, 10, 6, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ660 : Fin 1 → Fin 1
s₅₅ₗ660 = (λ { fzero → fzero })

--   叶 661: 路径 (10, 10, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ661 : Fin 3 → Fin 1
s₅₅ₗ661 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 662: 路径 (10, 10, 6, 5, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ662 : Fin 1 → Fin 3 → Trit
A₅₅ₗ662 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ662 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ662 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ662 fzero fzero = refl
orth₅₅ₗ662 fzero (fsuc fzero) = refl
orth₅₅ₗ662 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ662 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ662 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ662 = line-bound≡ B₅₅ A₅₅ₗ662 9 refl

--   叶 663: 路径 (10, 10, 6, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ663 : Fin 3 → Fin 1
s₅₅ₗ663 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 664: 路径 (10, 10, 6, 5, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ664 : Fin 1 → Fin 3 → Trit
A₅₅ₗ664 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ664 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ664 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ664 fzero fzero = refl
orth₅₅ₗ664 fzero (fsuc fzero) = refl
orth₅₅ₗ664 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ664 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ664 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ664 = line-bound≡ B₅₅ A₅₅ₗ664 9 refl

--   叶 665: 路径 (10, 10, 6, 5, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ665 : Fin 1 → Fin 3 → Trit
A₅₅ₗ665 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ665 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ665 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ665 fzero fzero = refl
orth₅₅ₗ665 fzero (fsuc fzero) = refl
orth₅₅ₗ665 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ665 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ665 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ665 = line-bound≡ B₅₅ A₅₅ₗ665 9 refl

--   叶 666: 路径 (10, 10, 6, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ666 : Fin 3 → Fin 1
s₅₅ₗ666 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 667: 路径 (10, 10, 6, 5, 3, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ667 : Fin 1 → Fin 3 → Trit
A₅₅ₗ667 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ667 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ667 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ667 fzero fzero = refl
orth₅₅ₗ667 fzero (fsuc fzero) = refl
orth₅₅ₗ667 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ667 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ667 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ667 = line-bound≡ B₅₅ A₅₅ₗ667 9 refl

--   叶 668: 路径 (10, 10, 6, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ668 : Fin 3 → Fin 1
s₅₅ₗ668 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 669: 路径 (10, 10, 6, 5, 3, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ669 : Fin 1 → Fin 3 → Trit
A₅₅ₗ669 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ669 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ669 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ669 fzero fzero = refl
orth₅₅ₗ669 fzero (fsuc fzero) = refl
orth₅₅ₗ669 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ669 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ669 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ669 = line-bound≡ B₅₅ A₅₅ₗ669 9 refl

--   叶 670: 路径 (10, 10, 6, 5, 3, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ670 : Fin 1 → Fin 3 → Trit
A₅₅ₗ670 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ670 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ670 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ670 fzero fzero = refl
orth₅₅ₗ670 fzero (fsuc fzero) = refl
orth₅₅ₗ670 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ670 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ670 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ670 = line-bound≡ B₅₅ A₅₅ₗ670 9 refl

--   叶 671: 路径 (10, 10, 6, 5, 3, 3), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ671 : Fin 1 → Fin 3 → Trit
A₅₅ₗ671 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ671 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ671 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ671 fzero fzero = refl
orth₅₅ₗ671 fzero (fsuc fzero) = refl
orth₅₅ₗ671 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ671 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ671 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ671 = line-bound≡ B₅₅ A₅₅ₗ671 9 refl

--   叶 672: 路径 (10, 10, 6, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ672 : Fin 1 → Fin 1
s₅₅ₗ672 = (λ { fzero → fzero })

--   叶 673: 路径 (10, 10, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ673 : Fin 2 → Fin 1
s₅₅ₗ673 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 674: 路径 (10, 10, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ674 : Fin 2 → Fin 1
s₅₅ₗ674 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 675: 路径 (10, 10, 7), 选格 [2], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₅₅ₗ675 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₅ₚ7 c k) ⊗ (ω₅₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₅ₗ675 fzero fzero = refl
orth₅₅ₗ675 (fsuc fzero) fzero = refl

--   叶 676: 路径 (10, 10, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ676 : Fin 3 → Fin 1
s₅₅ₗ676 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 677: 路径 (10, 10, 8, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ677 : Fin 1 → Fin 3 → Trit
A₅₅ₗ677 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ677 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ677 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ677 fzero fzero = refl
orth₅₅ₗ677 fzero (fsuc fzero) = refl
orth₅₅ₗ677 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ677 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ677 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ677 = line-bound≡ B₅₅ A₅₅ₗ677 9 refl

--   叶 678: 路径 (10, 10, 8, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ678 : Fin 3 → Fin 1
s₅₅ₗ678 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 679: 路径 (10, 10, 8, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ679 : Fin 1 → Fin 3 → Trit
A₅₅ₗ679 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ679 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ679 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ679 fzero fzero = refl
orth₅₅ₗ679 fzero (fsuc fzero) = refl
orth₅₅ₗ679 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ679 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ679 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ679 = line-bound≡ B₅₅ A₅₅ₗ679 9 refl

--   叶 680: 路径 (10, 10, 8, 2, 2), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ680 : Fin 1 → Fin 3 → Trit
A₅₅ₗ680 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ680 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ680 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ680 fzero fzero = refl
orth₅₅ₗ680 fzero (fsuc fzero) = refl
orth₅₅ₗ680 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ680 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ680 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ680 = line-bound≡ B₅₅ A₅₅ₗ680 9 refl

--   叶 681: 路径 (10, 10, 8, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ681 : Fin 3 → Fin 1
s₅₅ₗ681 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 682: 路径 (10, 10, 8, 3, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ682 : Fin 1 → Fin 3 → Trit
A₅₅ₗ682 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ682 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ682 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ682 fzero fzero = refl
orth₅₅ₗ682 fzero (fsuc fzero) = refl
orth₅₅ₗ682 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ682 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ682 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ682 = line-bound≡ B₅₅ A₅₅ₗ682 9 refl

--   叶 683: 路径 (10, 10, 8, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ683 : Fin 3 → Fin 1
s₅₅ₗ683 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 684: 路径 (10, 10, 8, 3, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ684 : Fin 1 → Fin 3 → Trit
A₅₅ₗ684 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ684 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ684 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ684 fzero fzero = refl
orth₅₅ₗ684 fzero (fsuc fzero) = refl
orth₅₅ₗ684 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ684 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ684 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ684 = line-bound≡ B₅₅ A₅₅ₗ684 9 refl

--   叶 685: 路径 (10, 10, 8, 3, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ685 : Fin 1 → Fin 3 → Trit
A₅₅ₗ685 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ685 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ685 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ685 fzero fzero = refl
orth₅₅ₗ685 fzero (fsuc fzero) = refl
orth₅₅ₗ685 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ685 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ685 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ685 = line-bound≡ B₅₅ A₅₅ₗ685 9 refl

--   叶 686: 路径 (10, 10, 8, 3, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ686 : Fin 3 → Fin 1
s₅₅ₗ686 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 687: 路径 (10, 10, 8, 3, 3, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ687 : Fin 1 → Fin 3 → Trit
A₅₅ₗ687 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ687 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ687 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ687 fzero fzero = refl
orth₅₅ₗ687 fzero (fsuc fzero) = refl
orth₅₅ₗ687 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ687 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ687 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ687 = line-bound≡ B₅₅ A₅₅ₗ687 9 refl

--   叶 688: 路径 (10, 10, 8, 3, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ688 : Fin 3 → Fin 1
s₅₅ₗ688 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 689: 路径 (10, 10, 8, 3, 3, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ689 : Fin 1 → Fin 3 → Trit
A₅₅ₗ689 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ689 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ689 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ689 fzero fzero = refl
orth₅₅ₗ689 fzero (fsuc fzero) = refl
orth₅₅ₗ689 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ689 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ689 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ689 = line-bound≡ B₅₅ A₅₅ₗ689 9 refl

--   叶 690: 路径 (10, 10, 8, 3, 3, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ690 : Fin 1 → Fin 3 → Trit
A₅₅ₗ690 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ690 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ690 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ690 fzero fzero = refl
orth₅₅ₗ690 fzero (fsuc fzero) = refl
orth₅₅ₗ690 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ690 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ690 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ690 = line-bound≡ B₅₅ A₅₅ₗ690 9 refl

--   叶 691: 路径 (10, 10, 8, 3, 3, 3), 选格 [3, 4, 5], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ691 : Fin 3 → Fin 1
s₅₅ₗ691 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 692: 路径 (10, 10, 8, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ692 : Fin 1 → Fin 1
s₅₅ₗ692 = (λ { fzero → fzero })

--   叶 693: 路径 (10, 10, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ693 : Fin 3 → Fin 1
s₅₅ₗ693 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 694: 路径 (10, 10, 8, 5, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ694 : Fin 1 → Fin 3 → Trit
A₅₅ₗ694 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ694 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ694 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ694 fzero fzero = refl
orth₅₅ₗ694 fzero (fsuc fzero) = refl
orth₅₅ₗ694 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ694 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ694 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ694 = line-bound≡ B₅₅ A₅₅ₗ694 9 refl

--   叶 695: 路径 (10, 10, 8, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ695 : Fin 3 → Fin 1
s₅₅ₗ695 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 696: 路径 (10, 10, 8, 5, 2, 1), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ696 : Fin 1 → Fin 3 → Trit
A₅₅ₗ696 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ696 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ696 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ696 fzero fzero = refl
orth₅₅ₗ696 fzero (fsuc fzero) = refl
orth₅₅ₗ696 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ696 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ696 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ696 = line-bound≡ B₅₅ A₅₅ₗ696 9 refl

--   叶 697: 路径 (10, 10, 8, 5, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ697 : Fin 1 → Fin 3 → Trit
A₅₅ₗ697 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ697 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ697 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ697 fzero fzero = refl
orth₅₅ₗ697 fzero (fsuc fzero) = refl
orth₅₅ₗ697 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ697 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ697 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ697 = line-bound≡ B₅₅ A₅₅ₗ697 9 refl

--   叶 698: 路径 (10, 10, 8, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ698 : Fin 3 → Fin 1
s₅₅ₗ698 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 699: 路径 (10, 10, 8, 5, 3, 1), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ699 : Fin 1 → Fin 3 → Trit
A₅₅ₗ699 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ699 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ699 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ699 fzero fzero = refl
orth₅₅ₗ699 fzero (fsuc fzero) = refl
orth₅₅ₗ699 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ699 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ699 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ699 = line-bound≡ B₅₅ A₅₅ₗ699 9 refl

--   叶 700: 路径 (10, 10, 8, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ700 : Fin 3 → Fin 1
s₅₅ₗ700 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 701: 路径 (10, 10, 8, 5, 3, 2, 1), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ701 : Fin 1 → Fin 3 → Trit
A₅₅ₗ701 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ701 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ701 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ701 fzero fzero = refl
orth₅₅ₗ701 fzero (fsuc fzero) = refl
orth₅₅ₗ701 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ701 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ701 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ701 = line-bound≡ B₅₅ A₅₅ₗ701 9 refl

--   叶 702: 路径 (10, 10, 8, 5, 3, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ702 : Fin 1 → Fin 3 → Trit
A₅₅ₗ702 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ702 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ702 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ702 fzero fzero = refl
orth₅₅ₗ702 fzero (fsuc fzero) = refl
orth₅₅ₗ702 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ702 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ702 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ702 = line-bound≡ B₅₅ A₅₅ₗ702 9 refl

--   叶 703: 路径 (10, 10, 8, 5, 3, 3), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ703 : Fin 1 → Fin 3 → Trit
A₅₅ₗ703 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ703 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ703 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ703 fzero fzero = refl
orth₅₅ₗ703 fzero (fsuc fzero) = refl
orth₅₅ₗ703 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ703 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ703 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ703 = line-bound≡ B₅₅ A₅₅ₗ703 9 refl

--   叶 704: 路径 (10, 10, 8, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ704 : Fin 1 → Fin 1
s₅₅ₗ704 = (λ { fzero → fzero })

--   叶 705: 路径 (10, 10, 8, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ705 : Fin 2 → Fin 1
s₅₅ₗ705 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 706: 路径 (10, 10, 8, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ706 : Fin 3 → Fin 1
s₅₅ₗ706 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 707: 路径 (10, 10, 8, 6, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ707 : Fin 1 → Fin 3 → Trit
A₅₅ₗ707 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ707 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ707 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ707 fzero fzero = refl
orth₅₅ₗ707 fzero (fsuc fzero) = refl
orth₅₅ₗ707 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ707 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ707 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ707 = line-bound≡ B₅₅ A₅₅ₗ707 9 refl

--   叶 708: 路径 (10, 10, 8, 6, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ708 : Fin 3 → Fin 1
s₅₅ₗ708 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 709: 路径 (10, 10, 8, 6, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ709 : Fin 1 → Fin 3 → Trit
A₅₅ₗ709 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ709 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ709 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ709 fzero fzero = refl
orth₅₅ₗ709 fzero (fsuc fzero) = refl
orth₅₅ₗ709 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ709 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ709 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ709 = line-bound≡ B₅₅ A₅₅ₗ709 9 refl

--   叶 710: 路径 (10, 10, 8, 6, 2, 2), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ710 : Fin 1 → Fin 3 → Trit
A₅₅ₗ710 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ710 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ710 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ710 fzero fzero = refl
orth₅₅ₗ710 fzero (fsuc fzero) = refl
orth₅₅ₗ710 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ710 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ710 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ710 = line-bound≡ B₅₅ A₅₅ₗ710 9 refl

--   叶 711: 路径 (10, 10, 8, 6, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ711 : Fin 3 → Fin 1
s₅₅ₗ711 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 712: 路径 (10, 10, 8, 6, 3, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ712 : Fin 1 → Fin 3 → Trit
A₅₅ₗ712 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ712 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ712 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ712 fzero fzero = refl
orth₅₅ₗ712 fzero (fsuc fzero) = refl
orth₅₅ₗ712 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ712 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ712 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ712 = line-bound≡ B₅₅ A₅₅ₗ712 9 refl

--   叶 713: 路径 (10, 10, 8, 6, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ713 : Fin 3 → Fin 1
s₅₅ₗ713 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 714: 路径 (10, 10, 8, 6, 3, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ714 : Fin 1 → Fin 3 → Trit
A₅₅ₗ714 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ714 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ714 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ714 fzero fzero = refl
orth₅₅ₗ714 fzero (fsuc fzero) = refl
orth₅₅ₗ714 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ714 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ714 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ714 = line-bound≡ B₅₅ A₅₅ₗ714 9 refl

--   叶 715: 路径 (10, 10, 8, 6, 3, 2, 2), 选格 [3, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ715 : Fin 1 → Fin 3 → Trit
A₅₅ₗ715 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ715 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ715 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ715 fzero fzero = refl
orth₅₅ₗ715 fzero (fsuc fzero) = refl
orth₅₅ₗ715 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ715 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ715 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ715 = line-bound≡ B₅₅ A₅₅ₗ715 9 refl

--   叶 716: 路径 (10, 10, 8, 6, 3, 3), 选格 [0, 1, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₅₅ₗ716 : Fin 1 → Fin 3 → Trit
A₅₅ₗ716 fzero = vec₃ T₂ T₁ T₁
M₅₅ₗ716 : Fin 6 → Fin 6
M₅₅ₗ716 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₅₅ₗ716 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₅₅ₗ716 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc fzero)))
M₅₅ₗ716 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))
M₅₅ₗ716 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₅₅ₗ716 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₅₅ₗ716 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₅₅ₗ716 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (M₅₅ₗ716 q)) k)) ≡ T₀
orth₅₅ₗ716 fzero fzero = refl
orth₅₅ₗ716 fzero (fsuc fzero) = refl
orth₅₅ₗ716 fzero (fsuc (fsuc fzero)) = refl
orth₅₅ₗ716 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₅₅ₗ716 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₅₅ₗ716 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₅₅ₗ716-inj : ∀ q q′ → M₅₅ₗ716 q ≡ M₅₅ₗ716 q′ → q ≡ q′
M₅₅ₗ716-inj fzero fzero refl = refl
M₅₅ₗ716-inj fzero (fsuc fzero) ()
M₅₅ₗ716-inj fzero (fsuc (fsuc fzero)) ()
M₅₅ₗ716-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ716-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ716-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ716-inj (fsuc fzero) fzero ()
M₅₅ₗ716-inj (fsuc fzero) (fsuc fzero) refl = refl
M₅₅ₗ716-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₅₅ₗ716-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ716-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ716-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ716-inj (fsuc (fsuc fzero)) fzero ()
M₅₅ₗ716-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₅₅ₗ716-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₅₅ₗ716-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ716-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ716-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₅₅ₗ716-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₅₅ₗ716-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ716-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₅₅ₗ716 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ716 c k) ⊗ (T₅₅ k y z))) r → 6 ≤ r
hyp₅₅ₗ716 = line-bound≡ B₅₅ A₅₅ₗ716 6 refl

--   叶 717: 路径 (10, 10, 8, 6, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ717 : Fin 1 → Fin 1
s₅₅ₗ717 = (λ { fzero → fzero })

--   叶 718: 路径 (10, 10, 8, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ718 : Fin 3 → Fin 1
s₅₅ₗ718 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 719: 路径 (10, 10, 8, 6, 5, 1), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ719 : Fin 1 → Fin 3 → Trit
A₅₅ₗ719 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ719 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ719 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ719 fzero fzero = refl
orth₅₅ₗ719 fzero (fsuc fzero) = refl
orth₅₅ₗ719 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ719 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ719 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ719 = line-bound≡ B₅₅ A₅₅ₗ719 9 refl

--   叶 720: 路径 (10, 10, 8, 6, 5, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ720 : Fin 3 → Fin 1
s₅₅ₗ720 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 721: 路径 (10, 10, 8, 6, 5, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ721 : Fin 1 → Fin 3 → Trit
A₅₅ₗ721 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ721 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ721 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ721 fzero fzero = refl
orth₅₅ₗ721 fzero (fsuc fzero) = refl
orth₅₅ₗ721 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ721 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ721 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ721 = line-bound≡ B₅₅ A₅₅ₗ721 9 refl

--   叶 722: 路径 (10, 10, 8, 6, 5, 2, 2), 选格 [3, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ722 : Fin 1 → Fin 3 → Trit
A₅₅ₗ722 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ722 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ722 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ722 fzero fzero = refl
orth₅₅ₗ722 fzero (fsuc fzero) = refl
orth₅₅ₗ722 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ722 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ722 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ722 = line-bound≡ B₅₅ A₅₅ₗ722 9 refl

--   叶 723: 路径 (10, 10, 8, 6, 5, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ723 : Fin 3 → Fin 1
s₅₅ₗ723 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 724: 路径 (10, 10, 8, 6, 5, 3, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ724 : Fin 1 → Fin 3 → Trit
A₅₅ₗ724 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ724 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ724 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ724 fzero fzero = refl
orth₅₅ₗ724 fzero (fsuc fzero) = refl
orth₅₅ₗ724 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ724 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ724 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ724 = line-bound≡ B₅₅ A₅₅ₗ724 9 refl

--   叶 725: 路径 (10, 10, 8, 6, 5, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ725 : Fin 3 → Fin 1
s₅₅ₗ725 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 726: 路径 (10, 10, 8, 6, 5, 3, 2, 1), 选格 [0, 1, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ726 : Fin 1 → Fin 3 → Trit
A₅₅ₗ726 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ726 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ726 c k) ⊗ (ω₅₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ726 fzero fzero = refl
orth₅₅ₗ726 fzero (fsuc fzero) = refl
orth₅₅ₗ726 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ726 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ726 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ726 = line-bound≡ B₅₅ A₅₅ₗ726 9 refl

--   叶 727: 路径 (10, 10, 8, 6, 5, 3, 2, 2), 选格 [3, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ727 : Fin 1 → Fin 3 → Trit
A₅₅ₗ727 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ727 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ727 c k) ⊗ (ω₅₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ727 fzero fzero = refl
orth₅₅ₗ727 fzero (fsuc fzero) = refl
orth₅₅ₗ727 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ727 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ727 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ727 = line-bound≡ B₅₅ A₅₅ₗ727 9 refl

--   叶 728: 路径 (10, 10, 8, 6, 5, 3, 3), 选格 [4, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ728 : Fin 1 → Fin 3 → Trit
A₅₅ₗ728 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ728 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ728 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ728 fzero fzero = refl
orth₅₅ₗ728 fzero (fsuc fzero) = refl
orth₅₅ₗ728 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ728 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ728 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ728 = line-bound≡ B₅₅ A₅₅ₗ728 9 refl

--   叶 729: 路径 (10, 10, 8, 6, 5, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ729 : Fin 1 → Fin 1
s₅₅ₗ729 = (λ { fzero → fzero })

--   叶 730: 路径 (10, 10, 8, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ730 : Fin 2 → Fin 1
s₅₅ₗ730 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 731: 路径 (10, 10, 8, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ731 : Fin 2 → Fin 1
s₅₅ₗ731 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 732: 路径 (10, 10, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₅₅ₗ732 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₅ₚ7 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₅ₗ732 fzero fzero = refl
orth₅₅ₗ732 (fsuc fzero) fzero = refl

--   叶 733: 路径 (10, 10, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ733 : Fin 2 → Fin 1
s₅₅ₗ733 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 734: 路径 (10, 10, 9, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ734 : Fin 3 → Fin 1
s₅₅ₗ734 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 735: 路径 (10, 10, 9, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ735 : Fin 1 → Fin 3 → Trit
A₅₅ₗ735 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ735 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ735 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ735 fzero fzero = refl
orth₅₅ₗ735 fzero (fsuc fzero) = refl
orth₅₅ₗ735 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ735 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ735 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ735 = line-bound≡ B₅₅ A₅₅ₗ735 9 refl

--   叶 736: 路径 (10, 10, 9, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ736 : Fin 3 → Fin 1
s₅₅ₗ736 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 737: 路径 (10, 10, 9, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ737 : Fin 1 → Fin 3 → Trit
A₅₅ₗ737 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ737 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ737 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ737 fzero fzero = refl
orth₅₅ₗ737 fzero (fsuc fzero) = refl
orth₅₅ₗ737 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ737 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ737 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ737 = line-bound≡ B₅₅ A₅₅ₗ737 9 refl

--   叶 738: 路径 (10, 10, 9, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ738 : Fin 3 → Fin 1
s₅₅ₗ738 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 739: 路径 (10, 10, 9, 2, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ739 : Fin 1 → Fin 3 → Trit
A₅₅ₗ739 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ739 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ739 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ739 fzero fzero = refl
orth₅₅ₗ739 fzero (fsuc fzero) = refl
orth₅₅ₗ739 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ739 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ739 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ739 = line-bound≡ B₅₅ A₅₅ₗ739 9 refl

--   叶 740: 路径 (10, 10, 9, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ740 : Fin 3 → Fin 1
s₅₅ₗ740 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 741: 路径 (10, 10, 9, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ741 : Fin 3 → Fin 1
s₅₅ₗ741 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 742: 路径 (10, 10, 9, 3, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ742 : Fin 1 → Fin 3 → Trit
A₅₅ₗ742 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ742 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ742 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ742 fzero fzero = refl
orth₅₅ₗ742 fzero (fsuc fzero) = refl
orth₅₅ₗ742 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ742 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ742 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ742 = line-bound≡ B₅₅ A₅₅ₗ742 9 refl

--   叶 743: 路径 (10, 10, 9, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ743 : Fin 3 → Fin 1
s₅₅ₗ743 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 744: 路径 (10, 10, 9, 3, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ744 : Fin 1 → Fin 3 → Trit
A₅₅ₗ744 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ744 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ744 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ744 fzero fzero = refl
orth₅₅ₗ744 fzero (fsuc fzero) = refl
orth₅₅ₗ744 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ744 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ744 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ744 = line-bound≡ B₅₅ A₅₅ₗ744 9 refl

--   叶 745: 路径 (10, 10, 9, 3, 2, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ745 : Fin 3 → Fin 1
s₅₅ₗ745 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 746: 路径 (10, 10, 9, 3, 2, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ746 : Fin 1 → Fin 3 → Trit
A₅₅ₗ746 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ746 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ746 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ746 fzero fzero = refl
orth₅₅ₗ746 fzero (fsuc fzero) = refl
orth₅₅ₗ746 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ746 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ746 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ746 = line-bound≡ B₅₅ A₅₅ₗ746 9 refl

--   叶 747: 路径 (10, 10, 9, 3, 2, 2, 2), 选格 [4, 5, 6], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ747 : Fin 3 → Fin 1
s₅₅ₗ747 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 748: 路径 (10, 10, 9, 3, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ748 : Fin 1 → Fin 3 → Trit
A₅₅ₗ748 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ748 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ748 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ748 fzero fzero = refl
orth₅₅ₗ748 fzero (fsuc fzero) = refl
orth₅₅ₗ748 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ748 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ748 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ748 = line-bound≡ B₅₅ A₅₅ₗ748 9 refl

--   叶 749: 路径 (10, 10, 9, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ749 : Fin 1 → Fin 1
s₅₅ₗ749 = (λ { fzero → fzero })

--   叶 750: 路径 (10, 10, 9, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ750 : Fin 3 → Fin 1
s₅₅ₗ750 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 751: 路径 (10, 10, 9, 5, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ751 : Fin 1 → Fin 3 → Trit
A₅₅ₗ751 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ751 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ751 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ751 fzero fzero = refl
orth₅₅ₗ751 fzero (fsuc fzero) = refl
orth₅₅ₗ751 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ751 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ751 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ751 = line-bound≡ B₅₅ A₅₅ₗ751 9 refl

--   叶 752: 路径 (10, 10, 9, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ752 : Fin 3 → Fin 1
s₅₅ₗ752 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 753: 路径 (10, 10, 9, 5, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ753 : Fin 1 → Fin 3 → Trit
A₅₅ₗ753 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ753 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ753 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ753 fzero fzero = refl
orth₅₅ₗ753 fzero (fsuc fzero) = refl
orth₅₅ₗ753 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ753 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ753 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ753 = line-bound≡ B₅₅ A₅₅ₗ753 9 refl

--   叶 754: 路径 (10, 10, 9, 5, 2, 2), 选格 [0, 1, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₅₅ₗ754 : Fin 1 → Fin 3 → Trit
A₅₅ₗ754 fzero = vec₃ T₂ T₂ T₁
M₅₅ₗ754 : Fin 6 → Fin 6
M₅₅ₗ754 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₅₅ₗ754 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₅₅ₗ754 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc fzero)))
M₅₅ₗ754 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))
M₅₅ₗ754 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₅₅ₗ754 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₅₅ₗ754 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₅₅ₗ754 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (M₅₅ₗ754 q)) k)) ≡ T₀
orth₅₅ₗ754 fzero fzero = refl
orth₅₅ₗ754 fzero (fsuc fzero) = refl
orth₅₅ₗ754 fzero (fsuc (fsuc fzero)) = refl
orth₅₅ₗ754 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₅₅ₗ754 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₅₅ₗ754 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₅₅ₗ754-inj : ∀ q q′ → M₅₅ₗ754 q ≡ M₅₅ₗ754 q′ → q ≡ q′
M₅₅ₗ754-inj fzero fzero refl = refl
M₅₅ₗ754-inj fzero (fsuc fzero) ()
M₅₅ₗ754-inj fzero (fsuc (fsuc fzero)) ()
M₅₅ₗ754-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ754-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ754-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ754-inj (fsuc fzero) fzero ()
M₅₅ₗ754-inj (fsuc fzero) (fsuc fzero) refl = refl
M₅₅ₗ754-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₅₅ₗ754-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ754-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ754-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ754-inj (fsuc (fsuc fzero)) fzero ()
M₅₅ₗ754-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₅₅ₗ754-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₅₅ₗ754-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ754-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ754-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₅₅ₗ754-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₅₅ₗ754-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ754-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₅₅ₗ754 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ754 c k) ⊗ (T₅₅ k y z))) r → 6 ≤ r
hyp₅₅ₗ754 = line-bound≡ B₅₅ A₅₅ₗ754 6 refl

--   叶 755: 路径 (10, 10, 9, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ755 : Fin 3 → Fin 1
s₅₅ₗ755 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 756: 路径 (10, 10, 9, 5, 3, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ756 : Fin 1 → Fin 3 → Trit
A₅₅ₗ756 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ756 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ756 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ756 fzero fzero = refl
orth₅₅ₗ756 fzero (fsuc fzero) = refl
orth₅₅ₗ756 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ756 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ756 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ756 = line-bound≡ B₅₅ A₅₅ₗ756 9 refl

--   叶 757: 路径 (10, 10, 9, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ757 : Fin 3 → Fin 1
s₅₅ₗ757 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 758: 路径 (10, 10, 9, 5, 3, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ758 : Fin 1 → Fin 3 → Trit
A₅₅ₗ758 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ758 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ758 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ758 fzero fzero = refl
orth₅₅ₗ758 fzero (fsuc fzero) = refl
orth₅₅ₗ758 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ758 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ758 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ758 = line-bound≡ B₅₅ A₅₅ₗ758 9 refl

--   叶 759: 路径 (10, 10, 9, 5, 3, 2, 2), 选格 [0, 1, 2, 3, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₅₅ₗ759 : Fin 1 → Fin 3 → Trit
A₅₅ₗ759 fzero = vec₃ T₂ T₂ T₁
M₅₅ₗ759 : Fin 6 → Fin 7
M₅₅ₗ759 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₅₅ₗ759 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₅₅ₗ759 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₅₅ₗ759 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc fzero)))
M₅₅ₗ759 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₅₅ₗ759 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₅₅ₗ759 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₅₅ₗ759 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (M₅₅ₗ759 q)) k)) ≡ T₀
orth₅₅ₗ759 fzero fzero = refl
orth₅₅ₗ759 fzero (fsuc fzero) = refl
orth₅₅ₗ759 fzero (fsuc (fsuc fzero)) = refl
orth₅₅ₗ759 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₅₅ₗ759 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₅₅ₗ759 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₅₅ₗ759-inj : ∀ q q′ → M₅₅ₗ759 q ≡ M₅₅ₗ759 q′ → q ≡ q′
M₅₅ₗ759-inj fzero fzero refl = refl
M₅₅ₗ759-inj fzero (fsuc fzero) ()
M₅₅ₗ759-inj fzero (fsuc (fsuc fzero)) ()
M₅₅ₗ759-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ759-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ759-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ759-inj (fsuc fzero) fzero ()
M₅₅ₗ759-inj (fsuc fzero) (fsuc fzero) refl = refl
M₅₅ₗ759-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₅₅ₗ759-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ759-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ759-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ759-inj (fsuc (fsuc fzero)) fzero ()
M₅₅ₗ759-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₅₅ₗ759-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₅₅ₗ759-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ759-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ759-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₅₅ₗ759-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₅₅ₗ759-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₅₅ₗ759-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₅₅ₗ759 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ759 c k) ⊗ (T₅₅ k y z))) r → 6 ≤ r
hyp₅₅ₗ759 = line-bound≡ B₅₅ A₅₅ₗ759 6 refl

--   叶 760: 路径 (10, 10, 9, 5, 3, 3), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ760 : Fin 1 → Fin 3 → Trit
A₅₅ₗ760 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ760 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ760 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ760 fzero fzero = refl
orth₅₅ₗ760 fzero (fsuc fzero) = refl
orth₅₅ₗ760 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ760 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ760 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ760 = line-bound≡ B₅₅ A₅₅ₗ760 9 refl

--   叶 761: 路径 (10, 10, 9, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ761 : Fin 1 → Fin 1
s₅₅ₗ761 = (λ { fzero → fzero })

--   叶 762: 路径 (10, 10, 9, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ762 : Fin 2 → Fin 1
s₅₅ₗ762 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 763: 路径 (10, 10, 9, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ763 : Fin 3 → Fin 1
s₅₅ₗ763 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 764: 路径 (10, 10, 9, 6, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ764 : Fin 1 → Fin 3 → Trit
A₅₅ₗ764 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ764 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ764 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ764 fzero fzero = refl
orth₅₅ₗ764 fzero (fsuc fzero) = refl
orth₅₅ₗ764 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ764 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ764 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ764 = line-bound≡ B₅₅ A₅₅ₗ764 9 refl

--   叶 765: 路径 (10, 10, 9, 6, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ765 : Fin 3 → Fin 1
s₅₅ₗ765 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 766: 路径 (10, 10, 9, 6, 2, 1), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ766 : Fin 1 → Fin 3 → Trit
A₅₅ₗ766 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ766 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ766 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ766 fzero fzero = refl
orth₅₅ₗ766 fzero (fsuc fzero) = refl
orth₅₅ₗ766 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ766 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ766 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ766 = line-bound≡ B₅₅ A₅₅ₗ766 9 refl

--   叶 767: 路径 (10, 10, 9, 6, 2, 2), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ767 : Fin 1 → Fin 3 → Trit
A₅₅ₗ767 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ767 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ767 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ767 fzero fzero = refl
orth₅₅ₗ767 fzero (fsuc fzero) = refl
orth₅₅ₗ767 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ767 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ767 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ767 = line-bound≡ B₅₅ A₅₅ₗ767 9 refl

--   叶 768: 路径 (10, 10, 9, 6, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ768 : Fin 3 → Fin 1
s₅₅ₗ768 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 769: 路径 (10, 10, 9, 6, 3, 1), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ769 : Fin 1 → Fin 3 → Trit
A₅₅ₗ769 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ769 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ769 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ769 fzero fzero = refl
orth₅₅ₗ769 fzero (fsuc fzero) = refl
orth₅₅ₗ769 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ769 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ769 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ769 = line-bound≡ B₅₅ A₅₅ₗ769 9 refl

--   叶 770: 路径 (10, 10, 9, 6, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ770 : Fin 3 → Fin 1
s₅₅ₗ770 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 771: 路径 (10, 10, 9, 6, 3, 2, 1), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ771 : Fin 1 → Fin 3 → Trit
A₅₅ₗ771 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ771 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ771 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ771 fzero fzero = refl
orth₅₅ₗ771 fzero (fsuc fzero) = refl
orth₅₅ₗ771 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ771 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ771 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ771 = line-bound≡ B₅₅ A₅₅ₗ771 9 refl

--   叶 772: 路径 (10, 10, 9, 6, 3, 2, 2), 选格 [3, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ772 : Fin 1 → Fin 3 → Trit
A₅₅ₗ772 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ772 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ772 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ772 fzero fzero = refl
orth₅₅ₗ772 fzero (fsuc fzero) = refl
orth₅₅ₗ772 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ772 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ772 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ772 = line-bound≡ B₅₅ A₅₅ₗ772 9 refl

--   叶 773: 路径 (10, 10, 9, 6, 3, 3), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ773 : Fin 1 → Fin 3 → Trit
A₅₅ₗ773 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ773 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ773 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ773 fzero fzero = refl
orth₅₅ₗ773 fzero (fsuc fzero) = refl
orth₅₅ₗ773 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ773 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ773 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ773 = line-bound≡ B₅₅ A₅₅ₗ773 9 refl

--   叶 774: 路径 (10, 10, 9, 6, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ774 : Fin 1 → Fin 1
s₅₅ₗ774 = (λ { fzero → fzero })

--   叶 775: 路径 (10, 10, 9, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ775 : Fin 3 → Fin 1
s₅₅ₗ775 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 776: 路径 (10, 10, 9, 6, 5, 1), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ776 : Fin 1 → Fin 3 → Trit
A₅₅ₗ776 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ776 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ776 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ776 fzero fzero = refl
orth₅₅ₗ776 fzero (fsuc fzero) = refl
orth₅₅ₗ776 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ776 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ776 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ776 = line-bound≡ B₅₅ A₅₅ₗ776 9 refl

--   叶 777: 路径 (10, 10, 9, 6, 5, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ777 : Fin 3 → Fin 1
s₅₅ₗ777 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 778: 路径 (10, 10, 9, 6, 5, 2, 1), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ778 : Fin 1 → Fin 3 → Trit
A₅₅ₗ778 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ778 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ778 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ778 fzero fzero = refl
orth₅₅ₗ778 fzero (fsuc fzero) = refl
orth₅₅ₗ778 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ778 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ778 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ778 = line-bound≡ B₅₅ A₅₅ₗ778 9 refl

--   叶 779: 路径 (10, 10, 9, 6, 5, 2, 2), 选格 [3, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ779 : Fin 1 → Fin 3 → Trit
A₅₅ₗ779 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ779 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ779 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ779 fzero fzero = refl
orth₅₅ₗ779 fzero (fsuc fzero) = refl
orth₅₅ₗ779 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ779 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ779 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ779 = line-bound≡ B₅₅ A₅₅ₗ779 9 refl

--   叶 780: 路径 (10, 10, 9, 6, 5, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ780 : Fin 3 → Fin 1
s₅₅ₗ780 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 781: 路径 (10, 10, 9, 6, 5, 3, 1), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ781 : Fin 1 → Fin 3 → Trit
A₅₅ₗ781 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ781 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ781 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ781 fzero fzero = refl
orth₅₅ₗ781 fzero (fsuc fzero) = refl
orth₅₅ₗ781 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ781 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ781 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ781 = line-bound≡ B₅₅ A₅₅ₗ781 9 refl

--   叶 782: 路径 (10, 10, 9, 6, 5, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ782 : Fin 3 → Fin 1
s₅₅ₗ782 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 783: 路径 (10, 10, 9, 6, 5, 3, 2, 1), 选格 [2, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ783 : Fin 1 → Fin 3 → Trit
A₅₅ₗ783 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ783 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ783 c k) ⊗ (ω₅₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ783 fzero fzero = refl
orth₅₅ₗ783 fzero (fsuc fzero) = refl
orth₅₅ₗ783 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ783 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ783 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ783 = line-bound≡ B₅₅ A₅₅ₗ783 9 refl

--   叶 784: 路径 (10, 10, 9, 6, 5, 3, 2, 2), 选格 [3, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ784 : Fin 1 → Fin 3 → Trit
A₅₅ₗ784 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ784 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ784 c k) ⊗ (ω₅₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ784 fzero fzero = refl
orth₅₅ₗ784 fzero (fsuc fzero) = refl
orth₅₅ₗ784 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ784 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ784 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ784 = line-bound≡ B₅₅ A₅₅ₗ784 9 refl

--   叶 785: 路径 (10, 10, 9, 6, 5, 3, 3), 选格 [4, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ785 : Fin 1 → Fin 3 → Trit
A₅₅ₗ785 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ785 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ785 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ785 fzero fzero = refl
orth₅₅ₗ785 fzero (fsuc fzero) = refl
orth₅₅ₗ785 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ785 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ785 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ785 = line-bound≡ B₅₅ A₅₅ₗ785 9 refl

--   叶 786: 路径 (10, 10, 9, 6, 5, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ786 : Fin 1 → Fin 1
s₅₅ₗ786 = (λ { fzero → fzero })

--   叶 787: 路径 (10, 10, 9, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ787 : Fin 2 → Fin 1
s₅₅ₗ787 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 788: 路径 (10, 10, 9, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ788 : Fin 2 → Fin 1
s₅₅ₗ788 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 789: 路径 (10, 10, 9, 7), 选格 [3], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₅₅ₗ789 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₅ₚ7 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₅ₗ789 fzero fzero = refl
orth₅₅ₗ789 (fsuc fzero) fzero = refl

--   叶 790: 路径 (10, 10, 9, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ790 : Fin 3 → Fin 1
s₅₅ₗ790 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 791: 路径 (10, 10, 9, 8, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ791 : Fin 1 → Fin 3 → Trit
A₅₅ₗ791 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ791 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ791 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₅₅ₗ791 fzero fzero = refl
orth₅₅ₗ791 fzero (fsuc fzero) = refl
orth₅₅ₗ791 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ791 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ791 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ791 = line-bound≡ B₅₅ A₅₅ₗ791 9 refl

--   叶 792: 路径 (10, 10, 9, 8, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ792 : Fin 3 → Fin 1
s₅₅ₗ792 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 793: 路径 (10, 10, 9, 8, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ793 : Fin 1 → Fin 3 → Trit
A₅₅ₗ793 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ793 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ793 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ793 fzero fzero = refl
orth₅₅ₗ793 fzero (fsuc fzero) = refl
orth₅₅ₗ793 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ793 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ793 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ793 = line-bound≡ B₅₅ A₅₅ₗ793 9 refl

--   叶 794: 路径 (10, 10, 9, 8, 2, 2), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ794 : Fin 1 → Fin 3 → Trit
A₅₅ₗ794 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ794 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ794 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ794 fzero fzero = refl
orth₅₅ₗ794 fzero (fsuc fzero) = refl
orth₅₅ₗ794 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ794 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ794 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ794 = line-bound≡ B₅₅ A₅₅ₗ794 9 refl

--   叶 795: 路径 (10, 10, 9, 8, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ795 : Fin 3 → Fin 1
s₅₅ₗ795 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 796: 路径 (10, 10, 9, 8, 3, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ796 : Fin 1 → Fin 3 → Trit
A₅₅ₗ796 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ796 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ796 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ796 fzero fzero = refl
orth₅₅ₗ796 fzero (fsuc fzero) = refl
orth₅₅ₗ796 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ796 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ796 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ796 = line-bound≡ B₅₅ A₅₅ₗ796 9 refl

--   叶 797: 路径 (10, 10, 9, 8, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ797 : Fin 3 → Fin 1
s₅₅ₗ797 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 798: 路径 (10, 10, 9, 8, 3, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ798 : Fin 1 → Fin 3 → Trit
A₅₅ₗ798 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ798 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ798 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ798 fzero fzero = refl
orth₅₅ₗ798 fzero (fsuc fzero) = refl
orth₅₅ₗ798 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ798 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ798 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ798 = line-bound≡ B₅₅ A₅₅ₗ798 9 refl

--   叶 799: 路径 (10, 10, 9, 8, 3, 2, 2), 选格 [3, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ799 : Fin 1 → Fin 3 → Trit
A₅₅ₗ799 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ799 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ799 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ799 fzero fzero = refl
orth₅₅ₗ799 fzero (fsuc fzero) = refl
orth₅₅ₗ799 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ799 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ799 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ799 = line-bound≡ B₅₅ A₅₅ₗ799 9 refl

--   叶 800: 路径 (10, 10, 9, 8, 3, 3), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ800 : Fin 1 → Fin 3 → Trit
A₅₅ₗ800 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ800 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ800 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ800 fzero fzero = refl
orth₅₅ₗ800 fzero (fsuc fzero) = refl
orth₅₅ₗ800 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ800 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ800 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ800 = line-bound≡ B₅₅ A₅₅ₗ800 9 refl

--   叶 801: 路径 (10, 10, 9, 8, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ801 : Fin 1 → Fin 1
s₅₅ₗ801 = (λ { fzero → fzero })

--   叶 802: 路径 (10, 10, 9, 8, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ802 : Fin 3 → Fin 1
s₅₅ₗ802 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 803: 路径 (10, 10, 9, 8, 5, 1), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ803 : Fin 1 → Fin 3 → Trit
A₅₅ₗ803 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ803 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ803 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ803 fzero fzero = refl
orth₅₅ₗ803 fzero (fsuc fzero) = refl
orth₅₅ₗ803 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ803 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ803 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ803 = line-bound≡ B₅₅ A₅₅ₗ803 9 refl

--   叶 804: 路径 (10, 10, 9, 8, 5, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ804 : Fin 3 → Fin 1
s₅₅ₗ804 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 805: 路径 (10, 10, 9, 8, 5, 2, 1), 选格 [3, 4, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ805 : Fin 1 → Fin 3 → Trit
A₅₅ₗ805 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ805 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ805 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ805 fzero fzero = refl
orth₅₅ₗ805 fzero (fsuc fzero) = refl
orth₅₅ₗ805 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ805 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ805 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ805 = line-bound≡ B₅₅ A₅₅ₗ805 9 refl

--   叶 806: 路径 (10, 10, 9, 8, 5, 2, 2), 选格 [3, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ806 : Fin 1 → Fin 3 → Trit
A₅₅ₗ806 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ806 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ806 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ806 fzero fzero = refl
orth₅₅ₗ806 fzero (fsuc fzero) = refl
orth₅₅ₗ806 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ806 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ806 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ806 = line-bound≡ B₅₅ A₅₅ₗ806 9 refl

--   叶 807: 路径 (10, 10, 9, 8, 5, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ807 : Fin 3 → Fin 1
s₅₅ₗ807 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 808: 路径 (10, 10, 9, 8, 5, 3, 1), 选格 [3, 4, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ808 : Fin 1 → Fin 3 → Trit
A₅₅ₗ808 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ808 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ808 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₅₅ₗ808 fzero fzero = refl
orth₅₅ₗ808 fzero (fsuc fzero) = refl
orth₅₅ₗ808 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ808 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ808 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ808 = line-bound≡ B₅₅ A₅₅ₗ808 9 refl

--   叶 809: 路径 (10, 10, 9, 8, 5, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ809 : Fin 3 → Fin 1
s₅₅ₗ809 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 810: 路径 (10, 10, 9, 8, 5, 3, 2, 1), 选格 [0, 1, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ810 : Fin 1 → Fin 3 → Trit
A₅₅ₗ810 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ810 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ810 c k) ⊗ (ω₅₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ810 fzero fzero = refl
orth₅₅ₗ810 fzero (fsuc fzero) = refl
orth₅₅ₗ810 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ810 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ810 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ810 = line-bound≡ B₅₅ A₅₅ₗ810 9 refl

--   叶 811: 路径 (10, 10, 9, 8, 5, 3, 2, 2), 选格 [3, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ811 : Fin 1 → Fin 3 → Trit
A₅₅ₗ811 fzero = vec₃ T₀ T₂ T₁
orth₅₅ₗ811 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ811 c k) ⊗ (ω₅₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ811 fzero fzero = refl
orth₅₅ₗ811 fzero (fsuc fzero) = refl
orth₅₅ₗ811 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ811 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ811 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ811 = line-bound≡ B₅₅ A₅₅ₗ811 9 refl

--   叶 812: 路径 (10, 10, 9, 8, 5, 3, 3), 选格 [4, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ812 : Fin 1 → Fin 3 → Trit
A₅₅ₗ812 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ812 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ812 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ812 fzero fzero = refl
orth₅₅ₗ812 fzero (fsuc fzero) = refl
orth₅₅ₗ812 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ812 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ812 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ812 = line-bound≡ B₅₅ A₅₅ₗ812 9 refl

--   叶 813: 路径 (10, 10, 9, 8, 5, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ813 : Fin 1 → Fin 1
s₅₅ₗ813 = (λ { fzero → fzero })

--   叶 814: 路径 (10, 10, 9, 8, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ814 : Fin 2 → Fin 1
s₅₅ₗ814 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 815: 路径 (10, 10, 9, 8, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ815 : Fin 3 → Fin 1
s₅₅ₗ815 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 816: 路径 (10, 10, 9, 8, 6, 1), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ816 : Fin 1 → Fin 3 → Trit
A₅₅ₗ816 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ816 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ816 c k) ⊗ (ω₅₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ816 fzero fzero = refl
orth₅₅ₗ816 fzero (fsuc fzero) = refl
orth₅₅ₗ816 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ816 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ816 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ816 = line-bound≡ B₅₅ A₅₅ₗ816 9 refl

--   叶 817: 路径 (10, 10, 9, 8, 6, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ817 : Fin 3 → Fin 1
s₅₅ₗ817 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 818: 路径 (10, 10, 9, 8, 6, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ818 : Fin 1 → Fin 3 → Trit
A₅₅ₗ818 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ818 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ818 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ818 fzero fzero = refl
orth₅₅ₗ818 fzero (fsuc fzero) = refl
orth₅₅ₗ818 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ818 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ818 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ818 = line-bound≡ B₅₅ A₅₅ₗ818 9 refl

--   叶 819: 路径 (10, 10, 9, 8, 6, 2, 2), 选格 [4, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ819 : Fin 1 → Fin 3 → Trit
A₅₅ₗ819 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ819 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ819 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ819 fzero fzero = refl
orth₅₅ₗ819 fzero (fsuc fzero) = refl
orth₅₅ₗ819 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ819 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ819 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ819 = line-bound≡ B₅₅ A₅₅ₗ819 9 refl

--   叶 820: 路径 (10, 10, 9, 8, 6, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ820 : Fin 3 → Fin 1
s₅₅ₗ820 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 821: 路径 (10, 10, 9, 8, 6, 3, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ821 : Fin 1 → Fin 3 → Trit
A₅₅ₗ821 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ821 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ821 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ821 fzero fzero = refl
orth₅₅ₗ821 fzero (fsuc fzero) = refl
orth₅₅ₗ821 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ821 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ821 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ821 = line-bound≡ B₅₅ A₅₅ₗ821 9 refl

--   叶 822: 路径 (10, 10, 9, 8, 6, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ822 : Fin 3 → Fin 1
s₅₅ₗ822 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 823: 路径 (10, 10, 9, 8, 6, 3, 2, 1), 选格 [0, 1, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ823 : Fin 1 → Fin 3 → Trit
A₅₅ₗ823 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ823 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ823 c k) ⊗ (ω₅₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ823 fzero fzero = refl
orth₅₅ₗ823 fzero (fsuc fzero) = refl
orth₅₅ₗ823 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ823 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ823 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ823 = line-bound≡ B₅₅ A₅₅ₗ823 9 refl

--   叶 824: 路径 (10, 10, 9, 8, 6, 3, 2, 2), 选格 [4, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ824 : Fin 1 → Fin 3 → Trit
A₅₅ₗ824 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ824 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ824 c k) ⊗ (ω₅₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ824 fzero fzero = refl
orth₅₅ₗ824 fzero (fsuc fzero) = refl
orth₅₅ₗ824 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ824 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ824 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ824 = line-bound≡ B₅₅ A₅₅ₗ824 9 refl

--   叶 825: 路径 (10, 10, 9, 8, 6, 3, 3), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ825 : Fin 1 → Fin 3 → Trit
A₅₅ₗ825 fzero = vec₃ T₀ T₁ T₁
orth₅₅ₗ825 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ825 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ825 fzero fzero = refl
orth₅₅ₗ825 fzero (fsuc fzero) = refl
orth₅₅ₗ825 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ825 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ825 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ825 = line-bound≡ B₅₅ A₅₅ₗ825 9 refl

--   叶 826: 路径 (10, 10, 9, 8, 6, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ826 : Fin 1 → Fin 1
s₅₅ₗ826 = (λ { fzero → fzero })

--   叶 827: 路径 (10, 10, 9, 8, 6, 5, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ827 : Fin 3 → Fin 1
s₅₅ₗ827 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 828: 路径 (10, 10, 9, 8, 6, 5, 1), 选格 [3, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ828 : Fin 1 → Fin 3 → Trit
A₅₅ₗ828 fzero = vec₃ T₁ T₁ T₀
orth₅₅ₗ828 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ828 c k) ⊗ (ω₅₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ828 fzero fzero = refl
orth₅₅ₗ828 fzero (fsuc fzero) = refl
orth₅₅ₗ828 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ828 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ828 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ828 = line-bound≡ B₅₅ A₅₅ₗ828 9 refl

--   叶 829: 路径 (10, 10, 9, 8, 6, 5, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ829 : Fin 3 → Fin 1
s₅₅ₗ829 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 830: 路径 (10, 10, 9, 8, 6, 5, 2, 1), 选格 [0, 1, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ830 : Fin 1 → Fin 3 → Trit
A₅₅ₗ830 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ830 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ830 c k) ⊗ (ω₅₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ830 fzero fzero = refl
orth₅₅ₗ830 fzero (fsuc fzero) = refl
orth₅₅ₗ830 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ830 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ830 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ830 = line-bound≡ B₅₅ A₅₅ₗ830 9 refl

--   叶 831: 路径 (10, 10, 9, 8, 6, 5, 2, 2), 选格 [4, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ831 : Fin 1 → Fin 3 → Trit
A₅₅ₗ831 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ831 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ831 c k) ⊗ (ω₅₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ831 fzero fzero = refl
orth₅₅ₗ831 fzero (fsuc fzero) = refl
orth₅₅ₗ831 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ831 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ831 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ831 = line-bound≡ B₅₅ A₅₅ₗ831 9 refl

--   叶 832: 路径 (10, 10, 9, 8, 6, 5, 3, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ832 : Fin 3 → Fin 1
s₅₅ₗ832 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 833: 路径 (10, 10, 9, 8, 6, 5, 3, 1), 选格 [0, 1, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ833 : Fin 1 → Fin 3 → Trit
A₅₅ₗ833 fzero = vec₃ T₀ T₁ T₀
orth₅₅ₗ833 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ833 c k) ⊗ (ω₅₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero q)) k)) ≡ T₀
orth₅₅ₗ833 fzero fzero = refl
orth₅₅ₗ833 fzero (fsuc fzero) = refl
orth₅₅ₗ833 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ833 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ833 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ833 = line-bound≡ B₅₅ A₅₅ₗ833 9 refl

--   叶 834: 路径 (10, 10, 9, 8, 6, 5, 3, 2, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₅ₗ834 : Fin 3 → Fin 1
s₅₅ₗ834 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 835: 路径 (10, 10, 9, 8, 6, 5, 3, 2, 1), 选格 [2, 4, 8], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ835 : Fin 1 → Fin 3 → Trit
A₅₅ₗ835 fzero = vec₃ T₂ T₁ T₀
orth₅₅ₗ835 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ835 c k) ⊗ (ω₅₅ (path-nth (((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₅₅ₗ835 fzero fzero = refl
orth₅₅ₗ835 fzero (fsuc fzero) = refl
orth₅₅ₗ835 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ835 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ835 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ835 = line-bound≡ B₅₅ A₅₅ₗ835 9 refl

--   叶 836: 路径 (10, 10, 9, 8, 6, 5, 3, 2, 2), 选格 [4, 7, 8], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ836 : Fin 1 → Fin 3 → Trit
A₅₅ₗ836 fzero = vec₃ T₁ T₂ T₁
orth₅₅ₗ836 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ836 c k) ⊗ (ω₅₅ (path-nth (((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ836 fzero fzero = refl
orth₅₅ₗ836 fzero (fsuc fzero) = refl
orth₅₅ₗ836 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ836 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ836 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ836 = line-bound≡ B₅₅ A₅₅ₗ836 9 refl

--   叶 837: 路径 (10, 10, 9, 8, 6, 5, 3, 3), 选格 [5, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₅₅ₗ837 : Fin 1 → Fin 3 → Trit
A₅₅ₗ837 fzero = vec₃ T₁ T₁ T₁
orth₅₅ₗ837 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₅₅ₗ837 c k) ⊗ (ω₅₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ837 fzero fzero = refl
orth₅₅ₗ837 fzero (fsuc fzero) = refl
orth₅₅ₗ837 fzero (fsuc (fsuc fzero)) = refl
hyp₅₅ₗ837 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₅ₗ837 c k) ⊗ (T₅₅ k y z))) r → 9 ≤ r
hyp₅₅ₗ837 = line-bound≡ B₅₅ A₅₅ₗ837 9 refl

--   叶 838: 路径 (10, 10, 9, 8, 6, 5, 4), 选格 [6], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₅ₗ838 : Fin 1 → Fin 1
s₅₅ₗ838 = (λ { fzero → fzero })

--   叶 839: 路径 (10, 10, 9, 8, 6, 5, 5), 选格 [5, 6], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ839 : Fin 2 → Fin 1
s₅₅ₗ839 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 840: 路径 (10, 10, 9, 8, 6, 6), 选格 [4, 5], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ840 : Fin 2 → Fin 1
s₅₅ₗ840 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 841: 路径 (10, 10, 9, 8, 7), 选格 [4], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₅₅ₗ841 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₅ₚ7 c k) ⊗ (ω₅₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₅ₗ841 fzero fzero = refl
orth₅₅ₗ841 (fsuc fzero) fzero = refl

--   叶 842: 路径 (10, 10, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₅ₗ842 : Fin 2 → Fin 1
s₅₅ₗ842 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 843: 路径 (10, 10, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
orth₅₅ₗ843 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₅₅ₚ9 c k) ⊗ (ω₅₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ843 fzero fzero = refl
orth₅₅ₗ843 fzero (fsuc fzero) = refl
orth₅₅ₗ843 (fsuc fzero) fzero = refl
orth₅₅ₗ843 (fsuc fzero) (fsuc fzero) = refl

--   叶 844: 路径 (10, 10, 10), 选格 [0, 1, 2], 平面, 块 10; 证书: 轨道 15（flatten, 9）
orth₅₅ₗ844 : ∀ (c : Fin 2) (q : Fin 3) → sumFin (λ k → (A₅₅ₚ10 c k) ⊗ (ω₅₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₅ₗ844 fzero fzero = refl
orth₅₅ₗ844 fzero (fsuc fzero) = refl
orth₅₅ₗ844 fzero (fsuc (fsuc fzero)) = refl
orth₅₅ₗ844 (fsuc fzero) fzero = refl
orth₅₅ₗ844 (fsuc fzero) (fsuc fzero) = refl
orth₅₅ₗ844 (fsuc fzero) (fsuc (fsuc fzero)) = refl

--   叶 845: 路径 (11), 选格 [0], 平面, 块 11; 证书: 轨道 16（backtracking, 11）
orth₅₅ₗ845 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₅ₚ11 c k) ⊗ (ω₅₅ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₅ₗ845 fzero fzero = refl
orth₅₅ₗ845 (fsuc fzero) fzero = refl

--   叶 846: 路径 (12), 选格 [0], 平面, 块 12; 证书: 轨道 16（backtracking, 11）
orth₅₅ₗ846 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₅ₚ12 c k) ⊗ (ω₅₅ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₅ₗ846 fzero fzero = refl
orth₅₅ₗ846 (fsuc fzero) fzero = refl

-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）
tree₅₅ : BT 13 12 3 ω₅₅ (Pos 3) (Out 3) T₅₅ zero ε 13
tree₅₅ = node (s≤s (s≤s z≤n))
  (λ {
    fzero h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
         )
      )
  ; (fsuc fzero) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc fzero)) h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ9 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ8 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ4 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ3 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc fzero))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ27 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ26 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ24 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ23 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ22 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ20 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ18 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ17 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ15 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ13 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ11 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) h → (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ31 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ54 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ53 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 1 3 A₅₅ₗ52 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ52 9 hyp₅₅ₗ52 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ51 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ50 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ47 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ46 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ45 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ43 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ42 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ41 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ40 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ38 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ37 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ33 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ32 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₅₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ93 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ92 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ92 9 hyp₅₅ₗ92 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ91 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ91 9 hyp₅₅ₗ91 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ90 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ89 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ88 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ87 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ86 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ85 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ84 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ84 9 hyp₅₅ₗ84 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ83 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ82 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ81 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ78 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ77 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ75 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ75 9 hyp₅₅ₗ75 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ74 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ73 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ72 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ71 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ70 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ69 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ68 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ68 9 hyp₅₅ₗ68 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ67 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ65 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ64 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ63 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ62 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 1 3 A₅₅ₗ61 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ61 9 hyp₅₅ₗ61 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ59 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ58 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ56 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ55 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) h → leaf 2 1 A₅₅ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₅₅ₗ96 11 hyp₅₅ₚ7 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₅₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ171 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , leaf 2 1 A₅₅ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₅₅ₗ170 11 hyp₅₅ₚ7 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ169 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ168 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ167 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ166 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ166 9 hyp₅₅ₗ166 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ165 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ165 9 hyp₅₅ₗ165 ≤-refl
                   , leaf 1 3 A₅₅ₗ164 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ164 9 hyp₅₅ₗ164 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ163 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ162 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ162 9 hyp₅₅ₗ162 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ161 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ160 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ160 9 hyp₅₅ₗ160 ≤-refl
                , leaf 1 3 A₅₅ₗ159 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ159 9 hyp₅₅ₗ159 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ158 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 1 3 A₅₅ₗ157 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ157 9 hyp₅₅ₗ157 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ156 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ155 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ154 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ153 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ153 9 hyp₅₅ₗ153 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ152 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ151 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ150 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ149 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ148 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ147 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ146 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ146 9 hyp₅₅ₗ146 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ145 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ144 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ143 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ142 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ141 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ140 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ139 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ139 9 hyp₅₅ₗ139 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ138 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ137 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ136 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ134 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ133 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ132 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ131 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ130 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ130 9 hyp₅₅ₗ130 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ129 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ129 9 hyp₅₅ₗ129 ≤-refl
                , leaf 1 3 A₅₅ₗ128 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ128 9 hyp₅₅ₗ128 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ127 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 1 3 A₅₅ₗ126 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ126 9 hyp₅₅ₗ126 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ125 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ124 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ124 9 hyp₅₅ₗ124 ≤-refl
             , leaf 1 3 A₅₅ₗ123 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ123 9 hyp₅₅ₗ123 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ122 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , leaf 1 3 A₅₅ₗ121 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ121 9 hyp₅₅ₗ121 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ120 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ119 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ118 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ117 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ117 9 hyp₅₅ₗ117 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ116 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ115 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ114 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ113 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ112 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ111 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ110 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ110 9 hyp₅₅ₗ110 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ108 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ107 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ106 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ104 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 1 3 A₅₅ₗ103 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ103 9 hyp₅₅ₗ103 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ101 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ100 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ99 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ98 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ97 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₅₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₅₅ₗ301 10 hyp₅₅ₚ9 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ300 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 2 1 A₅₅ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₅₅ₗ299 11 hyp₅₅ₚ7 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ298 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ297 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ296 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ295 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ295 9 hyp₅₅ₗ295 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ294 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ294 9 hyp₅₅ₗ294 ≤-refl
                      , leaf 1 3 A₅₅ₗ293 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ293 9 hyp₅₅ₗ293 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ292 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ291 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ291 9 hyp₅₅ₗ291 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ290 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ289 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ289 9 hyp₅₅ₗ289 ≤-refl
                   , leaf 1 3 A₅₅ₗ288 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ288 9 hyp₅₅ₗ288 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ287 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ286 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ286 9 hyp₅₅ₗ286 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ285 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ284 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ283 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ283 9 hyp₅₅ₗ283 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ282 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ282 9 hyp₅₅ₗ282 ≤-refl
                   , leaf 1 3 A₅₅ₗ281 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ281 9 hyp₅₅ₗ281 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ280 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ279 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ279 9 hyp₅₅ₗ279 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ278 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ277 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ277 9 hyp₅₅ₗ277 ≤-refl
                , leaf 1 3 A₅₅ₗ276 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ276 9 hyp₅₅ₗ276 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ275 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 1 3 A₅₅ₗ274 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ274 9 hyp₅₅ₗ274 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ273 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ272 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ271 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ270 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ270 9 hyp₅₅ₗ270 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ269 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ269 9 hyp₅₅ₗ269 ≤-refl
                   , leaf 1 3 A₅₅ₗ268 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ268 9 hyp₅₅ₗ268 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ267 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ266 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ266 9 hyp₅₅ₗ266 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ265 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ264 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ264 9 hyp₅₅ₗ264 ≤-refl
                , leaf 1 3 A₅₅ₗ263 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ263 9 hyp₅₅ₗ263 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ262 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 1 3 A₅₅ₗ261 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ261 9 hyp₅₅ₗ261 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ260 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ259 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ258 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ258 9 hyp₅₅ₗ258 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ257 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ257 9 hyp₅₅ₗ257 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ256 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ255 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ254 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ253 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ252 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ251 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ250 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ250 9 hyp₅₅ₗ250 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ249 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ248 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ247 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ246 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ245 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ244 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , leaf 2 1 A₅₅ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₅₅ₗ243 11 hyp₅₅ₚ7 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ242 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ241 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ240 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ239 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ239 9 hyp₅₅ₗ239 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ238 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ238 9 hyp₅₅ₗ238 ≤-refl
                   , leaf 1 3 A₅₅ₗ237 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ237 9 hyp₅₅ₗ237 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ236 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ235 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ235 9 hyp₅₅ₗ235 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ234 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ233 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ233 9 hyp₅₅ₗ233 ≤-refl
                , leaf 1 3 A₅₅ₗ232 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ232 9 hyp₅₅ₗ232 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ231 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 1 3 A₅₅ₗ230 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ230 9 hyp₅₅ₗ230 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ229 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ228 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ227 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ227 9 hyp₅₅ₗ227 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ226 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ226 9 hyp₅₅ₗ226 ≤-refl
                , leaf 1 3 A₅₅ₗ225 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ225 9 hyp₅₅ₗ225 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ224 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 1 3 A₅₅ₗ223 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ223 9 hyp₅₅ₗ223 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ222 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ221 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ221 9 hyp₅₅ₗ221 ≤-refl
             , leaf 1 3 A₅₅ₗ220 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ220 9 hyp₅₅ₗ220 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ219 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , leaf 1 3 A₅₅ₗ218 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ218 9 hyp₅₅ₗ218 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ217 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ216 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ215 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ214 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ214 9 hyp₅₅ₗ214 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ213 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ212 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ211 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ210 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ209 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ208 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ207 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ206 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ205 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ204 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ203 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ202 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ201 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ200 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ199 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ198 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ197 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ196 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ195 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ194 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ193 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 1 3 A₅₅ₗ192 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ192 9 hyp₅₅ₗ192 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ191 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ190 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ189 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ188 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ186 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ185 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ184 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ183 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ182 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ181 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ180 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ179 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ178 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ177 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ176 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ175 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ174 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ173 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ172 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 3 A₅₅ₚ10 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ844 9 hyp₅₅ₚ10 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₅₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₅₅ₗ843 10 hyp₅₅ₚ9 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ842 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 2 1 A₅₅ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₅₅ₗ841 11 hyp₅₅ₚ7 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ840 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ839 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ838 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (leaf 1 3 A₅₅ₗ837 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ837 9 hyp₅₅ₗ837 ≤-refl
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (leaf 1 3 A₅₅ₗ836 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ836 9 hyp₅₅ₗ836 ≤-refl
                            , leaf 1 3 A₅₅ₗ835 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ835 9 hyp₅₅ₗ835 ≤-refl
                            , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                                 ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ834 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                                 )
                              )
                           )
                         , leaf 1 3 A₅₅ₗ833 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ833 9 hyp₅₅ₗ833 ≤-refl
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ832 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (leaf 1 3 A₅₅ₗ831 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ831 9 hyp₅₅ₗ831 ≤-refl
                         , leaf 1 3 A₅₅ₗ830 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ830 9 hyp₅₅ₗ830 ≤-refl
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ829 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , leaf 1 3 A₅₅ₗ828 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ828 9 hyp₅₅ₗ828 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ827 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ826 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ825 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ825 9 hyp₅₅ₗ825 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (leaf 1 3 A₅₅ₗ824 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ824 9 hyp₅₅ₗ824 ≤-refl
                         , leaf 1 3 A₅₅ₗ823 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ823 9 hyp₅₅ₗ823 ≤-refl
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ822 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , leaf 1 3 A₅₅ₗ821 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ821 9 hyp₅₅ₗ821 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ820 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ819 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ819 9 hyp₅₅ₗ819 ≤-refl
                      , leaf 1 3 A₅₅ₗ818 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ818 9 hyp₅₅ₗ818 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ817 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ816 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ816 9 hyp₅₅ₗ816 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ815 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ814 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ813 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ812 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ812 9 hyp₅₅ₗ812 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (leaf 1 3 A₅₅ₗ811 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ811 9 hyp₅₅ₗ811 ≤-refl
                         , leaf 1 3 A₅₅ₗ810 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ810 9 hyp₅₅ₗ810 ≤-refl
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ809 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , leaf 1 3 A₅₅ₗ808 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ808 9 hyp₅₅ₗ808 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ807 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ806 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ806 9 hyp₅₅ₗ806 ≤-refl
                      , leaf 1 3 A₅₅ₗ805 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ805 9 hyp₅₅ₗ805 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ804 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ803 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ803 9 hyp₅₅ₗ803 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ802 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ801 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ800 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ800 9 hyp₅₅ₗ800 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ799 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ799 9 hyp₅₅ₗ799 ≤-refl
                      , leaf 1 3 A₅₅ₗ798 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ798 9 hyp₅₅ₗ798 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ797 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ796 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ796 9 hyp₅₅ₗ796 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ795 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ794 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ794 9 hyp₅₅ₗ794 ≤-refl
                   , leaf 1 3 A₅₅ₗ793 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ793 9 hyp₅₅ₗ793 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ792 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ791 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ791 9 hyp₅₅ₗ791 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ790 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 2 1 A₅₅ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₅₅ₗ789 11 hyp₅₅ₚ7 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ788 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ787 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ786 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ785 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ785 9 hyp₅₅ₗ785 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (leaf 1 3 A₅₅ₗ784 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ784 9 hyp₅₅ₗ784 ≤-refl
                         , leaf 1 3 A₅₅ₗ783 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ783 9 hyp₅₅ₗ783 ≤-refl
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ782 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , leaf 1 3 A₅₅ₗ781 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ781 9 hyp₅₅ₗ781 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ780 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ779 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ779 9 hyp₅₅ₗ779 ≤-refl
                      , leaf 1 3 A₅₅ₗ778 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ778 9 hyp₅₅ₗ778 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ777 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ776 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ776 9 hyp₅₅ₗ776 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ775 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ774 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ773 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ773 9 hyp₅₅ₗ773 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ772 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ772 9 hyp₅₅ₗ772 ≤-refl
                      , leaf 1 3 A₅₅ₗ771 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ771 9 hyp₅₅ₗ771 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ770 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ769 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ769 9 hyp₅₅ₗ769 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ768 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ767 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ767 9 hyp₅₅ₗ767 ≤-refl
                   , leaf 1 3 A₅₅ₗ766 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ766 9 hyp₅₅ₗ766 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ765 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ764 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ764 9 hyp₅₅ₗ764 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ763 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ762 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ761 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ760 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ760 9 hyp₅₅ₗ760 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 6 A₅₅ₗ759 (M₅₅ₗ759) (M₅₅ₗ759-inj) orth₅₅ₗ759 6 hyp₅₅ₗ759 ≤-refl
                      , leaf 1 3 A₅₅ₗ758 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ758 9 hyp₅₅ₗ758 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ757 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ756 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ756 9 hyp₅₅ₗ756 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ755 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 6 A₅₅ₗ754 (M₅₅ₗ754) (M₅₅ₗ754-inj) orth₅₅ₗ754 6 hyp₅₅ₗ754 ≤-refl
                   , leaf 1 3 A₅₅ₗ753 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ753 9 hyp₅₅ₗ753 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ752 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ751 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ751 9 hyp₅₅ₗ751 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ750 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ749 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ748 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ748 9 hyp₅₅ₗ748 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ747 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      , leaf 1 3 A₅₅ₗ746 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ746 9 hyp₅₅ₗ746 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ745 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ744 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ744 9 hyp₅₅ₗ744 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ743 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ742 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ742 9 hyp₅₅ₗ742 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ741 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ740 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , leaf 1 3 A₅₅ₗ739 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ739 9 hyp₅₅ₗ739 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ738 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ737 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ737 9 hyp₅₅ₗ737 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ736 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 1 3 A₅₅ₗ735 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ735 9 hyp₅₅ₗ735 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ734 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ733 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 2 1 A₅₅ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₅₅ₗ732 11 hyp₅₅ₚ7 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ731 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ730 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ729 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ728 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ728 9 hyp₅₅ₗ728 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (leaf 1 3 A₅₅ₗ727 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ727 9 hyp₅₅ₗ727 ≤-refl
                         , leaf 1 3 A₅₅ₗ726 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ726 9 hyp₅₅ₗ726 ≤-refl
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ725 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , leaf 1 3 A₅₅ₗ724 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ724 9 hyp₅₅ₗ724 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ723 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ722 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ722 9 hyp₅₅ₗ722 ≤-refl
                      , leaf 1 3 A₅₅ₗ721 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ721 9 hyp₅₅ₗ721 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ720 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ719 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ719 9 hyp₅₅ₗ719 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ718 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ717 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 6 A₅₅ₗ716 (M₅₅ₗ716) (M₅₅ₗ716-inj) orth₅₅ₗ716 6 hyp₅₅ₗ716 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ715 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ715 9 hyp₅₅ₗ715 ≤-refl
                      , leaf 1 3 A₅₅ₗ714 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ714 9 hyp₅₅ₗ714 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ713 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ712 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ712 9 hyp₅₅ₗ712 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ711 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ710 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ710 9 hyp₅₅ₗ710 ≤-refl
                   , leaf 1 3 A₅₅ₗ709 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ709 9 hyp₅₅ₗ709 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ708 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ707 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ707 9 hyp₅₅ₗ707 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ706 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ705 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ704 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ703 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ703 9 hyp₅₅ₗ703 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ702 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ702 9 hyp₅₅ₗ702 ≤-refl
                      , leaf 1 3 A₅₅ₗ701 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ701 9 hyp₅₅ₗ701 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ700 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ699 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ699 9 hyp₅₅ₗ699 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ698 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ697 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ697 9 hyp₅₅ₗ697 ≤-refl
                   , leaf 1 3 A₅₅ₗ696 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ696 9 hyp₅₅ₗ696 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ695 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ694 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ694 9 hyp₅₅ₗ694 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ693 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ692 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ691 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ690 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ690 9 hyp₅₅ₗ690 ≤-refl
                      , leaf 1 3 A₅₅ₗ689 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ689 9 hyp₅₅ₗ689 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ688 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ687 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ687 9 hyp₅₅ₗ687 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ686 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ685 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ685 9 hyp₅₅ₗ685 ≤-refl
                   , leaf 1 3 A₅₅ₗ684 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ684 9 hyp₅₅ₗ684 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ683 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ682 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ682 9 hyp₅₅ₗ682 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ681 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ680 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ680 9 hyp₅₅ₗ680 ≤-refl
                , leaf 1 3 A₅₅ₗ679 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ679 9 hyp₅₅ₗ679 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ678 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 1 3 A₅₅ₗ677 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ677 9 hyp₅₅ₗ677 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ676 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , leaf 2 1 A₅₅ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₅₅ₗ675 11 hyp₅₅ₚ7 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ674 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ673 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ672 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ671 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ671 9 hyp₅₅ₗ671 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ670 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ670 9 hyp₅₅ₗ670 ≤-refl
                      , leaf 1 3 A₅₅ₗ669 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ669 9 hyp₅₅ₗ669 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ668 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ667 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ667 9 hyp₅₅ₗ667 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ666 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ665 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ665 9 hyp₅₅ₗ665 ≤-refl
                   , leaf 1 3 A₅₅ₗ664 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ664 9 hyp₅₅ₗ664 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ663 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ662 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ662 9 hyp₅₅ₗ662 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ661 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ660 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ659 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ658 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ658 9 hyp₅₅ₗ658 ≤-refl
                      , leaf 1 3 A₅₅ₗ657 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ657 9 hyp₅₅ₗ657 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ656 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ655 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ655 9 hyp₅₅ₗ655 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ654 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ653 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ653 9 hyp₅₅ₗ653 ≤-refl
                   , leaf 1 3 A₅₅ₗ652 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ652 9 hyp₅₅ₗ652 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ651 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ650 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ650 9 hyp₅₅ₗ650 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ649 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ648 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ648 9 hyp₅₅ₗ648 ≤-refl
                , leaf 1 3 A₅₅ₗ647 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ647 9 hyp₅₅ₗ647 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ646 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 1 3 A₅₅ₗ645 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ645 9 hyp₅₅ₗ645 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ644 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ643 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ642 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ641 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ641 9 hyp₅₅ₗ641 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ640 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      , leaf 1 3 A₅₅ₗ639 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ639 9 hyp₅₅ₗ639 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ638 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ637 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ637 9 hyp₅₅ₗ637 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ636 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ635 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ635 9 hyp₅₅ₗ635 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ634 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ633 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , leaf 1 3 A₅₅ₗ632 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ632 9 hyp₅₅ₗ632 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ631 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ630 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ630 9 hyp₅₅ₗ630 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ629 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 1 3 A₅₅ₗ628 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ628 9 hyp₅₅ₗ628 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ627 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ626 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ625 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ624 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      , leaf 1 3 A₅₅ₗ623 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ623 9 hyp₅₅ₗ623 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ622 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ621 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ621 9 hyp₅₅ₗ621 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ620 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ619 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ619 9 hyp₅₅ₗ619 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ618 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ617 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , leaf 1 3 A₅₅ₗ616 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ616 9 hyp₅₅ₗ616 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ615 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ614 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ614 9 hyp₅₅ₗ614 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ613 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 1 3 A₅₅ₗ612 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ612 9 hyp₅₅ₗ612 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ611 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ610 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , leaf 1 3 A₅₅ₗ609 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ609 9 hyp₅₅ₗ609 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ608 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 1 3 A₅₅ₗ607 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ607 9 hyp₅₅ₗ607 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ606 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , leaf 1 3 A₅₅ₗ605 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ605 9 hyp₅₅ₗ605 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ604 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₅₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₅₅ₗ603 10 hyp₅₅ₚ9 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ602 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 2 1 A₅₅ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₅₅ₗ601 11 hyp₅₅ₚ7 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ600 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ599 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ598 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ597 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ597 9 hyp₅₅ₗ597 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (leaf 1 3 A₅₅ₗ596 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ596 9 hyp₅₅ₗ596 ≤-refl
                         , leaf 1 3 A₅₅ₗ595 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ595 9 hyp₅₅ₗ595 ≤-refl
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ594 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , leaf 1 3 A₅₅ₗ593 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ593 9 hyp₅₅ₗ593 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ592 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ591 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ591 9 hyp₅₅ₗ591 ≤-refl
                      , leaf 1 3 A₅₅ₗ590 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ590 9 hyp₅₅ₗ590 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ589 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ588 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ588 9 hyp₅₅ₗ588 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ587 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ586 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ585 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ585 9 hyp₅₅ₗ585 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ584 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ584 9 hyp₅₅ₗ584 ≤-refl
                      , leaf 1 3 A₅₅ₗ583 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ583 9 hyp₅₅ₗ583 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ582 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ581 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ581 9 hyp₅₅ₗ581 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ580 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ579 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ579 9 hyp₅₅ₗ579 ≤-refl
                   , leaf 1 3 A₅₅ₗ578 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ578 9 hyp₅₅ₗ578 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ577 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ576 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ576 9 hyp₅₅ₗ576 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ575 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ574 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ573 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ572 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ572 9 hyp₅₅ₗ572 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ571 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ571 9 hyp₅₅ₗ571 ≤-refl
                      , leaf 1 3 A₅₅ₗ570 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ570 9 hyp₅₅ₗ570 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ569 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ568 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ568 9 hyp₅₅ₗ568 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ567 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ566 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ566 9 hyp₅₅ₗ566 ≤-refl
                   , leaf 1 3 A₅₅ₗ565 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ565 9 hyp₅₅ₗ565 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ564 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ563 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ563 9 hyp₅₅ₗ563 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ562 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ561 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ560 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ560 9 hyp₅₅ₗ560 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ559 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ559 9 hyp₅₅ₗ559 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ558 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ557 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ556 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ555 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ554 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ553 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ552 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ552 9 hyp₅₅ₗ552 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ551 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ550 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ549 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ548 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ547 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ546 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , leaf 2 1 A₅₅ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₅₅ₗ545 11 hyp₅₅ₚ7 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ544 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ543 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ542 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ541 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ541 9 hyp₅₅ₗ541 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ540 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ540 9 hyp₅₅ₗ540 ≤-refl
                      , leaf 1 3 A₅₅ₗ539 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ539 9 hyp₅₅ₗ539 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ538 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ537 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ537 9 hyp₅₅ₗ537 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ536 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ535 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ535 9 hyp₅₅ₗ535 ≤-refl
                   , leaf 1 3 A₅₅ₗ534 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ534 9 hyp₅₅ₗ534 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ533 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ532 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ532 9 hyp₅₅ₗ532 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ531 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ530 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ529 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ529 9 hyp₅₅ₗ529 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ528 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ528 9 hyp₅₅ₗ528 ≤-refl
                   , leaf 1 3 A₅₅ₗ527 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ527 9 hyp₅₅ₗ527 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ526 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ525 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ525 9 hyp₅₅ₗ525 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ524 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ523 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ523 9 hyp₅₅ₗ523 ≤-refl
                , leaf 1 3 A₅₅ₗ522 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ522 9 hyp₅₅ₗ522 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ521 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 1 3 A₅₅ₗ520 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ520 9 hyp₅₅ₗ520 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ519 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ518 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ517 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ516 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ516 9 hyp₅₅ₗ516 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ515 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ514 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ513 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ512 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ511 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ510 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ509 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ508 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ507 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ506 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ505 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ504 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ503 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ502 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ501 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ500 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ499 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ498 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ497 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ496 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ495 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ494 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ494 9 hyp₅₅ₗ494 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ493 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ492 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ491 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ490 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ489 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ488 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ487 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ486 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ485 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ484 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ483 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ482 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ481 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ480 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ479 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ478 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ477 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ476 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ475 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ474 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ473 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 2 1 A₅₅ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₅₅ₗ472 11 hyp₅₅ₚ7 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ471 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ470 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ469 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ468 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ468 9 hyp₅₅ₗ468 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ467 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ467 9 hyp₅₅ₗ467 ≤-refl
                      , leaf 1 3 A₅₅ₗ466 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ466 9 hyp₅₅ₗ466 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ465 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , leaf 1 3 A₅₅ₗ464 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ464 9 hyp₅₅ₗ464 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ463 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ462 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ462 9 hyp₅₅ₗ462 ≤-refl
                   , leaf 1 3 A₅₅ₗ461 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ461 9 hyp₅₅ₗ461 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ460 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ459 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ459 9 hyp₅₅ₗ459 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ458 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ457 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ456 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (leaf 1 3 A₅₅ₗ455 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ455 9 hyp₅₅ₗ455 ≤-refl
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ454 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ453 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ452 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ451 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ450 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ449 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ448 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ448 9 hyp₅₅ₗ448 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ447 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ446 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ445 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ444 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ443 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ442 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ441 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ441 9 hyp₅₅ₗ441 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ440 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ439 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ438 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ437 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ436 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ435 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ434 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ433 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ432 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ432 9 hyp₅₅ₗ432 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ431 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ431 9 hyp₅₅ₗ431 ≤-refl
                   , leaf 1 3 A₅₅ₗ430 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ430 9 hyp₅₅ₗ430 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ429 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , leaf 1 3 A₅₅ₗ428 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ428 9 hyp₅₅ₗ428 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ427 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ426 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ426 9 hyp₅₅ₗ426 ≤-refl
                , leaf 1 3 A₅₅ₗ425 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ425 9 hyp₅₅ₗ425 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ424 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 1 3 A₅₅ₗ423 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ423 9 hyp₅₅ₗ423 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ422 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ421 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ420 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ419 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ419 9 hyp₅₅ₗ419 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ418 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ417 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ416 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ415 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ414 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ413 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ412 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ412 9 hyp₅₅ₗ412 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ411 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ410 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ409 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ408 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ407 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ406 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ405 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ405 9 hyp₅₅ₗ405 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ404 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ403 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ402 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ401 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ400 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ399 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , leaf 2 1 A₅₅ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₅₅ₗ398 11 hyp₅₅ₚ7 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ397 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ396 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ395 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ394 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ394 9 hyp₅₅ₗ394 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ393 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ393 9 hyp₅₅ₗ393 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ392 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ391 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ390 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ389 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ388 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ387 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ386 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ386 9 hyp₅₅ₗ386 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ385 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ384 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ383 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ382 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ381 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ380 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ379 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ378 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (leaf 1 3 A₅₅ₗ377 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ377 9 hyp₅₅ₗ377 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ376 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ375 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ374 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ373 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ372 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ371 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 1 3 A₅₅ₗ370 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ370 9 hyp₅₅ₗ370 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ369 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ368 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ367 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ366 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ365 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ364 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ363 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ363 9 hyp₅₅ₗ363 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ362 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ361 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ360 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ359 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ358 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ357 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ356 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ355 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 1 3 A₅₅ₗ354 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₅₅ₗ354 9 hyp₅₅ₗ354 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ353 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ352 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ351 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ350 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ349 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ348 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ347 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ346 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ345 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ344 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ343 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ342 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ341 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ340 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ339 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ338 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ337 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ336 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ335 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ334 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₅₅ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₅ₗ333 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ332 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ331 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ330 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ329 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ328 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ327 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ326 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ325 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ324 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ323 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ322 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ321 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ320 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ319 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ318 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ317 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ316 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ315 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ314 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ313 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ312 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ311 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ310 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ309 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ308 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ307 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ306 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ305 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₅ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₅ₗ304 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ303 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₅ₗ302 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) h → leaf 2 1 A₅₅ₚ11 (tab₁ fzero) (tab₁-inj fzero) orth₅₅ₗ845 11 hyp₅₅ₚ11 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) h → leaf 2 1 A₅₅ₚ12 (tab₁ fzero) (tab₁-inj fzero) orth₅₅ₗ846 11 hyp₅₅ₚ12 ≤-refl
  })

-- ★★ 轨道 55 上的张量至少 12 项
V₅₅-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₅) r → 12 ≤ r
V₅₅-bound r ρ = bt-sound ω₅₅ (Pos 3) (Out 3) T₅₅ fzero cov₅₅ tree₅₅ r (rank-ix B₅₅ ρ)
