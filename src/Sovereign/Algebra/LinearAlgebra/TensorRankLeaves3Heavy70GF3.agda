{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy70GF3
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 70, 界 12）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: 636 片叶子（直线 0、平面 636）、576 个内部节点、13 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 0 个）;
--   树里有叶子只选路径的一部分（一般 mask）; mask 的格数分布 {1: 254, 2: 189, 3: 193}; 8 个块用共用的正交性表, 其余逐片写。
--   目标平面: 轨道 10（flatten, 9）; 轨道 13（backtracking, 11）; 轨道 14（backtracking, 10）; 轨道 15（flatten, 9）; 轨道 16（backtracking, 11）。
--   模块的组织: 636 片叶子, 不超过 1000, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V₇₀-bound 都在这里。
--   理由是编译的峰值内存: 叶子少的条目一个模块就够了, 峰值不大（读数见 PROVEN §三十九）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V₇₀-bound: 轨道 70 上的张量至少 12 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（5904 行）, 不打算手读; 要读的话从 V₇₀-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy70GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₅; V₁₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₆; V₁₆-bound)

--------------------------------------------------------------------------------
-- §1 轨道 70: 002000100; 000001010; 020100001, 界 12
--------------------------------------------------------------------------------

B₇₀ : Fin 3 → Mat₃
B₇₀ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₇₀ (fsuc fzero) i j = ((T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₇₀ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

T₇₀ : Fin 3 → Pos 3 → Out 3 → Trit
T₇₀ = ix B₇₀

-- 十三条候选限制到 V 上的泛函
ω₇₀ : Fin 13 → Fin 3 → Trit
ω₇₀ fzero = vec₃ T₀ T₀ T₂
ω₇₀ (fsuc fzero) = vec₃ T₂ T₀ T₀
ω₇₀ (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₂
ω₇₀ (fsuc (fsuc (fsuc fzero))) = vec₃ T₂ T₀ T₁
ω₇₀ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₀ T₁ T₀
ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₀ T₁ T₂
ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₀ T₁ T₁
ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₂ T₁ T₀
ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₂ T₁ T₂
ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₂ T₁ T₁
ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₁ T₁ T₀
ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₁ T₁ T₂
ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₁ T₁ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₇₀ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₇₀ i k))))
go₇₀ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₇₀ T₀ T₀ T₁ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₂ (ω₇₀ fzero) refl refl refl k))
go₇₀ T₀ T₀ T₂ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₁ (ω₇₀ fzero) refl refl refl k))
go₇₀ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₁ (ω₇₀ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₇₀ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₁ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₇₀ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₁ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₇₀ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₂ (ω₇₀ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₇₀ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₂ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₇₀ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₂ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₇₀ T₁ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₂ (ω₇₀ (fsuc fzero)) refl refl refl k))
go₇₀ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₂ (ω₇₀ (fsuc (fsuc fzero))) refl refl refl k))
go₇₀ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₂ (ω₇₀ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₇₀ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₁ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₇₀ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₁ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₇₀ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₁ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₇₀ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₂ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₇₀ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₂ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₇₀ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₂ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₇₀ T₂ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₁ (ω₇₀ (fsuc fzero)) refl refl refl k))
go₇₀ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₁ (ω₇₀ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₇₀ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₁ (ω₇₀ (fsuc (fsuc fzero))) refl refl refl k))
go₇₀ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₁ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₇₀ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₁ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₇₀ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₁ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₇₀ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₂ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₇₀ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₂ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₇₀ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₂ (ω₇₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))

cov₇₀ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₇₀ i k))))
cov₇₀ a (k , hk) = go₇₀ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 10（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200010002（无转置）
L₇₀ₚ0 : Mat₃
L₇₀ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₇₀ₚ0 : Mat₃
R₇₀ₚ0 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₇₀ₚ0 : Mat₃
L̂₇₀ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₇₀ₚ0 : Mat₃
R̂₇₀ₚ0 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₇₀ₚ0 : Fin 2 → Mat₃
C₇₀ₚ0 k = (mm₃ L₇₀ₚ0 (mm₃ (B₁₀ k) R₇₀ₚ0))
A₇₀ₚ0 : Fin 2 → Fin 3 → Trit
A₇₀ₚ0 fzero = vec₃ T₂ T₀ T₀
A₇₀ₚ0 (fsuc fzero) = vec₃ T₀ T₁ T₀
eqA₇₀ₚ0 : ∀ k i j → sumFin (λ l → (A₇₀ₚ0 k l) ⊗ (B₇₀ l i j)) ≡ (C₇₀ₚ0 k i j)
eqA₇₀ₚ0 fzero fzero fzero = refl
eqA₇₀ₚ0 fzero fzero (fsuc fzero) = refl
eqA₇₀ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ0 fzero (fsuc fzero) fzero = refl
eqA₇₀ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ0 (fsuc fzero) fzero fzero = refl
eqA₇₀ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₀ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₇₀ₚ0 (C₇₀ₚ0 k)) R̂₇₀ₚ0) i j ≡ (B₁₀ k i j)
eqB₇₀ₚ0 fzero fzero fzero = refl
eqB₇₀ₚ0 fzero fzero (fsuc fzero) = refl
eqB₇₀ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ0 fzero (fsuc fzero) fzero = refl
eqB₇₀ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ0 (fsuc fzero) fzero fzero = refl
eqB₇₀ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₀ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₇₀ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₇₀ₚ0 c k) ⊗ (T₇₀ k y z))) r → 9 ≤ r
hyp₇₀ₚ0 {r} ρ = V₁₀-bound r (transport-mat C₇₀ₚ0 L̂₇₀ₚ0 R̂₇₀ₚ0 B₁₀ eqB₇₀ₚ0 (to-basis C₇₀ₚ0 (leaf-coef B₇₀ A₇₀ₚ0 C₇₀ₚ0 eqA₇₀ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 192 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₇₀ₚ0 : Fin 1 → Fin 13
Sel₇₀ₚ0 fzero = fzero
o₇₀ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₇₀ₚ0 q ≡ i)) → sumFin (λ k → (A₇₀ₚ0 c k) ⊗ (ω₇₀ i k)) ≡ T₀
o₇₀ₚ0 fzero .(Sel₇₀ₚ0 fzero) (fzero , refl) = refl
o₇₀ₚ0 (fsuc fzero) .(Sel₇₀ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₇₀ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₇₀ₚ0 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₇₀ (Pos 3) (Out 3) T₇₀ (suc j) p b
lf₇₀ₚ0 pos pos-inj s pick h =
  leaf′ A₇₀ₚ0 pos pos-inj (λ q → Sel₇₀ₚ0 (s q)) pick (λ c q → o₇₀ₚ0 c (Sel₇₀ₚ0 (s q)) (s q , refl)) 9 hyp₇₀ₚ0 h

--   块 1: 目标轨道 13（backtracking, 界 11）, 见证 q_l = 200001010, q_t = 000000000, s_r = 100001020（无转置）
L₇₀ₚ1 : Mat₃
L₇₀ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₇₀ₚ1 : Mat₃
R₇₀ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₇₀ₚ1 : Mat₃
L̂₇₀ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₇₀ₚ1 : Mat₃
R̂₇₀ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₇₀ₚ1 : Fin 2 → Mat₃
C₇₀ₚ1 k = (mm₃ L₇₀ₚ1 (mm₃ (B₁₃ k) R₇₀ₚ1))
A₇₀ₚ1 : Fin 2 → Fin 3 → Trit
A₇₀ₚ1 fzero = vec₃ T₀ T₀ T₁
A₇₀ₚ1 (fsuc fzero) = vec₃ T₀ T₁ T₀
eqA₇₀ₚ1 : ∀ k i j → sumFin (λ l → (A₇₀ₚ1 k l) ⊗ (B₇₀ l i j)) ≡ (C₇₀ₚ1 k i j)
eqA₇₀ₚ1 fzero fzero fzero = refl
eqA₇₀ₚ1 fzero fzero (fsuc fzero) = refl
eqA₇₀ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ1 fzero (fsuc fzero) fzero = refl
eqA₇₀ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ1 (fsuc fzero) fzero fzero = refl
eqA₇₀ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₀ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₇₀ₚ1 (C₇₀ₚ1 k)) R̂₇₀ₚ1) i j ≡ (B₁₃ k i j)
eqB₇₀ₚ1 fzero fzero fzero = refl
eqB₇₀ₚ1 fzero fzero (fsuc fzero) = refl
eqB₇₀ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ1 fzero (fsuc fzero) fzero = refl
eqB₇₀ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ1 (fsuc fzero) fzero fzero = refl
eqB₇₀ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₀ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₇₀ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₇₀ₚ1 c k) ⊗ (T₇₀ k y z))) r → 11 ≤ r
hyp₇₀ₚ1 {r} ρ = V₁₃-bound r (transport-mat C₇₀ₚ1 L̂₇₀ₚ1 R̂₇₀ₚ1 B₁₃ eqB₇₀ₚ1 (to-basis C₇₀ₚ1 (leaf-coef B₇₀ A₇₀ₚ1 C₇₀ₚ1 eqA₇₀ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 192 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₇₀ₚ1 : Fin 1 → Fin 13
Sel₇₀ₚ1 fzero = (fsuc fzero)
o₇₀ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₇₀ₚ1 q ≡ i)) → sumFin (λ k → (A₇₀ₚ1 c k) ⊗ (ω₇₀ i k)) ≡ T₀
o₇₀ₚ1 fzero .(Sel₇₀ₚ1 fzero) (fzero , refl) = refl
o₇₀ₚ1 (fsuc fzero) .(Sel₇₀ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₇₀ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₇₀ₚ1 (s q)) → 12 ≤ m + 11 → BT 13 12 3 ω₇₀ (Pos 3) (Out 3) T₇₀ (suc j) p b
lf₇₀ₚ1 pos pos-inj s pick h =
  leaf′ A₇₀ₚ1 pos pos-inj (λ q → Sel₇₀ₚ1 (s q)) pick (λ c q → o₇₀ₚ1 c (Sel₇₀ₚ1 (s q)) (s q , refl)) 11 hyp₇₀ₚ1 h

--   块 2: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 210021011, q_t = 000000000, s_r = 122200012（无转置）
L₇₀ₚ2 : Mat₃
L₇₀ₚ2 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₇₀ₚ2 : Mat₃
R₇₀ₚ2 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₇₀ₚ2 : Mat₃
L̂₇₀ₚ2 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₇₀ₚ2 : Mat₃
R̂₇₀ₚ2 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₇₀ₚ2 : Fin 2 → Mat₃
C₇₀ₚ2 k = (mm₃ L₇₀ₚ2 (mm₃ (B₁₄ k) R₇₀ₚ2))
A₇₀ₚ2 : Fin 2 → Fin 3 → Trit
A₇₀ₚ2 fzero = vec₃ T₂ T₁ T₁
A₇₀ₚ2 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₇₀ₚ2 : ∀ k i j → sumFin (λ l → (A₇₀ₚ2 k l) ⊗ (B₇₀ l i j)) ≡ (C₇₀ₚ2 k i j)
eqA₇₀ₚ2 fzero fzero fzero = refl
eqA₇₀ₚ2 fzero fzero (fsuc fzero) = refl
eqA₇₀ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ2 fzero (fsuc fzero) fzero = refl
eqA₇₀ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ2 (fsuc fzero) fzero fzero = refl
eqA₇₀ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₀ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₇₀ₚ2 (C₇₀ₚ2 k)) R̂₇₀ₚ2) i j ≡ (B₁₄ k i j)
eqB₇₀ₚ2 fzero fzero fzero = refl
eqB₇₀ₚ2 fzero fzero (fsuc fzero) = refl
eqB₇₀ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ2 fzero (fsuc fzero) fzero = refl
eqB₇₀ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ2 (fsuc fzero) fzero fzero = refl
eqB₇₀ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₀ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₇₀ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₇₀ₚ2 c k) ⊗ (T₇₀ k y z))) r → 10 ≤ r
hyp₇₀ₚ2 {r} ρ = V₁₄-bound r (transport-mat C₇₀ₚ2 L̂₇₀ₚ2 R̂₇₀ₚ2 B₁₄ eqB₇₀ₚ2 (to-basis C₇₀ₚ2 (leaf-coef B₇₀ A₇₀ₚ2 C₇₀ₚ2 eqA₇₀ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 96 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₇₀ₚ2 : Fin 1 → Fin 13
Sel₇₀ₚ2 fzero = (fsuc (fsuc fzero))
o₇₀ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₇₀ₚ2 q ≡ i)) → sumFin (λ k → (A₇₀ₚ2 c k) ⊗ (ω₇₀ i k)) ≡ T₀
o₇₀ₚ2 fzero .(Sel₇₀ₚ2 fzero) (fzero , refl) = refl
o₇₀ₚ2 (fsuc fzero) .(Sel₇₀ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₇₀ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₇₀ₚ2 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₇₀ (Pos 3) (Out 3) T₇₀ (suc j) p b
lf₇₀ₚ2 pos pos-inj s pick h =
  leaf′ A₇₀ₚ2 pos pos-inj (λ q → Sel₇₀ₚ2 (s q)) pick (λ c q → o₇₀ₚ2 c (Sel₇₀ₚ2 (s q)) (s q , refl)) 10 hyp₇₀ₚ2 h

--   块 3: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 210011021, q_t = 000000000, s_r = 212200022（无转置）
L₇₀ₚ3 : Mat₃
L₇₀ₚ3 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₇₀ₚ3 : Mat₃
R₇₀ₚ3 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₇₀ₚ3 : Mat₃
L̂₇₀ₚ3 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₇₀ₚ3 : Mat₃
R̂₇₀ₚ3 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₇₀ₚ3 : Fin 2 → Mat₃
C₇₀ₚ3 k = (mm₃ L₇₀ₚ3 (mm₃ (B₁₄ k) R₇₀ₚ3))
A₇₀ₚ3 : Fin 2 → Fin 3 → Trit
A₇₀ₚ3 fzero = vec₃ T₂ T₁ T₂
A₇₀ₚ3 (fsuc fzero) = vec₃ T₀ T₁ T₀
eqA₇₀ₚ3 : ∀ k i j → sumFin (λ l → (A₇₀ₚ3 k l) ⊗ (B₇₀ l i j)) ≡ (C₇₀ₚ3 k i j)
eqA₇₀ₚ3 fzero fzero fzero = refl
eqA₇₀ₚ3 fzero fzero (fsuc fzero) = refl
eqA₇₀ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ3 fzero (fsuc fzero) fzero = refl
eqA₇₀ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ3 (fsuc fzero) fzero fzero = refl
eqA₇₀ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₀ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₇₀ₚ3 (C₇₀ₚ3 k)) R̂₇₀ₚ3) i j ≡ (B₁₄ k i j)
eqB₇₀ₚ3 fzero fzero fzero = refl
eqB₇₀ₚ3 fzero fzero (fsuc fzero) = refl
eqB₇₀ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ3 fzero (fsuc fzero) fzero = refl
eqB₇₀ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ3 (fsuc fzero) fzero fzero = refl
eqB₇₀ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₀ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₇₀ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₇₀ₚ3 c k) ⊗ (T₇₀ k y z))) r → 10 ≤ r
hyp₇₀ₚ3 {r} ρ = V₁₄-bound r (transport-mat C₇₀ₚ3 L̂₇₀ₚ3 R̂₇₀ₚ3 B₁₄ eqB₇₀ₚ3 (to-basis C₇₀ₚ3 (leaf-coef B₇₀ A₇₀ₚ3 C₇₀ₚ3 eqA₇₀ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 48 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₇₀ₚ3 : Fin 1 → Fin 13
Sel₇₀ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₇₀ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₇₀ₚ3 q ≡ i)) → sumFin (λ k → (A₇₀ₚ3 c k) ⊗ (ω₇₀ i k)) ≡ T₀
o₇₀ₚ3 fzero .(Sel₇₀ₚ3 fzero) (fzero , refl) = refl
o₇₀ₚ3 (fsuc fzero) .(Sel₇₀ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₇₀ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₇₀ₚ3 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₇₀ (Pos 3) (Out 3) T₇₀ (suc j) p b
lf₇₀ₚ3 pos pos-inj s pick h =
  leaf′ A₇₀ₚ3 pos pos-inj (λ q → Sel₇₀ₚ3 (s q)) pick (λ c q → o₇₀ₚ3 c (Sel₇₀ₚ3 (s q)) (s q , refl)) 10 hyp₇₀ₚ3 h

--   块 4: 目标轨道 13（backtracking, 界 11）, 见证 q_l = 020001100, q_t = 000000000, s_r = 010002200（无转置）
L₇₀ₚ4 : Mat₃
L₇₀ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₇₀ₚ4 : Mat₃
R₇₀ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₇₀ₚ4 : Mat₃
L̂₇₀ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₇₀ₚ4 : Mat₃
R̂₇₀ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₇₀ₚ4 : Fin 2 → Mat₃
C₇₀ₚ4 k = (mm₃ L₇₀ₚ4 (mm₃ (B₁₃ k) R₇₀ₚ4))
A₇₀ₚ4 : Fin 2 → Fin 3 → Trit
A₇₀ₚ4 fzero = vec₃ T₀ T₀ T₂
A₇₀ₚ4 (fsuc fzero) = vec₃ T₁ T₀ T₀
eqA₇₀ₚ4 : ∀ k i j → sumFin (λ l → (A₇₀ₚ4 k l) ⊗ (B₇₀ l i j)) ≡ (C₇₀ₚ4 k i j)
eqA₇₀ₚ4 fzero fzero fzero = refl
eqA₇₀ₚ4 fzero fzero (fsuc fzero) = refl
eqA₇₀ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ4 fzero (fsuc fzero) fzero = refl
eqA₇₀ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ4 (fsuc fzero) fzero fzero = refl
eqA₇₀ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₀ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₇₀ₚ4 (C₇₀ₚ4 k)) R̂₇₀ₚ4) i j ≡ (B₁₃ k i j)
eqB₇₀ₚ4 fzero fzero fzero = refl
eqB₇₀ₚ4 fzero fzero (fsuc fzero) = refl
eqB₇₀ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ4 fzero (fsuc fzero) fzero = refl
eqB₇₀ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ4 (fsuc fzero) fzero fzero = refl
eqB₇₀ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₀ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₇₀ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₇₀ₚ4 c k) ⊗ (T₇₀ k y z))) r → 11 ≤ r
hyp₇₀ₚ4 {r} ρ = V₁₃-bound r (transport-mat C₇₀ₚ4 L̂₇₀ₚ4 R̂₇₀ₚ4 B₁₃ eqB₇₀ₚ4 (to-basis C₇₀ₚ4 (leaf-coef B₇₀ A₇₀ₚ4 C₇₀ₚ4 eqA₇₀ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 48 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₇₀ₚ4 : Fin 1 → Fin 13
Sel₇₀ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₇₀ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₇₀ₚ4 q ≡ i)) → sumFin (λ k → (A₇₀ₚ4 c k) ⊗ (ω₇₀ i k)) ≡ T₀
o₇₀ₚ4 fzero .(Sel₇₀ₚ4 fzero) (fzero , refl) = refl
o₇₀ₚ4 (fsuc fzero) .(Sel₇₀ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₇₀ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₇₀ₚ4 (s q)) → 12 ≤ m + 11 → BT 13 12 3 ω₇₀ (Pos 3) (Out 3) T₇₀ (suc j) p b
lf₇₀ₚ4 pos pos-inj s pick h =
  leaf′ A₇₀ₚ4 pos pos-inj (λ q → Sel₇₀ₚ4 (s q)) pick (λ c q → o₇₀ₚ4 c (Sel₇₀ₚ4 (s q)) (s q , refl)) 11 hyp₇₀ₚ4 h

--   块 5: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 210201101, q_t = 000000000, s_r = 122020202（无转置）
L₇₀ₚ5 : Mat₃
L₇₀ₚ5 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₇₀ₚ5 : Mat₃
R₇₀ₚ5 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₇₀ₚ5 : Mat₃
L̂₇₀ₚ5 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₇₀ₚ5 : Mat₃
R̂₇₀ₚ5 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₇₀ₚ5 : Fin 2 → Mat₃
C₇₀ₚ5 k = (mm₃ L₇₀ₚ5 (mm₃ (B₁₄ k) R₇₀ₚ5))
A₇₀ₚ5 : Fin 2 → Fin 3 → Trit
A₇₀ₚ5 fzero = vec₃ T₁ T₂ T₂
A₇₀ₚ5 (fsuc fzero) = vec₃ T₁ T₀ T₀
eqA₇₀ₚ5 : ∀ k i j → sumFin (λ l → (A₇₀ₚ5 k l) ⊗ (B₇₀ l i j)) ≡ (C₇₀ₚ5 k i j)
eqA₇₀ₚ5 fzero fzero fzero = refl
eqA₇₀ₚ5 fzero fzero (fsuc fzero) = refl
eqA₇₀ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ5 fzero (fsuc fzero) fzero = refl
eqA₇₀ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ5 (fsuc fzero) fzero fzero = refl
eqA₇₀ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₀ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₇₀ₚ5 (C₇₀ₚ5 k)) R̂₇₀ₚ5) i j ≡ (B₁₄ k i j)
eqB₇₀ₚ5 fzero fzero fzero = refl
eqB₇₀ₚ5 fzero fzero (fsuc fzero) = refl
eqB₇₀ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ5 fzero (fsuc fzero) fzero = refl
eqB₇₀ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ5 (fsuc fzero) fzero fzero = refl
eqB₇₀ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₀ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₇₀ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₇₀ₚ5 c k) ⊗ (T₇₀ k y z))) r → 10 ≤ r
hyp₇₀ₚ5 {r} ρ = V₁₄-bound r (transport-mat C₇₀ₚ5 L̂₇₀ₚ5 R̂₇₀ₚ5 B₁₄ eqB₇₀ₚ5 (to-basis C₇₀ₚ5 (leaf-coef B₇₀ A₇₀ₚ5 C₇₀ₚ5 eqA₇₀ₚ5 ρ)))

--   这一块的叶子用到的候选编号（升序）[5], 叶子 24 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₇₀ₚ5 : Fin 1 → Fin 13
Sel₇₀ₚ5 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
o₇₀ₚ5 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₇₀ₚ5 q ≡ i)) → sumFin (λ k → (A₇₀ₚ5 c k) ⊗ (ω₇₀ i k)) ≡ T₀
o₇₀ₚ5 fzero .(Sel₇₀ₚ5 fzero) (fzero , refl) = refl
o₇₀ₚ5 (fsuc fzero) .(Sel₇₀ₚ5 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₇₀ₚ5 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₇₀ₚ5 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₇₀ (Pos 3) (Out 3) T₇₀ (suc j) p b
lf₇₀ₚ5 pos pos-inj s pick h =
  leaf′ A₇₀ₚ5 pos pos-inj (λ q → Sel₇₀ₚ5 (s q)) pick (λ c q → o₇₀ₚ5 c (Sel₇₀ₚ5 (s q)) (s q , refl)) 10 hyp₇₀ₚ5 h

--   块 6: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 210101201, q_t = 000000000, s_r = 212020102（无转置）
L₇₀ₚ6 : Mat₃
L₇₀ₚ6 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₇₀ₚ6 : Mat₃
R₇₀ₚ6 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₇₀ₚ6 : Mat₃
L̂₇₀ₚ6 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₇₀ₚ6 : Mat₃
R̂₇₀ₚ6 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₇₀ₚ6 : Fin 2 → Mat₃
C₇₀ₚ6 k = (mm₃ L₇₀ₚ6 (mm₃ (B₁₄ k) R₇₀ₚ6))
A₇₀ₚ6 : Fin 2 → Fin 3 → Trit
A₇₀ₚ6 fzero = vec₃ T₁ T₂ T₁
A₇₀ₚ6 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₇₀ₚ6 : ∀ k i j → sumFin (λ l → (A₇₀ₚ6 k l) ⊗ (B₇₀ l i j)) ≡ (C₇₀ₚ6 k i j)
eqA₇₀ₚ6 fzero fzero fzero = refl
eqA₇₀ₚ6 fzero fzero (fsuc fzero) = refl
eqA₇₀ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ6 fzero (fsuc fzero) fzero = refl
eqA₇₀ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ6 (fsuc fzero) fzero fzero = refl
eqA₇₀ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₀ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₇₀ₚ6 (C₇₀ₚ6 k)) R̂₇₀ₚ6) i j ≡ (B₁₄ k i j)
eqB₇₀ₚ6 fzero fzero fzero = refl
eqB₇₀ₚ6 fzero fzero (fsuc fzero) = refl
eqB₇₀ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ6 fzero (fsuc fzero) fzero = refl
eqB₇₀ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ6 (fsuc fzero) fzero fzero = refl
eqB₇₀ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₀ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₇₀ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₇₀ₚ6 c k) ⊗ (T₇₀ k y z))) r → 10 ≤ r
hyp₇₀ₚ6 {r} ρ = V₁₄-bound r (transport-mat C₇₀ₚ6 L̂₇₀ₚ6 R̂₇₀ₚ6 B₁₄ eqB₇₀ₚ6 (to-basis C₇₀ₚ6 (leaf-coef B₇₀ A₇₀ₚ6 C₇₀ₚ6 eqA₇₀ₚ6 ρ)))

--   这一块的叶子用到的候选编号（升序）[6], 叶子 12 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₇₀ₚ6 : Fin 1 → Fin 13
Sel₇₀ₚ6 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
o₇₀ₚ6 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₇₀ₚ6 q ≡ i)) → sumFin (λ k → (A₇₀ₚ6 c k) ⊗ (ω₇₀ i k)) ≡ T₀
o₇₀ₚ6 fzero .(Sel₇₀ₚ6 fzero) (fzero , refl) = refl
o₇₀ₚ6 (fsuc fzero) .(Sel₇₀ₚ6 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₇₀ₚ6 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₇₀ₚ6 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₇₀ (Pos 3) (Out 3) T₇₀ (suc j) p b
lf₇₀ₚ6 pos pos-inj s pick h =
  leaf′ A₇₀ₚ6 pos pos-inj (λ q → Sel₇₀ₚ6 (s q)) pick (λ c q → o₇₀ₚ6 c (Sel₇₀ₚ6 (s q)) (s q , refl)) 10 hyp₇₀ₚ6 h

--   块 7: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 110001210, q_t = 000000000, s_r = 002220120（无转置）
L₇₀ₚ7 : Mat₃
L₇₀ₚ7 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₇₀ₚ7 : Mat₃
R₇₀ₚ7 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₇₀ₚ7 : Mat₃
L̂₇₀ₚ7 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₇₀ₚ7 : Mat₃
R̂₇₀ₚ7 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₇₀ₚ7 : Fin 2 → Mat₃
C₇₀ₚ7 k = (mm₃ L₇₀ₚ7 (mm₃ (B₁₆ k) R₇₀ₚ7))
A₇₀ₚ7 : Fin 2 → Fin 3 → Trit
A₇₀ₚ7 fzero = vec₃ T₂ T₂ T₀
A₇₀ₚ7 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₇₀ₚ7 : ∀ k i j → sumFin (λ l → (A₇₀ₚ7 k l) ⊗ (B₇₀ l i j)) ≡ (C₇₀ₚ7 k i j)
eqA₇₀ₚ7 fzero fzero fzero = refl
eqA₇₀ₚ7 fzero fzero (fsuc fzero) = refl
eqA₇₀ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ7 fzero (fsuc fzero) fzero = refl
eqA₇₀ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ7 (fsuc fzero) fzero fzero = refl
eqA₇₀ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₀ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₇₀ₚ7 (C₇₀ₚ7 k)) R̂₇₀ₚ7) i j ≡ (B₁₆ k i j)
eqB₇₀ₚ7 fzero fzero fzero = refl
eqB₇₀ₚ7 fzero fzero (fsuc fzero) = refl
eqB₇₀ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ7 fzero (fsuc fzero) fzero = refl
eqB₇₀ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ7 (fsuc fzero) fzero fzero = refl
eqB₇₀ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₀ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₇₀ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₇₀ₚ7 c k) ⊗ (T₇₀ k y z))) r → 11 ≤ r
hyp₇₀ₚ7 {r} ρ = V₁₆-bound r (transport-mat C₇₀ₚ7 L̂₇₀ₚ7 R̂₇₀ₚ7 B₁₆ eqB₇₀ₚ7 (to-basis C₇₀ₚ7 (leaf-coef B₇₀ A₇₀ₚ7 C₇₀ₚ7 eqA₇₀ₚ7 ρ)))


--   块 8: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 001210221, q_t = 000000000, s_r = 210212220（无转置）
L₇₀ₚ8 : Mat₃
L₇₀ₚ8 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₇₀ₚ8 : Mat₃
R₇₀ₚ8 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₇₀ₚ8 : Mat₃
L̂₇₀ₚ8 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₇₀ₚ8 : Mat₃
R̂₇₀ₚ8 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₇₀ₚ8 : Fin 2 → Mat₃
C₇₀ₚ8 k = (mm₃ L₇₀ₚ8 (mm₃ (B₁₄ k) R₇₀ₚ8))
A₇₀ₚ8 : Fin 2 → Fin 3 → Trit
A₇₀ₚ8 fzero = vec₃ T₂ T₂ T₀
A₇₀ₚ8 (fsuc fzero) = vec₃ T₁ T₂ T₁
eqA₇₀ₚ8 : ∀ k i j → sumFin (λ l → (A₇₀ₚ8 k l) ⊗ (B₇₀ l i j)) ≡ (C₇₀ₚ8 k i j)
eqA₇₀ₚ8 fzero fzero fzero = refl
eqA₇₀ₚ8 fzero fzero (fsuc fzero) = refl
eqA₇₀ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ8 fzero (fsuc fzero) fzero = refl
eqA₇₀ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ8 (fsuc fzero) fzero fzero = refl
eqA₇₀ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₀ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₇₀ₚ8 (C₇₀ₚ8 k)) R̂₇₀ₚ8) i j ≡ (B₁₄ k i j)
eqB₇₀ₚ8 fzero fzero fzero = refl
eqB₇₀ₚ8 fzero fzero (fsuc fzero) = refl
eqB₇₀ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ8 fzero (fsuc fzero) fzero = refl
eqB₇₀ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ8 (fsuc fzero) fzero fzero = refl
eqB₇₀ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₀ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₇₀ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₇₀ₚ8 c k) ⊗ (T₇₀ k y z))) r → 10 ≤ r
hyp₇₀ₚ8 {r} ρ = V₁₄-bound r (transport-mat C₇₀ₚ8 L̂₇₀ₚ8 R̂₇₀ₚ8 B₁₄ eqB₇₀ₚ8 (to-basis C₇₀ₚ8 (leaf-coef B₇₀ A₇₀ₚ8 C₇₀ₚ8 eqA₇₀ₚ8 ρ)))

--   这一块的叶子用到的候选编号（升序）[8], 叶子 6 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₇₀ₚ8 : Fin 1 → Fin 13
Sel₇₀ₚ8 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
o₇₀ₚ8 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₇₀ₚ8 q ≡ i)) → sumFin (λ k → (A₇₀ₚ8 c k) ⊗ (ω₇₀ i k)) ≡ T₀
o₇₀ₚ8 fzero .(Sel₇₀ₚ8 fzero) (fzero , refl) = refl
o₇₀ₚ8 (fsuc fzero) .(Sel₇₀ₚ8 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₇₀ₚ8 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₇₀ₚ8 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₇₀ (Pos 3) (Out 3) T₇₀ (suc j) p b
lf₇₀ₚ8 pos pos-inj s pick h =
  leaf′ A₇₀ₚ8 pos pos-inj (λ q → Sel₇₀ₚ8 (s q)) pick (λ c q → o₇₀ₚ8 c (Sel₇₀ₚ8 (s q)) (s q , refl)) 10 hyp₇₀ₚ8 h

--   块 9: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 001210111, q_t = 000000000, s_r = 120122220（无转置）
L₇₀ₚ9 : Mat₃
L₇₀ₚ9 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₇₀ₚ9 : Mat₃
R₇₀ₚ9 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₇₀ₚ9 : Mat₃
L̂₇₀ₚ9 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₇₀ₚ9 : Mat₃
R̂₇₀ₚ9 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₇₀ₚ9 : Fin 2 → Mat₃
C₇₀ₚ9 k = (mm₃ L₇₀ₚ9 (mm₃ (B₁₄ k) R₇₀ₚ9))
A₇₀ₚ9 : Fin 2 → Fin 3 → Trit
A₇₀ₚ9 fzero = vec₃ T₂ T₂ T₀
A₇₀ₚ9 (fsuc fzero) = vec₃ T₂ T₁ T₁
eqA₇₀ₚ9 : ∀ k i j → sumFin (λ l → (A₇₀ₚ9 k l) ⊗ (B₇₀ l i j)) ≡ (C₇₀ₚ9 k i j)
eqA₇₀ₚ9 fzero fzero fzero = refl
eqA₇₀ₚ9 fzero fzero (fsuc fzero) = refl
eqA₇₀ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ9 fzero (fsuc fzero) fzero = refl
eqA₇₀ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ9 (fsuc fzero) fzero fzero = refl
eqA₇₀ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₀ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₇₀ₚ9 (C₇₀ₚ9 k)) R̂₇₀ₚ9) i j ≡ (B₁₄ k i j)
eqB₇₀ₚ9 fzero fzero fzero = refl
eqB₇₀ₚ9 fzero fzero (fsuc fzero) = refl
eqB₇₀ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ9 fzero (fsuc fzero) fzero = refl
eqB₇₀ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ9 (fsuc fzero) fzero fzero = refl
eqB₇₀ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₀ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₇₀ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₇₀ₚ9 c k) ⊗ (T₇₀ k y z))) r → 10 ≤ r
hyp₇₀ₚ9 {r} ρ = V₁₄-bound r (transport-mat C₇₀ₚ9 L̂₇₀ₚ9 R̂₇₀ₚ9 B₁₄ eqB₇₀ₚ9 (to-basis C₇₀ₚ9 (leaf-coef B₇₀ A₇₀ₚ9 C₇₀ₚ9 eqA₇₀ₚ9 ρ)))


--   块 10: 目标轨道 15（flatten, 界 9）, 见证 q_l = 221111210, q_t = 000000000, s_r = 220212122（无转置）
L₇₀ₚ10 : Mat₃
L₇₀ₚ10 i j = ((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₇₀ₚ10 : Mat₃
R₇₀ₚ10 i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₇₀ₚ10 : Mat₃
L̂₇₀ₚ10 i j = ((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₇₀ₚ10 : Mat₃
R̂₇₀ₚ10 i j = ((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₇₀ₚ10 : Fin 2 → Mat₃
C₇₀ₚ10 k = (mm₃ L₇₀ₚ10 (mm₃ (B₁₅ k) R₇₀ₚ10))
A₇₀ₚ10 : Fin 2 → Fin 3 → Trit
A₇₀ₚ10 fzero = vec₃ T₁ T₂ T₀
A₇₀ₚ10 (fsuc fzero) = vec₃ T₂ T₁ T₂
eqA₇₀ₚ10 : ∀ k i j → sumFin (λ l → (A₇₀ₚ10 k l) ⊗ (B₇₀ l i j)) ≡ (C₇₀ₚ10 k i j)
eqA₇₀ₚ10 fzero fzero fzero = refl
eqA₇₀ₚ10 fzero fzero (fsuc fzero) = refl
eqA₇₀ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ10 fzero (fsuc fzero) fzero = refl
eqA₇₀ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ10 (fsuc fzero) fzero fzero = refl
eqA₇₀ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₀ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₇₀ₚ10 (C₇₀ₚ10 k)) R̂₇₀ₚ10) i j ≡ (B₁₅ k i j)
eqB₇₀ₚ10 fzero fzero fzero = refl
eqB₇₀ₚ10 fzero fzero (fsuc fzero) = refl
eqB₇₀ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ10 fzero (fsuc fzero) fzero = refl
eqB₇₀ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ10 (fsuc fzero) fzero fzero = refl
eqB₇₀ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₀ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₇₀ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₇₀ₚ10 c k) ⊗ (T₇₀ k y z))) r → 9 ≤ r
hyp₇₀ₚ10 {r} ρ = V₁₅-bound r (transport-mat C₇₀ₚ10 L̂₇₀ₚ10 R̂₇₀ₚ10 B₁₅ eqB₇₀ₚ10 (to-basis C₇₀ₚ10 (leaf-coef B₇₀ A₇₀ₚ10 C₇₀ₚ10 eqA₇₀ₚ10 ρ)))


--   块 11: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 211001110, q_t = 000000000, s_r = 222120220（无转置）
L₇₀ₚ11 : Mat₃
L₇₀ₚ11 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₇₀ₚ11 : Mat₃
R₇₀ₚ11 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₇₀ₚ11 : Mat₃
L̂₇₀ₚ11 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₇₀ₚ11 : Mat₃
R̂₇₀ₚ11 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₇₀ₚ11 : Fin 2 → Mat₃
C₇₀ₚ11 k = (mm₃ L₇₀ₚ11 (mm₃ (B₁₆ k) R₇₀ₚ11))
A₇₀ₚ11 : Fin 2 → Fin 3 → Trit
A₇₀ₚ11 fzero = vec₃ T₁ T₂ T₀
A₇₀ₚ11 (fsuc fzero) = vec₃ T₂ T₂ T₁
eqA₇₀ₚ11 : ∀ k i j → sumFin (λ l → (A₇₀ₚ11 k l) ⊗ (B₇₀ l i j)) ≡ (C₇₀ₚ11 k i j)
eqA₇₀ₚ11 fzero fzero fzero = refl
eqA₇₀ₚ11 fzero fzero (fsuc fzero) = refl
eqA₇₀ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ11 fzero (fsuc fzero) fzero = refl
eqA₇₀ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ11 (fsuc fzero) fzero fzero = refl
eqA₇₀ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₀ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₇₀ₚ11 (C₇₀ₚ11 k)) R̂₇₀ₚ11) i j ≡ (B₁₆ k i j)
eqB₇₀ₚ11 fzero fzero fzero = refl
eqB₇₀ₚ11 fzero fzero (fsuc fzero) = refl
eqB₇₀ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ11 fzero (fsuc fzero) fzero = refl
eqB₇₀ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ11 (fsuc fzero) fzero fzero = refl
eqB₇₀ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₀ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₇₀ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₇₀ₚ11 c k) ⊗ (T₇₀ k y z))) r → 11 ≤ r
hyp₇₀ₚ11 {r} ρ = V₁₆-bound r (transport-mat C₇₀ₚ11 L̂₇₀ₚ11 R̂₇₀ₚ11 B₁₆ eqB₇₀ₚ11 (to-basis C₇₀ₚ11 (leaf-coef B₇₀ A₇₀ₚ11 C₇₀ₚ11 eqA₇₀ₚ11 ρ)))


--   块 12: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 121001110, q_t = 000000000, s_r = 221210220（无转置）
L₇₀ₚ12 : Mat₃
L₇₀ₚ12 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₇₀ₚ12 : Mat₃
R₇₀ₚ12 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₇₀ₚ12 : Mat₃
L̂₇₀ₚ12 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₇₀ₚ12 : Mat₃
R̂₇₀ₚ12 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₇₀ₚ12 : Fin 2 → Mat₃
C₇₀ₚ12 k = (mm₃ L₇₀ₚ12 (mm₃ (B₁₆ k) R₇₀ₚ12))
A₇₀ₚ12 : Fin 2 → Fin 3 → Trit
A₇₀ₚ12 fzero = vec₃ T₂ T₁ T₀
A₇₀ₚ12 (fsuc fzero) = vec₃ T₂ T₂ T₂
eqA₇₀ₚ12 : ∀ k i j → sumFin (λ l → (A₇₀ₚ12 k l) ⊗ (B₇₀ l i j)) ≡ (C₇₀ₚ12 k i j)
eqA₇₀ₚ12 fzero fzero fzero = refl
eqA₇₀ₚ12 fzero fzero (fsuc fzero) = refl
eqA₇₀ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ12 fzero (fsuc fzero) fzero = refl
eqA₇₀ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ12 (fsuc fzero) fzero fzero = refl
eqA₇₀ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₀ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₇₀ₚ12 (C₇₀ₚ12 k)) R̂₇₀ₚ12) i j ≡ (B₁₆ k i j)
eqB₇₀ₚ12 fzero fzero fzero = refl
eqB₇₀ₚ12 fzero fzero (fsuc fzero) = refl
eqB₇₀ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ12 fzero (fsuc fzero) fzero = refl
eqB₇₀ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ12 (fsuc fzero) fzero fzero = refl
eqB₇₀ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₀ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₇₀ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₇₀ₚ12 c k) ⊗ (T₇₀ k y z))) r → 11 ≤ r
hyp₇₀ₚ12 {r} ρ = V₁₆-bound r (transport-mat C₇₀ₚ12 L̂₇₀ₚ12 R̂₇₀ₚ12 B₁₆ eqB₇₀ₚ12 (to-basis C₇₀ₚ12 (leaf-coef B₇₀ A₇₀ₚ12 C₇₀ₚ12 eqA₇₀ₚ12 ρ)))


-- 叶子（636 片: 直线 0、平面 636）: 路径、mask 选中的格（证书从最早的一格数起; 内核的 path-nth 从最新数起, 所以格取 n−1−格）
--   叶 0: 路径 (0, 0, 0), 选格 [0, 1, 2], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ0 : Fin 3 → Fin 1
s₇₀ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1: 路径 (1), 选格 [0], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ1 : Fin 1 → Fin 1
s₇₀ₗ1 = (λ { fzero → fzero })

--   叶 2: 路径 (2, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ2 : Fin 3 → Fin 1
s₇₀ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 3: 路径 (2, 1), 选格 [1], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ3 : Fin 1 → Fin 1
s₇₀ₗ3 = (λ { fzero → fzero })

--   叶 4: 路径 (2, 2), 选格 [0, 1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ4 : Fin 2 → Fin 1
s₇₀ₗ4 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 5: 路径 (3, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ5 : Fin 3 → Fin 1
s₇₀ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 6: 路径 (3, 1), 选格 [1], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ6 : Fin 1 → Fin 1
s₇₀ₗ6 = (λ { fzero → fzero })

--   叶 7: 路径 (3, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ7 : Fin 3 → Fin 1
s₇₀ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 8: 路径 (3, 2, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ8 : Fin 1 → Fin 1
s₇₀ₗ8 = (λ { fzero → fzero })

--   叶 9: 路径 (3, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ9 : Fin 2 → Fin 1
s₇₀ₗ9 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 10: 路径 (3, 3), 选格 [0, 1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ10 : Fin 2 → Fin 1
s₇₀ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 11: 路径 (4), 选格 [0], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ11 : Fin 1 → Fin 1
s₇₀ₗ11 = (λ { fzero → fzero })

--   叶 12: 路径 (5, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ12 : Fin 3 → Fin 1
s₇₀ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 13: 路径 (5, 1), 选格 [1], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ13 : Fin 1 → Fin 1
s₇₀ₗ13 = (λ { fzero → fzero })

--   叶 14: 路径 (5, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ14 : Fin 3 → Fin 1
s₇₀ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 15: 路径 (5, 2, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ15 : Fin 1 → Fin 1
s₇₀ₗ15 = (λ { fzero → fzero })

--   叶 16: 路径 (5, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ16 : Fin 2 → Fin 1
s₇₀ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 17: 路径 (5, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ17 : Fin 3 → Fin 1
s₇₀ₗ17 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 18: 路径 (5, 3, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ18 : Fin 1 → Fin 1
s₇₀ₗ18 = (λ { fzero → fzero })

--   叶 19: 路径 (5, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ19 : Fin 3 → Fin 1
s₇₀ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 20: 路径 (5, 3, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ20 : Fin 1 → Fin 1
s₇₀ₗ20 = (λ { fzero → fzero })

--   叶 21: 路径 (5, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ21 : Fin 2 → Fin 1
s₇₀ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 22: 路径 (5, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ22 : Fin 2 → Fin 1
s₇₀ₗ22 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 23: 路径 (5, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ23 : Fin 1 → Fin 1
s₇₀ₗ23 = (λ { fzero → fzero })

--   叶 24: 路径 (5, 5), 选格 [0, 1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ24 : Fin 2 → Fin 1
s₇₀ₗ24 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 25: 路径 (6, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ25 : Fin 3 → Fin 1
s₇₀ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 26: 路径 (6, 1), 选格 [1], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ26 : Fin 1 → Fin 1
s₇₀ₗ26 = (λ { fzero → fzero })

--   叶 27: 路径 (6, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ27 : Fin 3 → Fin 1
s₇₀ₗ27 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 28: 路径 (6, 2, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ28 : Fin 1 → Fin 1
s₇₀ₗ28 = (λ { fzero → fzero })

--   叶 29: 路径 (6, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ29 : Fin 2 → Fin 1
s₇₀ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 30: 路径 (6, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ30 : Fin 3 → Fin 1
s₇₀ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 31: 路径 (6, 3, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ31 : Fin 1 → Fin 1
s₇₀ₗ31 = (λ { fzero → fzero })

--   叶 32: 路径 (6, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ32 : Fin 3 → Fin 1
s₇₀ₗ32 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 33: 路径 (6, 3, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ33 : Fin 1 → Fin 1
s₇₀ₗ33 = (λ { fzero → fzero })

--   叶 34: 路径 (6, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ34 : Fin 2 → Fin 1
s₇₀ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 35: 路径 (6, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ35 : Fin 2 → Fin 1
s₇₀ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 36: 路径 (6, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ36 : Fin 1 → Fin 1
s₇₀ₗ36 = (λ { fzero → fzero })

--   叶 37: 路径 (6, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ37 : Fin 3 → Fin 1
s₇₀ₗ37 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 38: 路径 (6, 5, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ38 : Fin 1 → Fin 1
s₇₀ₗ38 = (λ { fzero → fzero })

--   叶 39: 路径 (6, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ39 : Fin 3 → Fin 1
s₇₀ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 40: 路径 (6, 5, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ40 : Fin 1 → Fin 1
s₇₀ₗ40 = (λ { fzero → fzero })

--   叶 41: 路径 (6, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ41 : Fin 2 → Fin 1
s₇₀ₗ41 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 42: 路径 (6, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ42 : Fin 3 → Fin 1
s₇₀ₗ42 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 43: 路径 (6, 5, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ43 : Fin 1 → Fin 1
s₇₀ₗ43 = (λ { fzero → fzero })

--   叶 44: 路径 (6, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ44 : Fin 3 → Fin 1
s₇₀ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 45: 路径 (6, 5, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ45 : Fin 1 → Fin 1
s₇₀ₗ45 = (λ { fzero → fzero })

--   叶 46: 路径 (6, 5, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ46 : Fin 2 → Fin 1
s₇₀ₗ46 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 47: 路径 (6, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ47 : Fin 2 → Fin 1
s₇₀ₗ47 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 48: 路径 (6, 5, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ48 : Fin 1 → Fin 1
s₇₀ₗ48 = (λ { fzero → fzero })

--   叶 49: 路径 (6, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ49 : Fin 2 → Fin 1
s₇₀ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 50: 路径 (6, 6), 选格 [0, 1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ50 : Fin 2 → Fin 1
s₇₀ₗ50 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 51: 路径 (7), 选格 [0], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₇₀ₗ51 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₇₀ₚ7 c k) ⊗ (ω₇₀ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₇₀ₗ51 fzero fzero = refl
orth₇₀ₗ51 (fsuc fzero) fzero = refl

--   叶 52: 路径 (8, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ52 : Fin 3 → Fin 1
s₇₀ₗ52 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 53: 路径 (8, 1), 选格 [1], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ53 : Fin 1 → Fin 1
s₇₀ₗ53 = (λ { fzero → fzero })

--   叶 54: 路径 (8, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ54 : Fin 3 → Fin 1
s₇₀ₗ54 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 55: 路径 (8, 2, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ55 : Fin 1 → Fin 1
s₇₀ₗ55 = (λ { fzero → fzero })

--   叶 56: 路径 (8, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ56 : Fin 2 → Fin 1
s₇₀ₗ56 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 57: 路径 (8, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ57 : Fin 3 → Fin 1
s₇₀ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 58: 路径 (8, 3, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ58 : Fin 1 → Fin 1
s₇₀ₗ58 = (λ { fzero → fzero })

--   叶 59: 路径 (8, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ59 : Fin 3 → Fin 1
s₇₀ₗ59 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 60: 路径 (8, 3, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ60 : Fin 1 → Fin 1
s₇₀ₗ60 = (λ { fzero → fzero })

--   叶 61: 路径 (8, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ61 : Fin 2 → Fin 1
s₇₀ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 62: 路径 (8, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ62 : Fin 2 → Fin 1
s₇₀ₗ62 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 63: 路径 (8, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ63 : Fin 1 → Fin 1
s₇₀ₗ63 = (λ { fzero → fzero })

--   叶 64: 路径 (8, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ64 : Fin 3 → Fin 1
s₇₀ₗ64 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 65: 路径 (8, 5, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ65 : Fin 1 → Fin 1
s₇₀ₗ65 = (λ { fzero → fzero })

--   叶 66: 路径 (8, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ66 : Fin 3 → Fin 1
s₇₀ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 67: 路径 (8, 5, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ67 : Fin 1 → Fin 1
s₇₀ₗ67 = (λ { fzero → fzero })

--   叶 68: 路径 (8, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ68 : Fin 2 → Fin 1
s₇₀ₗ68 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 69: 路径 (8, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ69 : Fin 3 → Fin 1
s₇₀ₗ69 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 70: 路径 (8, 5, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ70 : Fin 1 → Fin 1
s₇₀ₗ70 = (λ { fzero → fzero })

--   叶 71: 路径 (8, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ71 : Fin 3 → Fin 1
s₇₀ₗ71 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 72: 路径 (8, 5, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ72 : Fin 1 → Fin 1
s₇₀ₗ72 = (λ { fzero → fzero })

--   叶 73: 路径 (8, 5, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ73 : Fin 2 → Fin 1
s₇₀ₗ73 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 74: 路径 (8, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ74 : Fin 2 → Fin 1
s₇₀ₗ74 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 75: 路径 (8, 5, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ75 : Fin 1 → Fin 1
s₇₀ₗ75 = (λ { fzero → fzero })

--   叶 76: 路径 (8, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ76 : Fin 2 → Fin 1
s₇₀ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 77: 路径 (8, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ77 : Fin 3 → Fin 1
s₇₀ₗ77 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 78: 路径 (8, 6, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ78 : Fin 1 → Fin 1
s₇₀ₗ78 = (λ { fzero → fzero })

--   叶 79: 路径 (8, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ79 : Fin 3 → Fin 1
s₇₀ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 80: 路径 (8, 6, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ80 : Fin 1 → Fin 1
s₇₀ₗ80 = (λ { fzero → fzero })

--   叶 81: 路径 (8, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ81 : Fin 2 → Fin 1
s₇₀ₗ81 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 82: 路径 (8, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ82 : Fin 3 → Fin 1
s₇₀ₗ82 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 83: 路径 (8, 6, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ83 : Fin 1 → Fin 1
s₇₀ₗ83 = (λ { fzero → fzero })

--   叶 84: 路径 (8, 6, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ84 : Fin 3 → Fin 1
s₇₀ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 85: 路径 (8, 6, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ85 : Fin 1 → Fin 1
s₇₀ₗ85 = (λ { fzero → fzero })

--   叶 86: 路径 (8, 6, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ86 : Fin 2 → Fin 1
s₇₀ₗ86 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 87: 路径 (8, 6, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ87 : Fin 2 → Fin 1
s₇₀ₗ87 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 88: 路径 (8, 6, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ88 : Fin 1 → Fin 1
s₇₀ₗ88 = (λ { fzero → fzero })

--   叶 89: 路径 (8, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ89 : Fin 3 → Fin 1
s₇₀ₗ89 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 90: 路径 (8, 6, 5, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ90 : Fin 1 → Fin 1
s₇₀ₗ90 = (λ { fzero → fzero })

--   叶 91: 路径 (8, 6, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ91 : Fin 3 → Fin 1
s₇₀ₗ91 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 92: 路径 (8, 6, 5, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ92 : Fin 1 → Fin 1
s₇₀ₗ92 = (λ { fzero → fzero })

--   叶 93: 路径 (8, 6, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ93 : Fin 2 → Fin 1
s₇₀ₗ93 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 94: 路径 (8, 6, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ94 : Fin 3 → Fin 1
s₇₀ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 95: 路径 (8, 6, 5, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ95 : Fin 1 → Fin 1
s₇₀ₗ95 = (λ { fzero → fzero })

--   叶 96: 路径 (8, 6, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ96 : Fin 3 → Fin 1
s₇₀ₗ96 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 97: 路径 (8, 6, 5, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ97 : Fin 1 → Fin 1
s₇₀ₗ97 = (λ { fzero → fzero })

--   叶 98: 路径 (8, 6, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ98 : Fin 2 → Fin 1
s₇₀ₗ98 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 99: 路径 (8, 6, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ99 : Fin 2 → Fin 1
s₇₀ₗ99 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 100: 路径 (8, 6, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ100 : Fin 1 → Fin 1
s₇₀ₗ100 = (λ { fzero → fzero })

--   叶 101: 路径 (8, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ101 : Fin 2 → Fin 1
s₇₀ₗ101 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 102: 路径 (8, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ102 : Fin 2 → Fin 1
s₇₀ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 103: 路径 (8, 7), 选格 [1], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₇₀ₗ103 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₇₀ₚ7 c k) ⊗ (ω₇₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₇₀ₗ103 fzero fzero = refl
orth₇₀ₗ103 (fsuc fzero) fzero = refl

--   叶 104: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ104 : Fin 2 → Fin 1
s₇₀ₗ104 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 105: 路径 (9, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ105 : Fin 3 → Fin 1
s₇₀ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 106: 路径 (9, 1), 选格 [1], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ106 : Fin 1 → Fin 1
s₇₀ₗ106 = (λ { fzero → fzero })

--   叶 107: 路径 (9, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ107 : Fin 3 → Fin 1
s₇₀ₗ107 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 108: 路径 (9, 2, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ108 : Fin 1 → Fin 1
s₇₀ₗ108 = (λ { fzero → fzero })

--   叶 109: 路径 (9, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ109 : Fin 2 → Fin 1
s₇₀ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 110: 路径 (9, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ110 : Fin 3 → Fin 1
s₇₀ₗ110 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 111: 路径 (9, 3, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ111 : Fin 1 → Fin 1
s₇₀ₗ111 = (λ { fzero → fzero })

--   叶 112: 路径 (9, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ112 : Fin 3 → Fin 1
s₇₀ₗ112 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 113: 路径 (9, 3, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ113 : Fin 1 → Fin 1
s₇₀ₗ113 = (λ { fzero → fzero })

--   叶 114: 路径 (9, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ114 : Fin 2 → Fin 1
s₇₀ₗ114 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 115: 路径 (9, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ115 : Fin 2 → Fin 1
s₇₀ₗ115 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 116: 路径 (9, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ116 : Fin 1 → Fin 1
s₇₀ₗ116 = (λ { fzero → fzero })

--   叶 117: 路径 (9, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ117 : Fin 3 → Fin 1
s₇₀ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 118: 路径 (9, 5, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ118 : Fin 1 → Fin 1
s₇₀ₗ118 = (λ { fzero → fzero })

--   叶 119: 路径 (9, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ119 : Fin 3 → Fin 1
s₇₀ₗ119 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 120: 路径 (9, 5, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ120 : Fin 1 → Fin 1
s₇₀ₗ120 = (λ { fzero → fzero })

--   叶 121: 路径 (9, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ121 : Fin 2 → Fin 1
s₇₀ₗ121 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 122: 路径 (9, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ122 : Fin 3 → Fin 1
s₇₀ₗ122 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 123: 路径 (9, 5, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ123 : Fin 1 → Fin 1
s₇₀ₗ123 = (λ { fzero → fzero })

--   叶 124: 路径 (9, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ124 : Fin 3 → Fin 1
s₇₀ₗ124 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 125: 路径 (9, 5, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ125 : Fin 1 → Fin 1
s₇₀ₗ125 = (λ { fzero → fzero })

--   叶 126: 路径 (9, 5, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ126 : Fin 2 → Fin 1
s₇₀ₗ126 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 127: 路径 (9, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ127 : Fin 2 → Fin 1
s₇₀ₗ127 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 128: 路径 (9, 5, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ128 : Fin 1 → Fin 1
s₇₀ₗ128 = (λ { fzero → fzero })

--   叶 129: 路径 (9, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ129 : Fin 2 → Fin 1
s₇₀ₗ129 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 130: 路径 (9, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ130 : Fin 3 → Fin 1
s₇₀ₗ130 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 131: 路径 (9, 6, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ131 : Fin 1 → Fin 1
s₇₀ₗ131 = (λ { fzero → fzero })

--   叶 132: 路径 (9, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ132 : Fin 3 → Fin 1
s₇₀ₗ132 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 133: 路径 (9, 6, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ133 : Fin 1 → Fin 1
s₇₀ₗ133 = (λ { fzero → fzero })

--   叶 134: 路径 (9, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ134 : Fin 2 → Fin 1
s₇₀ₗ134 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 135: 路径 (9, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ135 : Fin 3 → Fin 1
s₇₀ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 136: 路径 (9, 6, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ136 : Fin 1 → Fin 1
s₇₀ₗ136 = (λ { fzero → fzero })

--   叶 137: 路径 (9, 6, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ137 : Fin 3 → Fin 1
s₇₀ₗ137 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 138: 路径 (9, 6, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ138 : Fin 1 → Fin 1
s₇₀ₗ138 = (λ { fzero → fzero })

--   叶 139: 路径 (9, 6, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ139 : Fin 2 → Fin 1
s₇₀ₗ139 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 140: 路径 (9, 6, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ140 : Fin 2 → Fin 1
s₇₀ₗ140 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 141: 路径 (9, 6, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ141 : Fin 1 → Fin 1
s₇₀ₗ141 = (λ { fzero → fzero })

--   叶 142: 路径 (9, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ142 : Fin 3 → Fin 1
s₇₀ₗ142 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 143: 路径 (9, 6, 5, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ143 : Fin 1 → Fin 1
s₇₀ₗ143 = (λ { fzero → fzero })

--   叶 144: 路径 (9, 6, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ144 : Fin 3 → Fin 1
s₇₀ₗ144 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 145: 路径 (9, 6, 5, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ145 : Fin 1 → Fin 1
s₇₀ₗ145 = (λ { fzero → fzero })

--   叶 146: 路径 (9, 6, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ146 : Fin 2 → Fin 1
s₇₀ₗ146 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 147: 路径 (9, 6, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ147 : Fin 3 → Fin 1
s₇₀ₗ147 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 148: 路径 (9, 6, 5, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ148 : Fin 1 → Fin 1
s₇₀ₗ148 = (λ { fzero → fzero })

--   叶 149: 路径 (9, 6, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ149 : Fin 3 → Fin 1
s₇₀ₗ149 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 150: 路径 (9, 6, 5, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ150 : Fin 1 → Fin 1
s₇₀ₗ150 = (λ { fzero → fzero })

--   叶 151: 路径 (9, 6, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ151 : Fin 2 → Fin 1
s₇₀ₗ151 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 152: 路径 (9, 6, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ152 : Fin 2 → Fin 1
s₇₀ₗ152 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 153: 路径 (9, 6, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ153 : Fin 1 → Fin 1
s₇₀ₗ153 = (λ { fzero → fzero })

--   叶 154: 路径 (9, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ154 : Fin 2 → Fin 1
s₇₀ₗ154 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 155: 路径 (9, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ155 : Fin 2 → Fin 1
s₇₀ₗ155 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 156: 路径 (9, 7), 选格 [1], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₇₀ₗ156 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₇₀ₚ7 c k) ⊗ (ω₇₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₇₀ₗ156 fzero fzero = refl
orth₇₀ₗ156 (fsuc fzero) fzero = refl

--   叶 157: 路径 (9, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ157 : Fin 3 → Fin 1
s₇₀ₗ157 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 158: 路径 (9, 8, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ158 : Fin 1 → Fin 1
s₇₀ₗ158 = (λ { fzero → fzero })

--   叶 159: 路径 (9, 8, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ159 : Fin 3 → Fin 1
s₇₀ₗ159 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 160: 路径 (9, 8, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ160 : Fin 1 → Fin 1
s₇₀ₗ160 = (λ { fzero → fzero })

--   叶 161: 路径 (9, 8, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ161 : Fin 2 → Fin 1
s₇₀ₗ161 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 162: 路径 (9, 8, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ162 : Fin 3 → Fin 1
s₇₀ₗ162 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 163: 路径 (9, 8, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ163 : Fin 1 → Fin 1
s₇₀ₗ163 = (λ { fzero → fzero })

--   叶 164: 路径 (9, 8, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ164 : Fin 3 → Fin 1
s₇₀ₗ164 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 165: 路径 (9, 8, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ165 : Fin 1 → Fin 1
s₇₀ₗ165 = (λ { fzero → fzero })

--   叶 166: 路径 (9, 8, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ166 : Fin 2 → Fin 1
s₇₀ₗ166 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 167: 路径 (9, 8, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ167 : Fin 2 → Fin 1
s₇₀ₗ167 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 168: 路径 (9, 8, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ168 : Fin 1 → Fin 1
s₇₀ₗ168 = (λ { fzero → fzero })

--   叶 169: 路径 (9, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ169 : Fin 3 → Fin 1
s₇₀ₗ169 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 170: 路径 (9, 8, 5, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ170 : Fin 1 → Fin 1
s₇₀ₗ170 = (λ { fzero → fzero })

--   叶 171: 路径 (9, 8, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ171 : Fin 3 → Fin 1
s₇₀ₗ171 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 172: 路径 (9, 8, 5, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ172 : Fin 1 → Fin 1
s₇₀ₗ172 = (λ { fzero → fzero })

--   叶 173: 路径 (9, 8, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ173 : Fin 2 → Fin 1
s₇₀ₗ173 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 174: 路径 (9, 8, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ174 : Fin 3 → Fin 1
s₇₀ₗ174 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 175: 路径 (9, 8, 5, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ175 : Fin 1 → Fin 1
s₇₀ₗ175 = (λ { fzero → fzero })

--   叶 176: 路径 (9, 8, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ176 : Fin 3 → Fin 1
s₇₀ₗ176 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 177: 路径 (9, 8, 5, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ177 : Fin 1 → Fin 1
s₇₀ₗ177 = (λ { fzero → fzero })

--   叶 178: 路径 (9, 8, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ178 : Fin 2 → Fin 1
s₇₀ₗ178 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 179: 路径 (9, 8, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ179 : Fin 2 → Fin 1
s₇₀ₗ179 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 180: 路径 (9, 8, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ180 : Fin 1 → Fin 1
s₇₀ₗ180 = (λ { fzero → fzero })

--   叶 181: 路径 (9, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ181 : Fin 2 → Fin 1
s₇₀ₗ181 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 182: 路径 (9, 8, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ182 : Fin 3 → Fin 1
s₇₀ₗ182 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 183: 路径 (9, 8, 6, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ183 : Fin 1 → Fin 1
s₇₀ₗ183 = (λ { fzero → fzero })

--   叶 184: 路径 (9, 8, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ184 : Fin 3 → Fin 1
s₇₀ₗ184 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 185: 路径 (9, 8, 6, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ185 : Fin 1 → Fin 1
s₇₀ₗ185 = (λ { fzero → fzero })

--   叶 186: 路径 (9, 8, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ186 : Fin 2 → Fin 1
s₇₀ₗ186 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 187: 路径 (9, 8, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ187 : Fin 3 → Fin 1
s₇₀ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 188: 路径 (9, 8, 6, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ188 : Fin 1 → Fin 1
s₇₀ₗ188 = (λ { fzero → fzero })

--   叶 189: 路径 (9, 8, 6, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ189 : Fin 3 → Fin 1
s₇₀ₗ189 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 190: 路径 (9, 8, 6, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ190 : Fin 1 → Fin 1
s₇₀ₗ190 = (λ { fzero → fzero })

--   叶 191: 路径 (9, 8, 6, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ191 : Fin 2 → Fin 1
s₇₀ₗ191 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 192: 路径 (9, 8, 6, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ192 : Fin 2 → Fin 1
s₇₀ₗ192 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 193: 路径 (9, 8, 6, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ193 : Fin 1 → Fin 1
s₇₀ₗ193 = (λ { fzero → fzero })

--   叶 194: 路径 (9, 8, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ194 : Fin 3 → Fin 1
s₇₀ₗ194 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 195: 路径 (9, 8, 6, 5, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ195 : Fin 1 → Fin 1
s₇₀ₗ195 = (λ { fzero → fzero })

--   叶 196: 路径 (9, 8, 6, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ196 : Fin 3 → Fin 1
s₇₀ₗ196 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 197: 路径 (9, 8, 6, 5, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ197 : Fin 1 → Fin 1
s₇₀ₗ197 = (λ { fzero → fzero })

--   叶 198: 路径 (9, 8, 6, 5, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ198 : Fin 2 → Fin 1
s₇₀ₗ198 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 199: 路径 (9, 8, 6, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ199 : Fin 3 → Fin 1
s₇₀ₗ199 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 200: 路径 (9, 8, 6, 5, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ200 : Fin 1 → Fin 1
s₇₀ₗ200 = (λ { fzero → fzero })

--   叶 201: 路径 (9, 8, 6, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ201 : Fin 3 → Fin 1
s₇₀ₗ201 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 202: 路径 (9, 8, 6, 5, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ202 : Fin 1 → Fin 1
s₇₀ₗ202 = (λ { fzero → fzero })

--   叶 203: 路径 (9, 8, 6, 5, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ203 : Fin 2 → Fin 1
s₇₀ₗ203 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 204: 路径 (9, 8, 6, 5, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ204 : Fin 2 → Fin 1
s₇₀ₗ204 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 205: 路径 (9, 8, 6, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ205 : Fin 1 → Fin 1
s₇₀ₗ205 = (λ { fzero → fzero })

--   叶 206: 路径 (9, 8, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ206 : Fin 2 → Fin 1
s₇₀ₗ206 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 207: 路径 (9, 8, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ207 : Fin 2 → Fin 1
s₇₀ₗ207 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 208: 路径 (9, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₇₀ₗ208 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₇₀ₚ7 c k) ⊗ (ω₇₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₇₀ₗ208 fzero fzero = refl
orth₇₀ₗ208 (fsuc fzero) fzero = refl

--   叶 209: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ209 : Fin 2 → Fin 1
s₇₀ₗ209 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 210: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
orth₇₀ₗ210 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₇₀ₚ9 c k) ⊗ (ω₇₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₇₀ₗ210 fzero fzero = refl
orth₇₀ₗ210 fzero (fsuc fzero) = refl
orth₇₀ₗ210 (fsuc fzero) fzero = refl
orth₇₀ₗ210 (fsuc fzero) (fsuc fzero) = refl

--   叶 211: 路径 (10, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ211 : Fin 3 → Fin 1
s₇₀ₗ211 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 212: 路径 (10, 1), 选格 [1], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ212 : Fin 1 → Fin 1
s₇₀ₗ212 = (λ { fzero → fzero })

--   叶 213: 路径 (10, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ213 : Fin 3 → Fin 1
s₇₀ₗ213 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 214: 路径 (10, 2, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ214 : Fin 1 → Fin 1
s₇₀ₗ214 = (λ { fzero → fzero })

--   叶 215: 路径 (10, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ215 : Fin 2 → Fin 1
s₇₀ₗ215 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 216: 路径 (10, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ216 : Fin 3 → Fin 1
s₇₀ₗ216 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 217: 路径 (10, 3, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ217 : Fin 1 → Fin 1
s₇₀ₗ217 = (λ { fzero → fzero })

--   叶 218: 路径 (10, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ218 : Fin 3 → Fin 1
s₇₀ₗ218 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 219: 路径 (10, 3, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ219 : Fin 1 → Fin 1
s₇₀ₗ219 = (λ { fzero → fzero })

--   叶 220: 路径 (10, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ220 : Fin 2 → Fin 1
s₇₀ₗ220 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 221: 路径 (10, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ221 : Fin 2 → Fin 1
s₇₀ₗ221 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 222: 路径 (10, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ222 : Fin 1 → Fin 1
s₇₀ₗ222 = (λ { fzero → fzero })

--   叶 223: 路径 (10, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ223 : Fin 3 → Fin 1
s₇₀ₗ223 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 224: 路径 (10, 5, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ224 : Fin 1 → Fin 1
s₇₀ₗ224 = (λ { fzero → fzero })

--   叶 225: 路径 (10, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ225 : Fin 3 → Fin 1
s₇₀ₗ225 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 226: 路径 (10, 5, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ226 : Fin 1 → Fin 1
s₇₀ₗ226 = (λ { fzero → fzero })

--   叶 227: 路径 (10, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ227 : Fin 2 → Fin 1
s₇₀ₗ227 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 228: 路径 (10, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ228 : Fin 3 → Fin 1
s₇₀ₗ228 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 229: 路径 (10, 5, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ229 : Fin 1 → Fin 1
s₇₀ₗ229 = (λ { fzero → fzero })

--   叶 230: 路径 (10, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ230 : Fin 3 → Fin 1
s₇₀ₗ230 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 231: 路径 (10, 5, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ231 : Fin 1 → Fin 1
s₇₀ₗ231 = (λ { fzero → fzero })

--   叶 232: 路径 (10, 5, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ232 : Fin 2 → Fin 1
s₇₀ₗ232 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 233: 路径 (10, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ233 : Fin 2 → Fin 1
s₇₀ₗ233 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 234: 路径 (10, 5, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ234 : Fin 1 → Fin 1
s₇₀ₗ234 = (λ { fzero → fzero })

--   叶 235: 路径 (10, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ235 : Fin 2 → Fin 1
s₇₀ₗ235 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 236: 路径 (10, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ236 : Fin 3 → Fin 1
s₇₀ₗ236 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 237: 路径 (10, 6, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ237 : Fin 1 → Fin 1
s₇₀ₗ237 = (λ { fzero → fzero })

--   叶 238: 路径 (10, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ238 : Fin 3 → Fin 1
s₇₀ₗ238 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 239: 路径 (10, 6, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ239 : Fin 1 → Fin 1
s₇₀ₗ239 = (λ { fzero → fzero })

--   叶 240: 路径 (10, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ240 : Fin 2 → Fin 1
s₇₀ₗ240 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 241: 路径 (10, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ241 : Fin 3 → Fin 1
s₇₀ₗ241 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 242: 路径 (10, 6, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ242 : Fin 1 → Fin 1
s₇₀ₗ242 = (λ { fzero → fzero })

--   叶 243: 路径 (10, 6, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ243 : Fin 3 → Fin 1
s₇₀ₗ243 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 244: 路径 (10, 6, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ244 : Fin 1 → Fin 1
s₇₀ₗ244 = (λ { fzero → fzero })

--   叶 245: 路径 (10, 6, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ245 : Fin 2 → Fin 1
s₇₀ₗ245 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 246: 路径 (10, 6, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ246 : Fin 2 → Fin 1
s₇₀ₗ246 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 247: 路径 (10, 6, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ247 : Fin 1 → Fin 1
s₇₀ₗ247 = (λ { fzero → fzero })

--   叶 248: 路径 (10, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ248 : Fin 3 → Fin 1
s₇₀ₗ248 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 249: 路径 (10, 6, 5, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ249 : Fin 1 → Fin 1
s₇₀ₗ249 = (λ { fzero → fzero })

--   叶 250: 路径 (10, 6, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ250 : Fin 3 → Fin 1
s₇₀ₗ250 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 251: 路径 (10, 6, 5, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ251 : Fin 1 → Fin 1
s₇₀ₗ251 = (λ { fzero → fzero })

--   叶 252: 路径 (10, 6, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ252 : Fin 2 → Fin 1
s₇₀ₗ252 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 253: 路径 (10, 6, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ253 : Fin 3 → Fin 1
s₇₀ₗ253 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 254: 路径 (10, 6, 5, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ254 : Fin 1 → Fin 1
s₇₀ₗ254 = (λ { fzero → fzero })

--   叶 255: 路径 (10, 6, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ255 : Fin 3 → Fin 1
s₇₀ₗ255 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 256: 路径 (10, 6, 5, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ256 : Fin 1 → Fin 1
s₇₀ₗ256 = (λ { fzero → fzero })

--   叶 257: 路径 (10, 6, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ257 : Fin 2 → Fin 1
s₇₀ₗ257 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 258: 路径 (10, 6, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ258 : Fin 2 → Fin 1
s₇₀ₗ258 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 259: 路径 (10, 6, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ259 : Fin 1 → Fin 1
s₇₀ₗ259 = (λ { fzero → fzero })

--   叶 260: 路径 (10, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ260 : Fin 2 → Fin 1
s₇₀ₗ260 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 261: 路径 (10, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ261 : Fin 2 → Fin 1
s₇₀ₗ261 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 262: 路径 (10, 7), 选格 [1], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₇₀ₗ262 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₇₀ₚ7 c k) ⊗ (ω₇₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₇₀ₗ262 fzero fzero = refl
orth₇₀ₗ262 (fsuc fzero) fzero = refl

--   叶 263: 路径 (10, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ263 : Fin 3 → Fin 1
s₇₀ₗ263 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 264: 路径 (10, 8, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ264 : Fin 1 → Fin 1
s₇₀ₗ264 = (λ { fzero → fzero })

--   叶 265: 路径 (10, 8, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ265 : Fin 3 → Fin 1
s₇₀ₗ265 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 266: 路径 (10, 8, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ266 : Fin 1 → Fin 1
s₇₀ₗ266 = (λ { fzero → fzero })

--   叶 267: 路径 (10, 8, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ267 : Fin 2 → Fin 1
s₇₀ₗ267 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 268: 路径 (10, 8, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ268 : Fin 3 → Fin 1
s₇₀ₗ268 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 269: 路径 (10, 8, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ269 : Fin 1 → Fin 1
s₇₀ₗ269 = (λ { fzero → fzero })

--   叶 270: 路径 (10, 8, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ270 : Fin 3 → Fin 1
s₇₀ₗ270 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 271: 路径 (10, 8, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ271 : Fin 1 → Fin 1
s₇₀ₗ271 = (λ { fzero → fzero })

--   叶 272: 路径 (10, 8, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ272 : Fin 2 → Fin 1
s₇₀ₗ272 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 273: 路径 (10, 8, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ273 : Fin 2 → Fin 1
s₇₀ₗ273 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 274: 路径 (10, 8, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ274 : Fin 1 → Fin 1
s₇₀ₗ274 = (λ { fzero → fzero })

--   叶 275: 路径 (10, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ275 : Fin 3 → Fin 1
s₇₀ₗ275 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 276: 路径 (10, 8, 5, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ276 : Fin 1 → Fin 1
s₇₀ₗ276 = (λ { fzero → fzero })

--   叶 277: 路径 (10, 8, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ277 : Fin 3 → Fin 1
s₇₀ₗ277 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 278: 路径 (10, 8, 5, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ278 : Fin 1 → Fin 1
s₇₀ₗ278 = (λ { fzero → fzero })

--   叶 279: 路径 (10, 8, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ279 : Fin 2 → Fin 1
s₇₀ₗ279 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 280: 路径 (10, 8, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ280 : Fin 3 → Fin 1
s₇₀ₗ280 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 281: 路径 (10, 8, 5, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ281 : Fin 1 → Fin 1
s₇₀ₗ281 = (λ { fzero → fzero })

--   叶 282: 路径 (10, 8, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ282 : Fin 3 → Fin 1
s₇₀ₗ282 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 283: 路径 (10, 8, 5, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ283 : Fin 1 → Fin 1
s₇₀ₗ283 = (λ { fzero → fzero })

--   叶 284: 路径 (10, 8, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ284 : Fin 2 → Fin 1
s₇₀ₗ284 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 285: 路径 (10, 8, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ285 : Fin 2 → Fin 1
s₇₀ₗ285 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 286: 路径 (10, 8, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ286 : Fin 1 → Fin 1
s₇₀ₗ286 = (λ { fzero → fzero })

--   叶 287: 路径 (10, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ287 : Fin 2 → Fin 1
s₇₀ₗ287 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 288: 路径 (10, 8, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ288 : Fin 3 → Fin 1
s₇₀ₗ288 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 289: 路径 (10, 8, 6, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ289 : Fin 1 → Fin 1
s₇₀ₗ289 = (λ { fzero → fzero })

--   叶 290: 路径 (10, 8, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ290 : Fin 3 → Fin 1
s₇₀ₗ290 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 291: 路径 (10, 8, 6, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ291 : Fin 1 → Fin 1
s₇₀ₗ291 = (λ { fzero → fzero })

--   叶 292: 路径 (10, 8, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ292 : Fin 2 → Fin 1
s₇₀ₗ292 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 293: 路径 (10, 8, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ293 : Fin 3 → Fin 1
s₇₀ₗ293 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 294: 路径 (10, 8, 6, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ294 : Fin 1 → Fin 1
s₇₀ₗ294 = (λ { fzero → fzero })

--   叶 295: 路径 (10, 8, 6, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ295 : Fin 3 → Fin 1
s₇₀ₗ295 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 296: 路径 (10, 8, 6, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ296 : Fin 1 → Fin 1
s₇₀ₗ296 = (λ { fzero → fzero })

--   叶 297: 路径 (10, 8, 6, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ297 : Fin 2 → Fin 1
s₇₀ₗ297 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 298: 路径 (10, 8, 6, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ298 : Fin 2 → Fin 1
s₇₀ₗ298 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 299: 路径 (10, 8, 6, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ299 : Fin 1 → Fin 1
s₇₀ₗ299 = (λ { fzero → fzero })

--   叶 300: 路径 (10, 8, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ300 : Fin 3 → Fin 1
s₇₀ₗ300 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 301: 路径 (10, 8, 6, 5, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ301 : Fin 1 → Fin 1
s₇₀ₗ301 = (λ { fzero → fzero })

--   叶 302: 路径 (10, 8, 6, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ302 : Fin 3 → Fin 1
s₇₀ₗ302 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 303: 路径 (10, 8, 6, 5, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ303 : Fin 1 → Fin 1
s₇₀ₗ303 = (λ { fzero → fzero })

--   叶 304: 路径 (10, 8, 6, 5, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ304 : Fin 2 → Fin 1
s₇₀ₗ304 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 305: 路径 (10, 8, 6, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ305 : Fin 3 → Fin 1
s₇₀ₗ305 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 306: 路径 (10, 8, 6, 5, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ306 : Fin 1 → Fin 1
s₇₀ₗ306 = (λ { fzero → fzero })

--   叶 307: 路径 (10, 8, 6, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ307 : Fin 3 → Fin 1
s₇₀ₗ307 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 308: 路径 (10, 8, 6, 5, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ308 : Fin 1 → Fin 1
s₇₀ₗ308 = (λ { fzero → fzero })

--   叶 309: 路径 (10, 8, 6, 5, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ309 : Fin 2 → Fin 1
s₇₀ₗ309 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 310: 路径 (10, 8, 6, 5, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ310 : Fin 2 → Fin 1
s₇₀ₗ310 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 311: 路径 (10, 8, 6, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ311 : Fin 1 → Fin 1
s₇₀ₗ311 = (λ { fzero → fzero })

--   叶 312: 路径 (10, 8, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ312 : Fin 2 → Fin 1
s₇₀ₗ312 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 313: 路径 (10, 8, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ313 : Fin 2 → Fin 1
s₇₀ₗ313 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 314: 路径 (10, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₇₀ₗ314 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₇₀ₚ7 c k) ⊗ (ω₇₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₇₀ₗ314 fzero fzero = refl
orth₇₀ₗ314 (fsuc fzero) fzero = refl

--   叶 315: 路径 (10, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ315 : Fin 2 → Fin 1
s₇₀ₗ315 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 316: 路径 (10, 9, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ316 : Fin 3 → Fin 1
s₇₀ₗ316 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 317: 路径 (10, 9, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ317 : Fin 1 → Fin 1
s₇₀ₗ317 = (λ { fzero → fzero })

--   叶 318: 路径 (10, 9, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ318 : Fin 3 → Fin 1
s₇₀ₗ318 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 319: 路径 (10, 9, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ319 : Fin 1 → Fin 1
s₇₀ₗ319 = (λ { fzero → fzero })

--   叶 320: 路径 (10, 9, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ320 : Fin 2 → Fin 1
s₇₀ₗ320 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 321: 路径 (10, 9, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ321 : Fin 3 → Fin 1
s₇₀ₗ321 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 322: 路径 (10, 9, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ322 : Fin 1 → Fin 1
s₇₀ₗ322 = (λ { fzero → fzero })

--   叶 323: 路径 (10, 9, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ323 : Fin 3 → Fin 1
s₇₀ₗ323 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 324: 路径 (10, 9, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ324 : Fin 1 → Fin 1
s₇₀ₗ324 = (λ { fzero → fzero })

--   叶 325: 路径 (10, 9, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ325 : Fin 2 → Fin 1
s₇₀ₗ325 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 326: 路径 (10, 9, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ326 : Fin 2 → Fin 1
s₇₀ₗ326 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 327: 路径 (10, 9, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ327 : Fin 1 → Fin 1
s₇₀ₗ327 = (λ { fzero → fzero })

--   叶 328: 路径 (10, 9, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ328 : Fin 3 → Fin 1
s₇₀ₗ328 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 329: 路径 (10, 9, 5, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ329 : Fin 1 → Fin 1
s₇₀ₗ329 = (λ { fzero → fzero })

--   叶 330: 路径 (10, 9, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ330 : Fin 3 → Fin 1
s₇₀ₗ330 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 331: 路径 (10, 9, 5, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ331 : Fin 1 → Fin 1
s₇₀ₗ331 = (λ { fzero → fzero })

--   叶 332: 路径 (10, 9, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ332 : Fin 2 → Fin 1
s₇₀ₗ332 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 333: 路径 (10, 9, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ333 : Fin 3 → Fin 1
s₇₀ₗ333 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 334: 路径 (10, 9, 5, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ334 : Fin 1 → Fin 1
s₇₀ₗ334 = (λ { fzero → fzero })

--   叶 335: 路径 (10, 9, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ335 : Fin 3 → Fin 1
s₇₀ₗ335 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 336: 路径 (10, 9, 5, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ336 : Fin 1 → Fin 1
s₇₀ₗ336 = (λ { fzero → fzero })

--   叶 337: 路径 (10, 9, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ337 : Fin 2 → Fin 1
s₇₀ₗ337 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 338: 路径 (10, 9, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ338 : Fin 2 → Fin 1
s₇₀ₗ338 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 339: 路径 (10, 9, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ339 : Fin 1 → Fin 1
s₇₀ₗ339 = (λ { fzero → fzero })

--   叶 340: 路径 (10, 9, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ340 : Fin 2 → Fin 1
s₇₀ₗ340 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 341: 路径 (10, 9, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ341 : Fin 3 → Fin 1
s₇₀ₗ341 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 342: 路径 (10, 9, 6, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ342 : Fin 1 → Fin 1
s₇₀ₗ342 = (λ { fzero → fzero })

--   叶 343: 路径 (10, 9, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ343 : Fin 3 → Fin 1
s₇₀ₗ343 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 344: 路径 (10, 9, 6, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ344 : Fin 1 → Fin 1
s₇₀ₗ344 = (λ { fzero → fzero })

--   叶 345: 路径 (10, 9, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ345 : Fin 2 → Fin 1
s₇₀ₗ345 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 346: 路径 (10, 9, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ346 : Fin 3 → Fin 1
s₇₀ₗ346 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 347: 路径 (10, 9, 6, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ347 : Fin 1 → Fin 1
s₇₀ₗ347 = (λ { fzero → fzero })

--   叶 348: 路径 (10, 9, 6, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ348 : Fin 3 → Fin 1
s₇₀ₗ348 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 349: 路径 (10, 9, 6, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ349 : Fin 1 → Fin 1
s₇₀ₗ349 = (λ { fzero → fzero })

--   叶 350: 路径 (10, 9, 6, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ350 : Fin 2 → Fin 1
s₇₀ₗ350 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 351: 路径 (10, 9, 6, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ351 : Fin 2 → Fin 1
s₇₀ₗ351 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 352: 路径 (10, 9, 6, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ352 : Fin 1 → Fin 1
s₇₀ₗ352 = (λ { fzero → fzero })

--   叶 353: 路径 (10, 9, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ353 : Fin 3 → Fin 1
s₇₀ₗ353 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 354: 路径 (10, 9, 6, 5, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ354 : Fin 1 → Fin 1
s₇₀ₗ354 = (λ { fzero → fzero })

--   叶 355: 路径 (10, 9, 6, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ355 : Fin 3 → Fin 1
s₇₀ₗ355 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 356: 路径 (10, 9, 6, 5, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ356 : Fin 1 → Fin 1
s₇₀ₗ356 = (λ { fzero → fzero })

--   叶 357: 路径 (10, 9, 6, 5, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ357 : Fin 2 → Fin 1
s₇₀ₗ357 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 358: 路径 (10, 9, 6, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ358 : Fin 3 → Fin 1
s₇₀ₗ358 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 359: 路径 (10, 9, 6, 5, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ359 : Fin 1 → Fin 1
s₇₀ₗ359 = (λ { fzero → fzero })

--   叶 360: 路径 (10, 9, 6, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ360 : Fin 3 → Fin 1
s₇₀ₗ360 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 361: 路径 (10, 9, 6, 5, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ361 : Fin 1 → Fin 1
s₇₀ₗ361 = (λ { fzero → fzero })

--   叶 362: 路径 (10, 9, 6, 5, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ362 : Fin 2 → Fin 1
s₇₀ₗ362 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 363: 路径 (10, 9, 6, 5, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ363 : Fin 2 → Fin 1
s₇₀ₗ363 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 364: 路径 (10, 9, 6, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ364 : Fin 1 → Fin 1
s₇₀ₗ364 = (λ { fzero → fzero })

--   叶 365: 路径 (10, 9, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ365 : Fin 2 → Fin 1
s₇₀ₗ365 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 366: 路径 (10, 9, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ366 : Fin 2 → Fin 1
s₇₀ₗ366 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 367: 路径 (10, 9, 7), 选格 [2], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₇₀ₗ367 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₇₀ₚ7 c k) ⊗ (ω₇₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₇₀ₗ367 fzero fzero = refl
orth₇₀ₗ367 (fsuc fzero) fzero = refl

--   叶 368: 路径 (10, 9, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ368 : Fin 3 → Fin 1
s₇₀ₗ368 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 369: 路径 (10, 9, 8, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ369 : Fin 1 → Fin 1
s₇₀ₗ369 = (λ { fzero → fzero })

--   叶 370: 路径 (10, 9, 8, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ370 : Fin 3 → Fin 1
s₇₀ₗ370 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 371: 路径 (10, 9, 8, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ371 : Fin 1 → Fin 1
s₇₀ₗ371 = (λ { fzero → fzero })

--   叶 372: 路径 (10, 9, 8, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ372 : Fin 2 → Fin 1
s₇₀ₗ372 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 373: 路径 (10, 9, 8, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ373 : Fin 3 → Fin 1
s₇₀ₗ373 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 374: 路径 (10, 9, 8, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ374 : Fin 1 → Fin 1
s₇₀ₗ374 = (λ { fzero → fzero })

--   叶 375: 路径 (10, 9, 8, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ375 : Fin 3 → Fin 1
s₇₀ₗ375 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 376: 路径 (10, 9, 8, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ376 : Fin 1 → Fin 1
s₇₀ₗ376 = (λ { fzero → fzero })

--   叶 377: 路径 (10, 9, 8, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ377 : Fin 2 → Fin 1
s₇₀ₗ377 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 378: 路径 (10, 9, 8, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ378 : Fin 2 → Fin 1
s₇₀ₗ378 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 379: 路径 (10, 9, 8, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ379 : Fin 1 → Fin 1
s₇₀ₗ379 = (λ { fzero → fzero })

--   叶 380: 路径 (10, 9, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ380 : Fin 3 → Fin 1
s₇₀ₗ380 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 381: 路径 (10, 9, 8, 5, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ381 : Fin 1 → Fin 1
s₇₀ₗ381 = (λ { fzero → fzero })

--   叶 382: 路径 (10, 9, 8, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ382 : Fin 3 → Fin 1
s₇₀ₗ382 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 383: 路径 (10, 9, 8, 5, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ383 : Fin 1 → Fin 1
s₇₀ₗ383 = (λ { fzero → fzero })

--   叶 384: 路径 (10, 9, 8, 5, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ384 : Fin 2 → Fin 1
s₇₀ₗ384 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 385: 路径 (10, 9, 8, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ385 : Fin 3 → Fin 1
s₇₀ₗ385 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 386: 路径 (10, 9, 8, 5, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ386 : Fin 1 → Fin 1
s₇₀ₗ386 = (λ { fzero → fzero })

--   叶 387: 路径 (10, 9, 8, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ387 : Fin 3 → Fin 1
s₇₀ₗ387 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 388: 路径 (10, 9, 8, 5, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ388 : Fin 1 → Fin 1
s₇₀ₗ388 = (λ { fzero → fzero })

--   叶 389: 路径 (10, 9, 8, 5, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ389 : Fin 2 → Fin 1
s₇₀ₗ389 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 390: 路径 (10, 9, 8, 5, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ390 : Fin 2 → Fin 1
s₇₀ₗ390 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 391: 路径 (10, 9, 8, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ391 : Fin 1 → Fin 1
s₇₀ₗ391 = (λ { fzero → fzero })

--   叶 392: 路径 (10, 9, 8, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ392 : Fin 2 → Fin 1
s₇₀ₗ392 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 393: 路径 (10, 9, 8, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ393 : Fin 3 → Fin 1
s₇₀ₗ393 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 394: 路径 (10, 9, 8, 6, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ394 : Fin 1 → Fin 1
s₇₀ₗ394 = (λ { fzero → fzero })

--   叶 395: 路径 (10, 9, 8, 6, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ395 : Fin 3 → Fin 1
s₇₀ₗ395 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 396: 路径 (10, 9, 8, 6, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ396 : Fin 1 → Fin 1
s₇₀ₗ396 = (λ { fzero → fzero })

--   叶 397: 路径 (10, 9, 8, 6, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ397 : Fin 2 → Fin 1
s₇₀ₗ397 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 398: 路径 (10, 9, 8, 6, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ398 : Fin 3 → Fin 1
s₇₀ₗ398 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 399: 路径 (10, 9, 8, 6, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ399 : Fin 1 → Fin 1
s₇₀ₗ399 = (λ { fzero → fzero })

--   叶 400: 路径 (10, 9, 8, 6, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ400 : Fin 3 → Fin 1
s₇₀ₗ400 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 401: 路径 (10, 9, 8, 6, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ401 : Fin 1 → Fin 1
s₇₀ₗ401 = (λ { fzero → fzero })

--   叶 402: 路径 (10, 9, 8, 6, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ402 : Fin 2 → Fin 1
s₇₀ₗ402 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 403: 路径 (10, 9, 8, 6, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ403 : Fin 2 → Fin 1
s₇₀ₗ403 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 404: 路径 (10, 9, 8, 6, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ404 : Fin 1 → Fin 1
s₇₀ₗ404 = (λ { fzero → fzero })

--   叶 405: 路径 (10, 9, 8, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ405 : Fin 3 → Fin 1
s₇₀ₗ405 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 406: 路径 (10, 9, 8, 6, 5, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ406 : Fin 1 → Fin 1
s₇₀ₗ406 = (λ { fzero → fzero })

--   叶 407: 路径 (10, 9, 8, 6, 5, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ407 : Fin 3 → Fin 1
s₇₀ₗ407 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 408: 路径 (10, 9, 8, 6, 5, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ408 : Fin 1 → Fin 1
s₇₀ₗ408 = (λ { fzero → fzero })

--   叶 409: 路径 (10, 9, 8, 6, 5, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ409 : Fin 2 → Fin 1
s₇₀ₗ409 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 410: 路径 (10, 9, 8, 6, 5, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ410 : Fin 3 → Fin 1
s₇₀ₗ410 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 411: 路径 (10, 9, 8, 6, 5, 3, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ411 : Fin 1 → Fin 1
s₇₀ₗ411 = (λ { fzero → fzero })

--   叶 412: 路径 (10, 9, 8, 6, 5, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ412 : Fin 3 → Fin 1
s₇₀ₗ412 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 413: 路径 (10, 9, 8, 6, 5, 3, 2, 1), 选格 [7], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ413 : Fin 1 → Fin 1
s₇₀ₗ413 = (λ { fzero → fzero })

--   叶 414: 路径 (10, 9, 8, 6, 5, 3, 2, 2), 选格 [6, 7], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ414 : Fin 2 → Fin 1
s₇₀ₗ414 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 415: 路径 (10, 9, 8, 6, 5, 3, 3), 选格 [5, 6], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ415 : Fin 2 → Fin 1
s₇₀ₗ415 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 416: 路径 (10, 9, 8, 6, 5, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ416 : Fin 1 → Fin 1
s₇₀ₗ416 = (λ { fzero → fzero })

--   叶 417: 路径 (10, 9, 8, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ417 : Fin 2 → Fin 1
s₇₀ₗ417 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 418: 路径 (10, 9, 8, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ418 : Fin 2 → Fin 1
s₇₀ₗ418 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 419: 路径 (10, 9, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₇₀ₗ419 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₇₀ₚ7 c k) ⊗ (ω₇₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₇₀ₗ419 fzero fzero = refl
orth₇₀ₗ419 (fsuc fzero) fzero = refl

--   叶 420: 路径 (10, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ420 : Fin 2 → Fin 1
s₇₀ₗ420 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 421: 路径 (10, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
orth₇₀ₗ421 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₇₀ₚ9 c k) ⊗ (ω₇₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₇₀ₗ421 fzero fzero = refl
orth₇₀ₗ421 fzero (fsuc fzero) = refl
orth₇₀ₗ421 (fsuc fzero) fzero = refl
orth₇₀ₗ421 (fsuc fzero) (fsuc fzero) = refl

--   叶 422: 路径 (10, 10, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ422 : Fin 3 → Fin 1
s₇₀ₗ422 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 423: 路径 (10, 10, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ423 : Fin 1 → Fin 1
s₇₀ₗ423 = (λ { fzero → fzero })

--   叶 424: 路径 (10, 10, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ424 : Fin 3 → Fin 1
s₇₀ₗ424 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 425: 路径 (10, 10, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ425 : Fin 1 → Fin 1
s₇₀ₗ425 = (λ { fzero → fzero })

--   叶 426: 路径 (10, 10, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ426 : Fin 2 → Fin 1
s₇₀ₗ426 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 427: 路径 (10, 10, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ427 : Fin 3 → Fin 1
s₇₀ₗ427 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 428: 路径 (10, 10, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ428 : Fin 1 → Fin 1
s₇₀ₗ428 = (λ { fzero → fzero })

--   叶 429: 路径 (10, 10, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ429 : Fin 3 → Fin 1
s₇₀ₗ429 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 430: 路径 (10, 10, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ430 : Fin 1 → Fin 1
s₇₀ₗ430 = (λ { fzero → fzero })

--   叶 431: 路径 (10, 10, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ431 : Fin 2 → Fin 1
s₇₀ₗ431 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 432: 路径 (10, 10, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ432 : Fin 2 → Fin 1
s₇₀ₗ432 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 433: 路径 (10, 10, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ433 : Fin 1 → Fin 1
s₇₀ₗ433 = (λ { fzero → fzero })

--   叶 434: 路径 (10, 10, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ434 : Fin 3 → Fin 1
s₇₀ₗ434 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 435: 路径 (10, 10, 5, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ435 : Fin 1 → Fin 1
s₇₀ₗ435 = (λ { fzero → fzero })

--   叶 436: 路径 (10, 10, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ436 : Fin 3 → Fin 1
s₇₀ₗ436 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 437: 路径 (10, 10, 5, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ437 : Fin 1 → Fin 1
s₇₀ₗ437 = (λ { fzero → fzero })

--   叶 438: 路径 (10, 10, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ438 : Fin 2 → Fin 1
s₇₀ₗ438 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 439: 路径 (10, 10, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ439 : Fin 3 → Fin 1
s₇₀ₗ439 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 440: 路径 (10, 10, 5, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ440 : Fin 1 → Fin 1
s₇₀ₗ440 = (λ { fzero → fzero })

--   叶 441: 路径 (10, 10, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ441 : Fin 3 → Fin 1
s₇₀ₗ441 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 442: 路径 (10, 10, 5, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ442 : Fin 1 → Fin 1
s₇₀ₗ442 = (λ { fzero → fzero })

--   叶 443: 路径 (10, 10, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ443 : Fin 2 → Fin 1
s₇₀ₗ443 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 444: 路径 (10, 10, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ444 : Fin 2 → Fin 1
s₇₀ₗ444 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 445: 路径 (10, 10, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ445 : Fin 1 → Fin 1
s₇₀ₗ445 = (λ { fzero → fzero })

--   叶 446: 路径 (10, 10, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ446 : Fin 2 → Fin 1
s₇₀ₗ446 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 447: 路径 (10, 10, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ447 : Fin 3 → Fin 1
s₇₀ₗ447 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 448: 路径 (10, 10, 6, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ448 : Fin 1 → Fin 1
s₇₀ₗ448 = (λ { fzero → fzero })

--   叶 449: 路径 (10, 10, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ449 : Fin 3 → Fin 1
s₇₀ₗ449 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 450: 路径 (10, 10, 6, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ450 : Fin 1 → Fin 1
s₇₀ₗ450 = (λ { fzero → fzero })

--   叶 451: 路径 (10, 10, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ451 : Fin 2 → Fin 1
s₇₀ₗ451 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 452: 路径 (10, 10, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ452 : Fin 3 → Fin 1
s₇₀ₗ452 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 453: 路径 (10, 10, 6, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ453 : Fin 1 → Fin 1
s₇₀ₗ453 = (λ { fzero → fzero })

--   叶 454: 路径 (10, 10, 6, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ454 : Fin 3 → Fin 1
s₇₀ₗ454 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 455: 路径 (10, 10, 6, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ455 : Fin 1 → Fin 1
s₇₀ₗ455 = (λ { fzero → fzero })

--   叶 456: 路径 (10, 10, 6, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ456 : Fin 2 → Fin 1
s₇₀ₗ456 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 457: 路径 (10, 10, 6, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ457 : Fin 2 → Fin 1
s₇₀ₗ457 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 458: 路径 (10, 10, 6, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ458 : Fin 1 → Fin 1
s₇₀ₗ458 = (λ { fzero → fzero })

--   叶 459: 路径 (10, 10, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ459 : Fin 3 → Fin 1
s₇₀ₗ459 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 460: 路径 (10, 10, 6, 5, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ460 : Fin 1 → Fin 1
s₇₀ₗ460 = (λ { fzero → fzero })

--   叶 461: 路径 (10, 10, 6, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ461 : Fin 3 → Fin 1
s₇₀ₗ461 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 462: 路径 (10, 10, 6, 5, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ462 : Fin 1 → Fin 1
s₇₀ₗ462 = (λ { fzero → fzero })

--   叶 463: 路径 (10, 10, 6, 5, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ463 : Fin 2 → Fin 1
s₇₀ₗ463 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 464: 路径 (10, 10, 6, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ464 : Fin 3 → Fin 1
s₇₀ₗ464 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 465: 路径 (10, 10, 6, 5, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ465 : Fin 1 → Fin 1
s₇₀ₗ465 = (λ { fzero → fzero })

--   叶 466: 路径 (10, 10, 6, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ466 : Fin 3 → Fin 1
s₇₀ₗ466 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 467: 路径 (10, 10, 6, 5, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ467 : Fin 1 → Fin 1
s₇₀ₗ467 = (λ { fzero → fzero })

--   叶 468: 路径 (10, 10, 6, 5, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ468 : Fin 2 → Fin 1
s₇₀ₗ468 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 469: 路径 (10, 10, 6, 5, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ469 : Fin 2 → Fin 1
s₇₀ₗ469 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 470: 路径 (10, 10, 6, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ470 : Fin 1 → Fin 1
s₇₀ₗ470 = (λ { fzero → fzero })

--   叶 471: 路径 (10, 10, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ471 : Fin 2 → Fin 1
s₇₀ₗ471 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 472: 路径 (10, 10, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ472 : Fin 2 → Fin 1
s₇₀ₗ472 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 473: 路径 (10, 10, 7), 选格 [2], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₇₀ₗ473 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₇₀ₚ7 c k) ⊗ (ω₇₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₇₀ₗ473 fzero fzero = refl
orth₇₀ₗ473 (fsuc fzero) fzero = refl

--   叶 474: 路径 (10, 10, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ474 : Fin 3 → Fin 1
s₇₀ₗ474 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 475: 路径 (10, 10, 8, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ475 : Fin 1 → Fin 1
s₇₀ₗ475 = (λ { fzero → fzero })

--   叶 476: 路径 (10, 10, 8, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ476 : Fin 3 → Fin 1
s₇₀ₗ476 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 477: 路径 (10, 10, 8, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ477 : Fin 1 → Fin 1
s₇₀ₗ477 = (λ { fzero → fzero })

--   叶 478: 路径 (10, 10, 8, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ478 : Fin 2 → Fin 1
s₇₀ₗ478 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 479: 路径 (10, 10, 8, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ479 : Fin 3 → Fin 1
s₇₀ₗ479 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 480: 路径 (10, 10, 8, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ480 : Fin 1 → Fin 1
s₇₀ₗ480 = (λ { fzero → fzero })

--   叶 481: 路径 (10, 10, 8, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ481 : Fin 3 → Fin 1
s₇₀ₗ481 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 482: 路径 (10, 10, 8, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ482 : Fin 1 → Fin 1
s₇₀ₗ482 = (λ { fzero → fzero })

--   叶 483: 路径 (10, 10, 8, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ483 : Fin 2 → Fin 1
s₇₀ₗ483 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 484: 路径 (10, 10, 8, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ484 : Fin 2 → Fin 1
s₇₀ₗ484 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 485: 路径 (10, 10, 8, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ485 : Fin 1 → Fin 1
s₇₀ₗ485 = (λ { fzero → fzero })

--   叶 486: 路径 (10, 10, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ486 : Fin 3 → Fin 1
s₇₀ₗ486 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 487: 路径 (10, 10, 8, 5, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ487 : Fin 1 → Fin 1
s₇₀ₗ487 = (λ { fzero → fzero })

--   叶 488: 路径 (10, 10, 8, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ488 : Fin 3 → Fin 1
s₇₀ₗ488 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 489: 路径 (10, 10, 8, 5, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ489 : Fin 1 → Fin 1
s₇₀ₗ489 = (λ { fzero → fzero })

--   叶 490: 路径 (10, 10, 8, 5, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ490 : Fin 2 → Fin 1
s₇₀ₗ490 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 491: 路径 (10, 10, 8, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ491 : Fin 3 → Fin 1
s₇₀ₗ491 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 492: 路径 (10, 10, 8, 5, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ492 : Fin 1 → Fin 1
s₇₀ₗ492 = (λ { fzero → fzero })

--   叶 493: 路径 (10, 10, 8, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ493 : Fin 3 → Fin 1
s₇₀ₗ493 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 494: 路径 (10, 10, 8, 5, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ494 : Fin 1 → Fin 1
s₇₀ₗ494 = (λ { fzero → fzero })

--   叶 495: 路径 (10, 10, 8, 5, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ495 : Fin 2 → Fin 1
s₇₀ₗ495 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 496: 路径 (10, 10, 8, 5, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ496 : Fin 2 → Fin 1
s₇₀ₗ496 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 497: 路径 (10, 10, 8, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ497 : Fin 1 → Fin 1
s₇₀ₗ497 = (λ { fzero → fzero })

--   叶 498: 路径 (10, 10, 8, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ498 : Fin 2 → Fin 1
s₇₀ₗ498 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 499: 路径 (10, 10, 8, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ499 : Fin 3 → Fin 1
s₇₀ₗ499 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 500: 路径 (10, 10, 8, 6, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ500 : Fin 1 → Fin 1
s₇₀ₗ500 = (λ { fzero → fzero })

--   叶 501: 路径 (10, 10, 8, 6, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ501 : Fin 3 → Fin 1
s₇₀ₗ501 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 502: 路径 (10, 10, 8, 6, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ502 : Fin 1 → Fin 1
s₇₀ₗ502 = (λ { fzero → fzero })

--   叶 503: 路径 (10, 10, 8, 6, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ503 : Fin 2 → Fin 1
s₇₀ₗ503 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 504: 路径 (10, 10, 8, 6, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ504 : Fin 3 → Fin 1
s₇₀ₗ504 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 505: 路径 (10, 10, 8, 6, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ505 : Fin 1 → Fin 1
s₇₀ₗ505 = (λ { fzero → fzero })

--   叶 506: 路径 (10, 10, 8, 6, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ506 : Fin 3 → Fin 1
s₇₀ₗ506 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 507: 路径 (10, 10, 8, 6, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ507 : Fin 1 → Fin 1
s₇₀ₗ507 = (λ { fzero → fzero })

--   叶 508: 路径 (10, 10, 8, 6, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ508 : Fin 2 → Fin 1
s₇₀ₗ508 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 509: 路径 (10, 10, 8, 6, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ509 : Fin 2 → Fin 1
s₇₀ₗ509 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 510: 路径 (10, 10, 8, 6, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ510 : Fin 1 → Fin 1
s₇₀ₗ510 = (λ { fzero → fzero })

--   叶 511: 路径 (10, 10, 8, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ511 : Fin 3 → Fin 1
s₇₀ₗ511 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 512: 路径 (10, 10, 8, 6, 5, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ512 : Fin 1 → Fin 1
s₇₀ₗ512 = (λ { fzero → fzero })

--   叶 513: 路径 (10, 10, 8, 6, 5, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ513 : Fin 3 → Fin 1
s₇₀ₗ513 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 514: 路径 (10, 10, 8, 6, 5, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ514 : Fin 1 → Fin 1
s₇₀ₗ514 = (λ { fzero → fzero })

--   叶 515: 路径 (10, 10, 8, 6, 5, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ515 : Fin 2 → Fin 1
s₇₀ₗ515 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 516: 路径 (10, 10, 8, 6, 5, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ516 : Fin 3 → Fin 1
s₇₀ₗ516 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 517: 路径 (10, 10, 8, 6, 5, 3, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ517 : Fin 1 → Fin 1
s₇₀ₗ517 = (λ { fzero → fzero })

--   叶 518: 路径 (10, 10, 8, 6, 5, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ518 : Fin 3 → Fin 1
s₇₀ₗ518 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 519: 路径 (10, 10, 8, 6, 5, 3, 2, 1), 选格 [7], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ519 : Fin 1 → Fin 1
s₇₀ₗ519 = (λ { fzero → fzero })

--   叶 520: 路径 (10, 10, 8, 6, 5, 3, 2, 2), 选格 [6, 7], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ520 : Fin 2 → Fin 1
s₇₀ₗ520 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 521: 路径 (10, 10, 8, 6, 5, 3, 3), 选格 [5, 6], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ521 : Fin 2 → Fin 1
s₇₀ₗ521 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 522: 路径 (10, 10, 8, 6, 5, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ522 : Fin 1 → Fin 1
s₇₀ₗ522 = (λ { fzero → fzero })

--   叶 523: 路径 (10, 10, 8, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ523 : Fin 2 → Fin 1
s₇₀ₗ523 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 524: 路径 (10, 10, 8, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ524 : Fin 2 → Fin 1
s₇₀ₗ524 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 525: 路径 (10, 10, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₇₀ₗ525 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₇₀ₚ7 c k) ⊗ (ω₇₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₇₀ₗ525 fzero fzero = refl
orth₇₀ₗ525 (fsuc fzero) fzero = refl

--   叶 526: 路径 (10, 10, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ526 : Fin 2 → Fin 1
s₇₀ₗ526 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 527: 路径 (10, 10, 9, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ527 : Fin 3 → Fin 1
s₇₀ₗ527 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 528: 路径 (10, 10, 9, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ528 : Fin 1 → Fin 1
s₇₀ₗ528 = (λ { fzero → fzero })

--   叶 529: 路径 (10, 10, 9, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ529 : Fin 3 → Fin 1
s₇₀ₗ529 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 530: 路径 (10, 10, 9, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ530 : Fin 1 → Fin 1
s₇₀ₗ530 = (λ { fzero → fzero })

--   叶 531: 路径 (10, 10, 9, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ531 : Fin 2 → Fin 1
s₇₀ₗ531 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 532: 路径 (10, 10, 9, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ532 : Fin 3 → Fin 1
s₇₀ₗ532 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 533: 路径 (10, 10, 9, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ533 : Fin 1 → Fin 1
s₇₀ₗ533 = (λ { fzero → fzero })

--   叶 534: 路径 (10, 10, 9, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ534 : Fin 3 → Fin 1
s₇₀ₗ534 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 535: 路径 (10, 10, 9, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ535 : Fin 1 → Fin 1
s₇₀ₗ535 = (λ { fzero → fzero })

--   叶 536: 路径 (10, 10, 9, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ536 : Fin 2 → Fin 1
s₇₀ₗ536 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 537: 路径 (10, 10, 9, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ537 : Fin 2 → Fin 1
s₇₀ₗ537 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 538: 路径 (10, 10, 9, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ538 : Fin 1 → Fin 1
s₇₀ₗ538 = (λ { fzero → fzero })

--   叶 539: 路径 (10, 10, 9, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ539 : Fin 3 → Fin 1
s₇₀ₗ539 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 540: 路径 (10, 10, 9, 5, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ540 : Fin 1 → Fin 1
s₇₀ₗ540 = (λ { fzero → fzero })

--   叶 541: 路径 (10, 10, 9, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ541 : Fin 3 → Fin 1
s₇₀ₗ541 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 542: 路径 (10, 10, 9, 5, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ542 : Fin 1 → Fin 1
s₇₀ₗ542 = (λ { fzero → fzero })

--   叶 543: 路径 (10, 10, 9, 5, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ543 : Fin 2 → Fin 1
s₇₀ₗ543 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 544: 路径 (10, 10, 9, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ544 : Fin 3 → Fin 1
s₇₀ₗ544 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 545: 路径 (10, 10, 9, 5, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ545 : Fin 1 → Fin 1
s₇₀ₗ545 = (λ { fzero → fzero })

--   叶 546: 路径 (10, 10, 9, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ546 : Fin 3 → Fin 1
s₇₀ₗ546 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 547: 路径 (10, 10, 9, 5, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ547 : Fin 1 → Fin 1
s₇₀ₗ547 = (λ { fzero → fzero })

--   叶 548: 路径 (10, 10, 9, 5, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ548 : Fin 2 → Fin 1
s₇₀ₗ548 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 549: 路径 (10, 10, 9, 5, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ549 : Fin 2 → Fin 1
s₇₀ₗ549 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 550: 路径 (10, 10, 9, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ550 : Fin 1 → Fin 1
s₇₀ₗ550 = (λ { fzero → fzero })

--   叶 551: 路径 (10, 10, 9, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ551 : Fin 2 → Fin 1
s₇₀ₗ551 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 552: 路径 (10, 10, 9, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ552 : Fin 3 → Fin 1
s₇₀ₗ552 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 553: 路径 (10, 10, 9, 6, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ553 : Fin 1 → Fin 1
s₇₀ₗ553 = (λ { fzero → fzero })

--   叶 554: 路径 (10, 10, 9, 6, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ554 : Fin 3 → Fin 1
s₇₀ₗ554 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 555: 路径 (10, 10, 9, 6, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ555 : Fin 1 → Fin 1
s₇₀ₗ555 = (λ { fzero → fzero })

--   叶 556: 路径 (10, 10, 9, 6, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ556 : Fin 2 → Fin 1
s₇₀ₗ556 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 557: 路径 (10, 10, 9, 6, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ557 : Fin 3 → Fin 1
s₇₀ₗ557 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 558: 路径 (10, 10, 9, 6, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ558 : Fin 1 → Fin 1
s₇₀ₗ558 = (λ { fzero → fzero })

--   叶 559: 路径 (10, 10, 9, 6, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ559 : Fin 3 → Fin 1
s₇₀ₗ559 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 560: 路径 (10, 10, 9, 6, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ560 : Fin 1 → Fin 1
s₇₀ₗ560 = (λ { fzero → fzero })

--   叶 561: 路径 (10, 10, 9, 6, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ561 : Fin 2 → Fin 1
s₇₀ₗ561 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 562: 路径 (10, 10, 9, 6, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ562 : Fin 2 → Fin 1
s₇₀ₗ562 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 563: 路径 (10, 10, 9, 6, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ563 : Fin 1 → Fin 1
s₇₀ₗ563 = (λ { fzero → fzero })

--   叶 564: 路径 (10, 10, 9, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ564 : Fin 3 → Fin 1
s₇₀ₗ564 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 565: 路径 (10, 10, 9, 6, 5, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ565 : Fin 1 → Fin 1
s₇₀ₗ565 = (λ { fzero → fzero })

--   叶 566: 路径 (10, 10, 9, 6, 5, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ566 : Fin 3 → Fin 1
s₇₀ₗ566 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 567: 路径 (10, 10, 9, 6, 5, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ567 : Fin 1 → Fin 1
s₇₀ₗ567 = (λ { fzero → fzero })

--   叶 568: 路径 (10, 10, 9, 6, 5, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ568 : Fin 2 → Fin 1
s₇₀ₗ568 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 569: 路径 (10, 10, 9, 6, 5, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ569 : Fin 3 → Fin 1
s₇₀ₗ569 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 570: 路径 (10, 10, 9, 6, 5, 3, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ570 : Fin 1 → Fin 1
s₇₀ₗ570 = (λ { fzero → fzero })

--   叶 571: 路径 (10, 10, 9, 6, 5, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ571 : Fin 3 → Fin 1
s₇₀ₗ571 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 572: 路径 (10, 10, 9, 6, 5, 3, 2, 1), 选格 [7], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ572 : Fin 1 → Fin 1
s₇₀ₗ572 = (λ { fzero → fzero })

--   叶 573: 路径 (10, 10, 9, 6, 5, 3, 2, 2), 选格 [6, 7], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ573 : Fin 2 → Fin 1
s₇₀ₗ573 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 574: 路径 (10, 10, 9, 6, 5, 3, 3), 选格 [5, 6], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ574 : Fin 2 → Fin 1
s₇₀ₗ574 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 575: 路径 (10, 10, 9, 6, 5, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ575 : Fin 1 → Fin 1
s₇₀ₗ575 = (λ { fzero → fzero })

--   叶 576: 路径 (10, 10, 9, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ576 : Fin 2 → Fin 1
s₇₀ₗ576 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 577: 路径 (10, 10, 9, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ577 : Fin 2 → Fin 1
s₇₀ₗ577 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 578: 路径 (10, 10, 9, 7), 选格 [3], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₇₀ₗ578 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₇₀ₚ7 c k) ⊗ (ω₇₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₇₀ₗ578 fzero fzero = refl
orth₇₀ₗ578 (fsuc fzero) fzero = refl

--   叶 579: 路径 (10, 10, 9, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ579 : Fin 3 → Fin 1
s₇₀ₗ579 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 580: 路径 (10, 10, 9, 8, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ580 : Fin 1 → Fin 1
s₇₀ₗ580 = (λ { fzero → fzero })

--   叶 581: 路径 (10, 10, 9, 8, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ581 : Fin 3 → Fin 1
s₇₀ₗ581 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 582: 路径 (10, 10, 9, 8, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ582 : Fin 1 → Fin 1
s₇₀ₗ582 = (λ { fzero → fzero })

--   叶 583: 路径 (10, 10, 9, 8, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ583 : Fin 2 → Fin 1
s₇₀ₗ583 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 584: 路径 (10, 10, 9, 8, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ584 : Fin 3 → Fin 1
s₇₀ₗ584 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 585: 路径 (10, 10, 9, 8, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ585 : Fin 1 → Fin 1
s₇₀ₗ585 = (λ { fzero → fzero })

--   叶 586: 路径 (10, 10, 9, 8, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ586 : Fin 3 → Fin 1
s₇₀ₗ586 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 587: 路径 (10, 10, 9, 8, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ587 : Fin 1 → Fin 1
s₇₀ₗ587 = (λ { fzero → fzero })

--   叶 588: 路径 (10, 10, 9, 8, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ588 : Fin 2 → Fin 1
s₇₀ₗ588 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 589: 路径 (10, 10, 9, 8, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ589 : Fin 2 → Fin 1
s₇₀ₗ589 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 590: 路径 (10, 10, 9, 8, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ590 : Fin 1 → Fin 1
s₇₀ₗ590 = (λ { fzero → fzero })

--   叶 591: 路径 (10, 10, 9, 8, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ591 : Fin 3 → Fin 1
s₇₀ₗ591 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 592: 路径 (10, 10, 9, 8, 5, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ592 : Fin 1 → Fin 1
s₇₀ₗ592 = (λ { fzero → fzero })

--   叶 593: 路径 (10, 10, 9, 8, 5, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ593 : Fin 3 → Fin 1
s₇₀ₗ593 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 594: 路径 (10, 10, 9, 8, 5, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ594 : Fin 1 → Fin 1
s₇₀ₗ594 = (λ { fzero → fzero })

--   叶 595: 路径 (10, 10, 9, 8, 5, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ595 : Fin 2 → Fin 1
s₇₀ₗ595 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 596: 路径 (10, 10, 9, 8, 5, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ596 : Fin 3 → Fin 1
s₇₀ₗ596 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 597: 路径 (10, 10, 9, 8, 5, 3, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ597 : Fin 1 → Fin 1
s₇₀ₗ597 = (λ { fzero → fzero })

--   叶 598: 路径 (10, 10, 9, 8, 5, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ598 : Fin 3 → Fin 1
s₇₀ₗ598 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 599: 路径 (10, 10, 9, 8, 5, 3, 2, 1), 选格 [7], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ599 : Fin 1 → Fin 1
s₇₀ₗ599 = (λ { fzero → fzero })

--   叶 600: 路径 (10, 10, 9, 8, 5, 3, 2, 2), 选格 [6, 7], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ600 : Fin 2 → Fin 1
s₇₀ₗ600 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 601: 路径 (10, 10, 9, 8, 5, 3, 3), 选格 [5, 6], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ601 : Fin 2 → Fin 1
s₇₀ₗ601 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 602: 路径 (10, 10, 9, 8, 5, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ602 : Fin 1 → Fin 1
s₇₀ₗ602 = (λ { fzero → fzero })

--   叶 603: 路径 (10, 10, 9, 8, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ603 : Fin 2 → Fin 1
s₇₀ₗ603 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 604: 路径 (10, 10, 9, 8, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ604 : Fin 3 → Fin 1
s₇₀ₗ604 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 605: 路径 (10, 10, 9, 8, 6, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ605 : Fin 1 → Fin 1
s₇₀ₗ605 = (λ { fzero → fzero })

--   叶 606: 路径 (10, 10, 9, 8, 6, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ606 : Fin 3 → Fin 1
s₇₀ₗ606 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 607: 路径 (10, 10, 9, 8, 6, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ607 : Fin 1 → Fin 1
s₇₀ₗ607 = (λ { fzero → fzero })

--   叶 608: 路径 (10, 10, 9, 8, 6, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ608 : Fin 2 → Fin 1
s₇₀ₗ608 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 609: 路径 (10, 10, 9, 8, 6, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ609 : Fin 3 → Fin 1
s₇₀ₗ609 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 610: 路径 (10, 10, 9, 8, 6, 3, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ610 : Fin 1 → Fin 1
s₇₀ₗ610 = (λ { fzero → fzero })

--   叶 611: 路径 (10, 10, 9, 8, 6, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ611 : Fin 3 → Fin 1
s₇₀ₗ611 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 612: 路径 (10, 10, 9, 8, 6, 3, 2, 1), 选格 [7], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ612 : Fin 1 → Fin 1
s₇₀ₗ612 = (λ { fzero → fzero })

--   叶 613: 路径 (10, 10, 9, 8, 6, 3, 2, 2), 选格 [6, 7], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ613 : Fin 2 → Fin 1
s₇₀ₗ613 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 614: 路径 (10, 10, 9, 8, 6, 3, 3), 选格 [5, 6], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ614 : Fin 2 → Fin 1
s₇₀ₗ614 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 615: 路径 (10, 10, 9, 8, 6, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ615 : Fin 1 → Fin 1
s₇₀ₗ615 = (λ { fzero → fzero })

--   叶 616: 路径 (10, 10, 9, 8, 6, 5, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ616 : Fin 3 → Fin 1
s₇₀ₗ616 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 617: 路径 (10, 10, 9, 8, 6, 5, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ617 : Fin 1 → Fin 1
s₇₀ₗ617 = (λ { fzero → fzero })

--   叶 618: 路径 (10, 10, 9, 8, 6, 5, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ618 : Fin 3 → Fin 1
s₇₀ₗ618 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 619: 路径 (10, 10, 9, 8, 6, 5, 2, 1), 选格 [7], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ619 : Fin 1 → Fin 1
s₇₀ₗ619 = (λ { fzero → fzero })

--   叶 620: 路径 (10, 10, 9, 8, 6, 5, 2, 2), 选格 [6, 7], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ620 : Fin 2 → Fin 1
s₇₀ₗ620 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 621: 路径 (10, 10, 9, 8, 6, 5, 3, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ621 : Fin 3 → Fin 1
s₇₀ₗ621 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 622: 路径 (10, 10, 9, 8, 6, 5, 3, 1), 选格 [7], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ622 : Fin 1 → Fin 1
s₇₀ₗ622 = (λ { fzero → fzero })

--   叶 623: 路径 (10, 10, 9, 8, 6, 5, 3, 2, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₇₀ₗ623 : Fin 3 → Fin 1
s₇₀ₗ623 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 624: 路径 (10, 10, 9, 8, 6, 5, 3, 2, 1), 选格 [8], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ624 : Fin 1 → Fin 1
s₇₀ₗ624 = (λ { fzero → fzero })

--   叶 625: 路径 (10, 10, 9, 8, 6, 5, 3, 2, 2), 选格 [7, 8], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ625 : Fin 2 → Fin 1
s₇₀ₗ625 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 626: 路径 (10, 10, 9, 8, 6, 5, 3, 3), 选格 [6, 7], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ626 : Fin 2 → Fin 1
s₇₀ₗ626 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 627: 路径 (10, 10, 9, 8, 6, 5, 4), 选格 [6], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₇₀ₗ627 : Fin 1 → Fin 1
s₇₀ₗ627 = (λ { fzero → fzero })

--   叶 628: 路径 (10, 10, 9, 8, 6, 5, 5), 选格 [5, 6], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ628 : Fin 2 → Fin 1
s₇₀ₗ628 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 629: 路径 (10, 10, 9, 8, 6, 6), 选格 [4, 5], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ629 : Fin 2 → Fin 1
s₇₀ₗ629 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 630: 路径 (10, 10, 9, 8, 7), 选格 [4], 平面, 块 7; 证书: 轨道 16（backtracking, 11）
orth₇₀ₗ630 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₇₀ₚ7 c k) ⊗ (ω₇₀ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₇₀ₗ630 fzero fzero = refl
orth₇₀ₗ630 (fsuc fzero) fzero = refl

--   叶 631: 路径 (10, 10, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₇₀ₗ631 : Fin 2 → Fin 1
s₇₀ₗ631 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 632: 路径 (10, 10, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
orth₇₀ₗ632 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₇₀ₚ9 c k) ⊗ (ω₇₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₇₀ₗ632 fzero fzero = refl
orth₇₀ₗ632 fzero (fsuc fzero) = refl
orth₇₀ₗ632 (fsuc fzero) fzero = refl
orth₇₀ₗ632 (fsuc fzero) (fsuc fzero) = refl

--   叶 633: 路径 (10, 10, 10), 选格 [0, 1, 2], 平面, 块 10; 证书: 轨道 15（flatten, 9）
orth₇₀ₗ633 : ∀ (c : Fin 2) (q : Fin 3) → sumFin (λ k → (A₇₀ₚ10 c k) ⊗ (ω₇₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₇₀ₗ633 fzero fzero = refl
orth₇₀ₗ633 fzero (fsuc fzero) = refl
orth₇₀ₗ633 fzero (fsuc (fsuc fzero)) = refl
orth₇₀ₗ633 (fsuc fzero) fzero = refl
orth₇₀ₗ633 (fsuc fzero) (fsuc fzero) = refl
orth₇₀ₗ633 (fsuc fzero) (fsuc (fsuc fzero)) = refl

--   叶 634: 路径 (11), 选格 [0], 平面, 块 11; 证书: 轨道 16（backtracking, 11）
orth₇₀ₗ634 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₇₀ₚ11 c k) ⊗ (ω₇₀ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₇₀ₗ634 fzero fzero = refl
orth₇₀ₗ634 (fsuc fzero) fzero = refl

--   叶 635: 路径 (12), 选格 [0], 平面, 块 12; 证书: 轨道 16（backtracking, 11）
orth₇₀ₗ635 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₇₀ₚ12 c k) ⊗ (ω₇₀ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₇₀ₗ635 fzero fzero = refl
orth₇₀ₗ635 (fsuc fzero) fzero = refl

-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）
tree₇₀ : BT 13 12 3 ω₇₀ (Pos 3) (Out 3) T₇₀ zero ε 13
tree₇₀ = node (s≤s (s≤s z≤n))
  (λ {
    fzero h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
         )
      )
  ; (fsuc fzero) h → (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ1 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc fzero)) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ4 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ3 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc fzero))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ9 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ8 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ6 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) h → (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ11 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ24 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ23 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ22 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ20 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ18 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ17 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ15 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ13 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₇₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ50 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ48 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ47 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ46 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ45 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ43 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ42 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ41 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ40 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ38 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ37 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ36 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ33 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ32 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ31 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ28 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ27 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ26 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) h → leaf 2 1 A₇₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₇₀ₗ51 11 hyp₇₀ₚ7 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₇₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ104 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , leaf 2 1 A₇₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₇₀ₗ103 11 hyp₇₀ₚ7 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ101 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ100 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ99 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ98 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ97 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ96 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ95 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ93 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ92 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ91 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ90 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ89 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ88 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ87 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ86 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ85 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ83 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ82 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ81 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ80 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ78 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ77 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ75 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ74 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ73 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ72 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ71 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ70 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ69 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ68 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ67 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ65 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ64 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ63 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ62 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ60 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ59 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ58 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ56 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ55 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ54 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ53 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ52 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₇₀ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₇₀ₗ210 10 hyp₇₀ₚ9 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ209 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 2 1 A₇₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₇₀ₗ208 11 hyp₇₀ₚ7 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ207 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ206 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ205 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ204 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ203 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ202 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ201 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ200 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ199 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ198 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ197 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ196 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ195 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ194 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ193 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ192 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ191 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ190 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ189 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ188 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ186 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ185 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ184 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ183 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ182 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ181 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ180 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ179 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ178 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ177 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ176 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ175 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ174 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ173 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ172 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ171 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ170 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ169 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ168 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ167 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ166 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ165 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ164 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ163 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ162 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ161 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ160 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ159 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ158 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ157 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , leaf 2 1 A₇₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₇₀ₗ156 11 hyp₇₀ₚ7 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ155 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ154 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ153 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ152 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ151 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ150 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ149 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ148 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ147 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ146 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ145 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ144 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ143 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ142 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ141 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ140 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ139 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ138 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ137 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ136 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ134 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ133 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ132 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ131 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ130 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ129 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ128 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ127 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ126 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ125 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ124 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ123 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ122 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ121 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ120 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ119 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ118 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ116 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ115 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ114 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ113 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ112 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ111 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ110 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ108 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ107 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ106 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 3 A₇₀ₚ10 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₇₀ₗ633 9 hyp₇₀ₚ10 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₇₀ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₇₀ₗ632 10 hyp₇₀ₚ9 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ631 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 2 1 A₇₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₇₀ₗ630 11 hyp₇₀ₚ7 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ629 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ628 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ627 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ626 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ625 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                            , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ624 (λ { fzero → refl }) ≤-refl)
                            , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                                 ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ623 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                                 )
                              )
                           )
                         , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ622 (λ { fzero → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ621 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ620 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ619 (λ { fzero → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ618 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ617 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ616 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ615 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ614 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ613 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ612 (λ { fzero → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ611 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ610 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ609 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ608 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ607 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ606 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ605 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ604 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ603 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ602 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ601 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ600 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ599 (λ { fzero → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ598 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ597 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ596 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ595 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ594 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ593 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ592 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ591 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ590 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ589 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ588 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ587 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ586 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ585 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ584 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ583 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ582 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ581 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ580 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ579 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 2 1 A₇₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₇₀ₗ578 11 hyp₇₀ₚ7 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ577 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ576 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ575 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ574 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ573 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ572 (λ { fzero → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ571 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ570 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ569 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ568 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ567 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ566 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ565 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ564 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ563 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ562 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ561 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ560 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ559 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ558 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ557 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ556 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ555 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ554 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ553 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ552 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ551 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ550 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ549 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ548 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ547 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ546 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ545 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ544 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ543 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ542 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ541 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ540 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ539 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ538 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ537 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ536 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ535 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ534 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ533 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ532 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ531 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ530 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ529 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ528 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ527 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ526 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 2 1 A₇₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₇₀ₗ525 11 hyp₇₀ₚ7 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ524 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ523 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ522 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ521 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ520 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ519 (λ { fzero → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ518 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ517 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ516 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ515 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ514 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ513 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ512 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ511 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ510 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ509 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ508 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ507 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ506 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ505 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ504 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ503 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ502 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ501 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ500 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ499 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ498 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ497 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ496 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ495 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ494 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ493 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ492 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ491 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ490 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ489 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ488 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ487 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ486 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ485 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ484 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ483 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ482 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ481 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ480 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ479 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ478 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ477 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ476 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ475 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ474 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , leaf 2 1 A₇₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₇₀ₗ473 11 hyp₇₀ₚ7 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ472 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ471 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ470 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ469 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ468 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ467 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ466 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ465 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ464 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ463 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ462 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ461 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ460 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ459 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ458 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ457 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ456 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ455 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ454 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ453 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ452 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ451 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ450 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ449 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ448 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ447 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ446 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ445 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ444 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ443 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ442 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ441 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ440 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ439 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ438 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ437 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ436 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ435 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ434 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ433 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ432 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ431 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ430 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ429 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ428 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ427 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ426 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ425 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ424 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ423 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ422 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₇₀ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₇₀ₗ421 10 hyp₇₀ₚ9 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ420 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 2 1 A₇₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₇₀ₗ419 11 hyp₇₀ₚ7 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ418 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ417 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ416 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ415 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ414 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ413 (λ { fzero → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ412 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ411 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ410 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ409 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ408 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ407 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ406 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ405 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ404 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ403 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ402 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ401 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ400 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ399 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ398 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ397 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ396 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ395 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ394 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ393 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ392 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ391 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ390 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ389 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ388 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ387 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ386 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ385 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ384 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ383 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ382 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ381 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ380 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ379 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ378 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ377 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ376 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ375 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ374 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ373 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ372 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ371 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ370 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ369 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ368 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , leaf 2 1 A₇₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₇₀ₗ367 11 hyp₇₀ₚ7 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ366 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ365 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ364 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ363 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ362 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ361 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ360 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ359 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ358 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ357 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ356 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ355 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ354 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ353 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ352 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ351 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ350 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ349 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ348 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ347 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ346 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ345 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ344 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ343 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ342 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ341 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ340 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ339 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ338 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ337 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ336 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ335 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ334 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ333 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ332 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ331 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ330 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ329 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ328 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ327 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ326 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ325 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ324 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ323 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ322 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ321 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ320 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ319 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ318 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ317 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ316 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ315 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 2 1 A₇₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₇₀ₗ314 11 hyp₇₀ₚ7 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ313 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ312 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ311 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ310 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ309 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ308 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ307 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ306 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ305 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ304 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ303 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ302 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ301 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ300 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ299 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ298 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ297 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ296 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ295 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ294 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ293 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ292 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ291 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ290 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ289 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ288 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ287 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ286 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ285 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ284 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ283 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ282 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ281 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ280 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ279 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ278 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ277 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ276 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ275 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ274 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ273 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ272 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ271 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ270 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ269 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ268 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ267 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ266 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ265 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ264 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ263 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , leaf 2 1 A₇₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₇₀ₗ262 11 hyp₇₀ₚ7 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ261 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ260 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ259 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ258 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ257 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ256 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ255 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ254 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ253 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ252 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ251 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ250 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ249 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ248 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ247 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ246 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ245 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ244 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ243 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ242 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ241 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ240 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ239 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ238 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ237 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ236 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ235 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ234 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ233 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ232 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ231 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ230 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ229 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ228 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ227 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ226 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ225 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ224 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ223 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₇₀ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ222 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ221 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ220 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ219 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ218 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ217 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ216 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₇₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₇₀ₗ215 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ214 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ213 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₇₀ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₇₀ₗ212 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₇₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₇₀ₗ211 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) h → leaf 2 1 A₇₀ₚ11 (tab₁ fzero) (tab₁-inj fzero) orth₇₀ₗ634 11 hyp₇₀ₚ11 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) h → leaf 2 1 A₇₀ₚ12 (tab₁ fzero) (tab₁-inj fzero) orth₇₀ₗ635 11 hyp₇₀ₚ12 ≤-refl
  })

-- ★★ 轨道 70 上的张量至少 12 项
V₇₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₀) r → 12 ≤ r
V₇₀-bound r ρ = bt-sound ω₇₀ (Pos 3) (Out 3) T₇₀ fzero cov₇₀ tree₇₀ r (rank-ix B₇₀ ρ)
