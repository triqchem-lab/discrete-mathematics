{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy50GF3
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 50, 界 11）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: 243 片叶子（直线 0、平面 243）、128 个内部节点、13 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 1 个）;
--   树里有叶子只选路径的一部分（一般 mask）; mask 的格数分布 {1: 116, 2: 127}; 9 个块用共用的正交性表, 其余逐片写。
--   目标平面: 轨道 9（flatten, 9）; 轨道 10（flatten, 9）; 轨道 14（backtracking, 10）; 轨道 15（flatten, 9）。
--   模块的组织: 243 片叶子, 不超过 1000, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V₅₀-bound 都在这里。
--   理由是编译的峰值内存: 叶子少的条目一个模块就够了, 峰值不大（读数见 PROVEN §三十九）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V₅₀-bound: 轨道 50 上的张量至少 11 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（2665 行）, 不打算手读; 要读的话从 V₅₀-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy50GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₉; V₉-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₀; V₁₀-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₅; V₁₅-bound)

--------------------------------------------------------------------------------
-- §1 轨道 50: 000002100; 002000010; 000020001, 界 11
--------------------------------------------------------------------------------

B₅₀ : Fin 3 → Mat₃
B₅₀ fzero i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₅₀ (fsuc fzero) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₅₀ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

T₅₀ : Fin 3 → Pos 3 → Out 3 → Trit
T₅₀ = ix B₅₀

-- 十三条候选限制到 V 上的泛函
ω₅₀ : Fin 13 → Fin 3 → Trit
ω₅₀ fzero = vec₃ T₀ T₂ T₀
ω₅₀ (fsuc fzero) = vec₃ T₀ T₀ T₂
ω₅₀ (fsuc (fsuc fzero)) = vec₃ T₀ T₂ T₂
ω₅₀ (fsuc (fsuc (fsuc fzero))) = vec₃ T₀ T₁ T₂
ω₅₀ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₂ T₀ T₀
ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₂ T₂ T₀
ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₂ T₁ T₀
ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₂ T₀ T₂
ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₂ T₂ T₂
ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₂ T₁ T₂
ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₂ T₀ T₁
ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₂ T₂ T₁
ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₂ T₁ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₅₀ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₅₀ i k))))
go₅₀ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₅₀ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₂ (ω₅₀ (fsuc fzero)) refl refl refl k))
go₅₀ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₁ (ω₅₀ (fsuc fzero)) refl refl refl k))
go₅₀ T₀ T₁ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₂ (ω₅₀ fzero) refl refl refl k))
go₅₀ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₂ (ω₅₀ (fsuc (fsuc fzero))) refl refl refl k))
go₅₀ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₁ (ω₅₀ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₅₀ T₀ T₂ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₁ (ω₅₀ fzero) refl refl refl k))
go₅₀ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₂ (ω₅₀ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₅₀ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₁ (ω₅₀ (fsuc (fsuc fzero))) refl refl refl k))
go₅₀ T₁ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₂ (ω₅₀ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₅₀ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₂ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₅₀ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₂ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₅₀ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₂ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₅₀ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₂ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₅₀ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₂ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₅₀ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₂ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₅₀ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₂ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₅₀ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₂ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₅₀ T₂ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₁ (ω₅₀ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₅₀ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₁ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₅₀ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₁ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₅₀ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₁ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₅₀ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₁ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₅₀ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₁ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₅₀ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₁ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₅₀ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₁ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₅₀ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₁ (ω₅₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))

cov₅₀ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₅₀ i k))))
cov₅₀ a (k , hk) = go₅₀ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 9（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200002020（无转置）
L₅₀ₚ0 : Mat₃
L₅₀ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₀ₚ0 : Mat₃
R₅₀ₚ0 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₅₀ₚ0 : Mat₃
L̂₅₀ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₀ₚ0 : Mat₃
R̂₅₀ₚ0 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₅₀ₚ0 : Fin 2 → Mat₃
C₅₀ₚ0 k = (mm₃ L₅₀ₚ0 (mm₃ (B₉ k) R₅₀ₚ0))
A₅₀ₚ0 : Fin 2 → Fin 3 → Trit
A₅₀ₚ0 fzero = vec₃ T₂ T₀ T₀
A₅₀ₚ0 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₅₀ₚ0 : ∀ k i j → sumFin (λ l → (A₅₀ₚ0 k l) ⊗ (B₅₀ l i j)) ≡ (C₅₀ₚ0 k i j)
eqA₅₀ₚ0 fzero fzero fzero = refl
eqA₅₀ₚ0 fzero fzero (fsuc fzero) = refl
eqA₅₀ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ0 fzero (fsuc fzero) fzero = refl
eqA₅₀ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ0 (fsuc fzero) fzero fzero = refl
eqA₅₀ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₀ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₅₀ₚ0 (C₅₀ₚ0 k)) R̂₅₀ₚ0) i j ≡ (B₉ k i j)
eqB₅₀ₚ0 fzero fzero fzero = refl
eqB₅₀ₚ0 fzero fzero (fsuc fzero) = refl
eqB₅₀ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ0 fzero (fsuc fzero) fzero = refl
eqB₅₀ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ0 (fsuc fzero) fzero fzero = refl
eqB₅₀ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₀ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₀ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₀ₚ0 c k) ⊗ (T₅₀ k y z))) r → 9 ≤ r
hyp₅₀ₚ0 {r} ρ = V₉-bound r (transport-mat C₅₀ₚ0 L̂₅₀ₚ0 R̂₅₀ₚ0 B₉ eqB₅₀ₚ0 (to-basis C₅₀ₚ0 (leaf-coef B₅₀ A₅₀ₚ0 C₅₀ₚ0 eqA₅₀ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 64 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₀ₚ0 : Fin 1 → Fin 13
Sel₅₀ₚ0 fzero = fzero
o₅₀ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₀ₚ0 q ≡ i)) → sumFin (λ k → (A₅₀ₚ0 c k) ⊗ (ω₅₀ i k)) ≡ T₀
o₅₀ₚ0 fzero .(Sel₅₀ₚ0 fzero) (fzero , refl) = refl
o₅₀ₚ0 (fsuc fzero) .(Sel₅₀ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₀ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₀ₚ0 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₅₀ (Pos 3) (Out 3) T₅₀ (suc j) p b
lf₅₀ₚ0 pos pos-inj s pick h =
  leaf′ A₅₀ₚ0 pos pos-inj (λ q → Sel₅₀ₚ0 (s q)) pick (λ c q → o₅₀ₚ0 c (Sel₅₀ₚ0 (s q)) (s q , refl)) 9 hyp₅₀ₚ0 h

--   块 1: 目标轨道 10（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 020200002（无转置）
L₅₀ₚ1 : Mat₃
L₅₀ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₀ₚ1 : Mat₃
R₅₀ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₀ₚ1 : Mat₃
L̂₅₀ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₀ₚ1 : Mat₃
R̂₅₀ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₀ₚ1 : Fin 2 → Mat₃
C₅₀ₚ1 k = (mm₃ L₅₀ₚ1 (mm₃ (B₁₀ k) R₅₀ₚ1))
A₅₀ₚ1 : Fin 2 → Fin 3 → Trit
A₅₀ₚ1 fzero = vec₃ T₀ T₂ T₀
A₅₀ₚ1 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₅₀ₚ1 : ∀ k i j → sumFin (λ l → (A₅₀ₚ1 k l) ⊗ (B₅₀ l i j)) ≡ (C₅₀ₚ1 k i j)
eqA₅₀ₚ1 fzero fzero fzero = refl
eqA₅₀ₚ1 fzero fzero (fsuc fzero) = refl
eqA₅₀ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ1 fzero (fsuc fzero) fzero = refl
eqA₅₀ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ1 (fsuc fzero) fzero fzero = refl
eqA₅₀ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₀ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₅₀ₚ1 (C₅₀ₚ1 k)) R̂₅₀ₚ1) i j ≡ (B₁₀ k i j)
eqB₅₀ₚ1 fzero fzero fzero = refl
eqB₅₀ₚ1 fzero fzero (fsuc fzero) = refl
eqB₅₀ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ1 fzero (fsuc fzero) fzero = refl
eqB₅₀ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ1 (fsuc fzero) fzero fzero = refl
eqB₅₀ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₀ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₀ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₀ₚ1 c k) ⊗ (T₅₀ k y z))) r → 9 ≤ r
hyp₅₀ₚ1 {r} ρ = V₁₀-bound r (transport-mat C₅₀ₚ1 L̂₅₀ₚ1 R̂₅₀ₚ1 B₁₀ eqB₅₀ₚ1 (to-basis C₅₀ₚ1 (leaf-coef B₅₀ A₅₀ₚ1 C₅₀ₚ1 eqA₅₀ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 32 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₀ₚ1 : Fin 1 → Fin 13
Sel₅₀ₚ1 fzero = (fsuc fzero)
o₅₀ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₀ₚ1 q ≡ i)) → sumFin (λ k → (A₅₀ₚ1 c k) ⊗ (ω₅₀ i k)) ≡ T₀
o₅₀ₚ1 fzero .(Sel₅₀ₚ1 fzero) (fzero , refl) = refl
o₅₀ₚ1 (fsuc fzero) .(Sel₅₀ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₀ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₀ₚ1 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₅₀ (Pos 3) (Out 3) T₅₀ (suc j) p b
lf₅₀ₚ1 pos pos-inj s pick h =
  leaf′ A₅₀ₚ1 pos pos-inj (λ q → Sel₅₀ₚ1 (s q)) pick (λ c q → o₅₀ₚ1 c (Sel₅₀ₚ1 (s q)) (s q , refl)) 9 hyp₅₀ₚ1 h

--   块 2: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 210011001, q_t = 000000000, s_r = 200010122（无转置）
L₅₀ₚ2 : Mat₃
L₅₀ₚ2 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₀ₚ2 : Mat₃
R₅₀ₚ2 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₀ₚ2 : Mat₃
L̂₅₀ₚ2 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₀ₚ2 : Mat₃
R̂₅₀ₚ2 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₀ₚ2 : Fin 2 → Mat₃
C₅₀ₚ2 k = (mm₃ L₅₀ₚ2 (mm₃ (B₁₄ k) R₅₀ₚ2))
A₅₀ₚ2 : Fin 2 → Fin 3 → Trit
A₅₀ₚ2 fzero = vec₃ T₀ T₁ T₂
A₅₀ₚ2 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₅₀ₚ2 : ∀ k i j → sumFin (λ l → (A₅₀ₚ2 k l) ⊗ (B₅₀ l i j)) ≡ (C₅₀ₚ2 k i j)
eqA₅₀ₚ2 fzero fzero fzero = refl
eqA₅₀ₚ2 fzero fzero (fsuc fzero) = refl
eqA₅₀ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ2 fzero (fsuc fzero) fzero = refl
eqA₅₀ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ2 (fsuc fzero) fzero fzero = refl
eqA₅₀ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₀ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₅₀ₚ2 (C₅₀ₚ2 k)) R̂₅₀ₚ2) i j ≡ (B₁₄ k i j)
eqB₅₀ₚ2 fzero fzero fzero = refl
eqB₅₀ₚ2 fzero fzero (fsuc fzero) = refl
eqB₅₀ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ2 fzero (fsuc fzero) fzero = refl
eqB₅₀ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ2 (fsuc fzero) fzero fzero = refl
eqB₅₀ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₀ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₀ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₀ₚ2 c k) ⊗ (T₅₀ k y z))) r → 10 ≤ r
hyp₅₀ₚ2 {r} ρ = V₁₄-bound r (transport-mat C₅₀ₚ2 L̂₅₀ₚ2 R̂₅₀ₚ2 B₁₄ eqB₅₀ₚ2 (to-basis C₅₀ₚ2 (leaf-coef B₅₀ A₅₀ₚ2 C₅₀ₚ2 eqA₅₀ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 32 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₀ₚ2 : Fin 1 → Fin 13
Sel₅₀ₚ2 fzero = (fsuc (fsuc fzero))
o₅₀ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₀ₚ2 q ≡ i)) → sumFin (λ k → (A₅₀ₚ2 c k) ⊗ (ω₅₀ i k)) ≡ T₀
o₅₀ₚ2 fzero .(Sel₅₀ₚ2 fzero) (fzero , refl) = refl
o₅₀ₚ2 (fsuc fzero) .(Sel₅₀ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₀ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₀ₚ2 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₅₀ (Pos 3) (Out 3) T₅₀ (suc j) p b
lf₅₀ₚ2 pos pos-inj s pick h =
  leaf′ A₅₀ₚ2 pos pos-inj (λ q → Sel₅₀ₚ2 (s q)) pick (λ c q → o₅₀ₚ2 c (Sel₅₀ₚ2 (s q)) (s q , refl)) 10 hyp₅₀ₚ2 h

--   块 3: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 210021001, q_t = 000000000, s_r = 100010212（无转置）
L₅₀ₚ3 : Mat₃
L₅₀ₚ3 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₀ₚ3 : Mat₃
R₅₀ₚ3 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₀ₚ3 : Mat₃
L̂₅₀ₚ3 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₀ₚ3 : Mat₃
R̂₅₀ₚ3 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₀ₚ3 : Fin 2 → Mat₃
C₅₀ₚ3 k = (mm₃ L₅₀ₚ3 (mm₃ (B₁₄ k) R₅₀ₚ3))
A₅₀ₚ3 : Fin 2 → Fin 3 → Trit
A₅₀ₚ3 fzero = vec₃ T₀ T₁ T₁
A₅₀ₚ3 (fsuc fzero) = vec₃ T₁ T₀ T₀
eqA₅₀ₚ3 : ∀ k i j → sumFin (λ l → (A₅₀ₚ3 k l) ⊗ (B₅₀ l i j)) ≡ (C₅₀ₚ3 k i j)
eqA₅₀ₚ3 fzero fzero fzero = refl
eqA₅₀ₚ3 fzero fzero (fsuc fzero) = refl
eqA₅₀ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ3 fzero (fsuc fzero) fzero = refl
eqA₅₀ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ3 (fsuc fzero) fzero fzero = refl
eqA₅₀ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₀ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₅₀ₚ3 (C₅₀ₚ3 k)) R̂₅₀ₚ3) i j ≡ (B₁₄ k i j)
eqB₅₀ₚ3 fzero fzero fzero = refl
eqB₅₀ₚ3 fzero fzero (fsuc fzero) = refl
eqB₅₀ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ3 fzero (fsuc fzero) fzero = refl
eqB₅₀ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ3 (fsuc fzero) fzero fzero = refl
eqB₅₀ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₀ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₀ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₀ₚ3 c k) ⊗ (T₅₀ k y z))) r → 10 ≤ r
hyp₅₀ₚ3 {r} ρ = V₁₄-bound r (transport-mat C₅₀ₚ3 L̂₅₀ₚ3 R̂₅₀ₚ3 B₁₄ eqB₅₀ₚ3 (to-basis C₅₀ₚ3 (leaf-coef B₅₀ A₅₀ₚ3 C₅₀ₚ3 eqA₅₀ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 32 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₀ₚ3 : Fin 1 → Fin 13
Sel₅₀ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₅₀ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₀ₚ3 q ≡ i)) → sumFin (λ k → (A₅₀ₚ3 c k) ⊗ (ω₅₀ i k)) ≡ T₀
o₅₀ₚ3 fzero .(Sel₅₀ₚ3 fzero) (fzero , refl) = refl
o₅₀ₚ3 (fsuc fzero) .(Sel₅₀ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₀ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₀ₚ3 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₅₀ (Pos 3) (Out 3) T₅₀ (suc j) p b
lf₅₀ₚ3 pos pos-inj s pick h =
  leaf′ A₅₀ₚ3 pos pos-inj (λ q → Sel₅₀ₚ3 (s q)) pick (λ c q → o₅₀ₚ3 c (Sel₅₀ₚ3 (s q)) (s q , refl)) 10 hyp₅₀ₚ3 h

--   块 4: 目标轨道 9（flatten, 界 9）, 见证 q_l = 100010001, q_t = 100000000, s_r = 200002020（有转置）
L₅₀ₚ4 : Mat₃
L₅₀ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₀ₚ4 : Mat₃
R₅₀ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₅₀ₚ4 : Mat₃
L̂₅₀ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₀ₚ4 : Mat₃
R̂₅₀ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₅₀ₚ4 : Fin 2 → Mat₃
C₅₀ₚ4 k = (tr₃ (mm₃ L₅₀ₚ4 (mm₃ (B₉ k) R₅₀ₚ4)))
A₅₀ₚ4 : Fin 2 → Fin 3 → Trit
A₅₀ₚ4 fzero = vec₃ T₀ T₁ T₀
A₅₀ₚ4 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₅₀ₚ4 : ∀ k i j → sumFin (λ l → (A₅₀ₚ4 k l) ⊗ (B₅₀ l i j)) ≡ (C₅₀ₚ4 k i j)
eqA₅₀ₚ4 fzero fzero fzero = refl
eqA₅₀ₚ4 fzero fzero (fsuc fzero) = refl
eqA₅₀ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ4 fzero (fsuc fzero) fzero = refl
eqA₅₀ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ4 (fsuc fzero) fzero fzero = refl
eqA₅₀ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₀ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₅₀ₚ4 (tr₃ (C₅₀ₚ4 k))) R̂₅₀ₚ4) i j ≡ (B₉ k i j)
eqB₅₀ₚ4 fzero fzero fzero = refl
eqB₅₀ₚ4 fzero fzero (fsuc fzero) = refl
eqB₅₀ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ4 fzero (fsuc fzero) fzero = refl
eqB₅₀ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ4 (fsuc fzero) fzero fzero = refl
eqB₅₀ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₀ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₀ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₀ₚ4 c k) ⊗ (T₅₀ k y z))) r → 9 ≤ r
hyp₅₀ₚ4 {r} ρ = V₉-bound r (transport-matᵀ C₅₀ₚ4 L̂₅₀ₚ4 R̂₅₀ₚ4 B₉ eqB₅₀ₚ4 (to-basis C₅₀ₚ4 (leaf-coef B₅₀ A₅₀ₚ4 C₅₀ₚ4 eqA₅₀ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₀ₚ4 : Fin 1 → Fin 13
Sel₅₀ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₅₀ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₀ₚ4 q ≡ i)) → sumFin (λ k → (A₅₀ₚ4 c k) ⊗ (ω₅₀ i k)) ≡ T₀
o₅₀ₚ4 fzero .(Sel₅₀ₚ4 fzero) (fzero , refl) = refl
o₅₀ₚ4 (fsuc fzero) .(Sel₅₀ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₀ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₀ₚ4 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₅₀ (Pos 3) (Out 3) T₅₀ (suc j) p b
lf₅₀ₚ4 pos pos-inj s pick h =
  leaf′ A₅₀ₚ4 pos pos-inj (λ q → Sel₅₀ₚ4 (s q)) pick (λ c q → o₅₀ₚ4 c (Sel₅₀ₚ4 (s q)) (s q , refl)) 9 hyp₅₀ₚ4 h

--   块 5: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 210001010, q_t = 000000000, s_r = 220200002（无转置）
L₅₀ₚ5 : Mat₃
L₅₀ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₀ₚ5 : Mat₃
R₅₀ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₀ₚ5 : Mat₃
L̂₅₀ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₅₀ₚ5 : Mat₃
R̂₅₀ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₀ₚ5 : Fin 2 → Mat₃
C₅₀ₚ5 k = (mm₃ L₅₀ₚ5 (mm₃ (B₁₄ k) R₅₀ₚ5))
A₅₀ₚ5 : Fin 2 → Fin 3 → Trit
A₅₀ₚ5 fzero = vec₃ T₂ T₁ T₀
A₅₀ₚ5 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₅₀ₚ5 : ∀ k i j → sumFin (λ l → (A₅₀ₚ5 k l) ⊗ (B₅₀ l i j)) ≡ (C₅₀ₚ5 k i j)
eqA₅₀ₚ5 fzero fzero fzero = refl
eqA₅₀ₚ5 fzero fzero (fsuc fzero) = refl
eqA₅₀ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ5 fzero (fsuc fzero) fzero = refl
eqA₅₀ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ5 (fsuc fzero) fzero fzero = refl
eqA₅₀ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₀ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₅₀ₚ5 (C₅₀ₚ5 k)) R̂₅₀ₚ5) i j ≡ (B₁₄ k i j)
eqB₅₀ₚ5 fzero fzero fzero = refl
eqB₅₀ₚ5 fzero fzero (fsuc fzero) = refl
eqB₅₀ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ5 fzero (fsuc fzero) fzero = refl
eqB₅₀ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ5 (fsuc fzero) fzero fzero = refl
eqB₅₀ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₀ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₀ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₀ₚ5 c k) ⊗ (T₅₀ k y z))) r → 10 ≤ r
hyp₅₀ₚ5 {r} ρ = V₁₄-bound r (transport-mat C₅₀ₚ5 L̂₅₀ₚ5 R̂₅₀ₚ5 B₁₄ eqB₅₀ₚ5 (to-basis C₅₀ₚ5 (leaf-coef B₅₀ A₅₀ₚ5 C₅₀ₚ5 eqA₅₀ₚ5 ρ)))

--   这一块的叶子用到的候选编号（升序）[5], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₀ₚ5 : Fin 1 → Fin 13
Sel₅₀ₚ5 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
o₅₀ₚ5 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₀ₚ5 q ≡ i)) → sumFin (λ k → (A₅₀ₚ5 c k) ⊗ (ω₅₀ i k)) ≡ T₀
o₅₀ₚ5 fzero .(Sel₅₀ₚ5 fzero) (fzero , refl) = refl
o₅₀ₚ5 (fsuc fzero) .(Sel₅₀ₚ5 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₀ₚ5 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₀ₚ5 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₅₀ (Pos 3) (Out 3) T₅₀ (suc j) p b
lf₅₀ₚ5 pos pos-inj s pick h =
  leaf′ A₅₀ₚ5 pos pos-inj (λ q → Sel₅₀ₚ5 (s q)) pick (λ c q → o₅₀ₚ5 c (Sel₅₀ₚ5 (s q)) (s q , refl)) 10 hyp₅₀ₚ5 h

--   块 6: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 110001010, q_t = 000000000, s_r = 120200002（无转置）
L₅₀ₚ6 : Mat₃
L₅₀ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₀ₚ6 : Mat₃
R₅₀ₚ6 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₀ₚ6 : Mat₃
L̂₅₀ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₅₀ₚ6 : Mat₃
R̂₅₀ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₀ₚ6 : Fin 2 → Mat₃
C₅₀ₚ6 k = (mm₃ L₅₀ₚ6 (mm₃ (B₁₄ k) R₅₀ₚ6))
A₅₀ₚ6 : Fin 2 → Fin 3 → Trit
A₅₀ₚ6 fzero = vec₃ T₂ T₂ T₀
A₅₀ₚ6 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₅₀ₚ6 : ∀ k i j → sumFin (λ l → (A₅₀ₚ6 k l) ⊗ (B₅₀ l i j)) ≡ (C₅₀ₚ6 k i j)
eqA₅₀ₚ6 fzero fzero fzero = refl
eqA₅₀ₚ6 fzero fzero (fsuc fzero) = refl
eqA₅₀ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ6 fzero (fsuc fzero) fzero = refl
eqA₅₀ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ6 (fsuc fzero) fzero fzero = refl
eqA₅₀ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₀ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₅₀ₚ6 (C₅₀ₚ6 k)) R̂₅₀ₚ6) i j ≡ (B₁₄ k i j)
eqB₅₀ₚ6 fzero fzero fzero = refl
eqB₅₀ₚ6 fzero fzero (fsuc fzero) = refl
eqB₅₀ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ6 fzero (fsuc fzero) fzero = refl
eqB₅₀ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ6 (fsuc fzero) fzero fzero = refl
eqB₅₀ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₀ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₀ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₀ₚ6 c k) ⊗ (T₅₀ k y z))) r → 10 ≤ r
hyp₅₀ₚ6 {r} ρ = V₁₄-bound r (transport-mat C₅₀ₚ6 L̂₅₀ₚ6 R̂₅₀ₚ6 B₁₄ eqB₅₀ₚ6 (to-basis C₅₀ₚ6 (leaf-coef B₅₀ A₅₀ₚ6 C₅₀ₚ6 eqA₅₀ₚ6 ρ)))

--   这一块的叶子用到的候选编号（升序）[6], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₀ₚ6 : Fin 1 → Fin 13
Sel₅₀ₚ6 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
o₅₀ₚ6 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₀ₚ6 q ≡ i)) → sumFin (λ k → (A₅₀ₚ6 c k) ⊗ (ω₅₀ i k)) ≡ T₀
o₅₀ₚ6 fzero .(Sel₅₀ₚ6 fzero) (fzero , refl) = refl
o₅₀ₚ6 (fsuc fzero) .(Sel₅₀ₚ6 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₀ₚ6 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₀ₚ6 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₅₀ (Pos 3) (Out 3) T₅₀ (suc j) p b
lf₅₀ₚ6 pos pos-inj s pick h =
  leaf′ A₅₀ₚ6 pos pos-inj (λ q → Sel₅₀ₚ6 (s q)) pick (λ c q → o₅₀ₚ6 c (Sel₅₀ₚ6 (s q)) (s q , refl)) 10 hyp₅₀ₚ6 h

--   块 7: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010001201, q_t = 000000000, s_r = 111100020（无转置）
L₅₀ₚ7 : Mat₃
L₅₀ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₀ₚ7 : Mat₃
R₅₀ₚ7 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₀ₚ7 : Mat₃
L̂₅₀ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₅₀ₚ7 : Mat₃
R̂₅₀ₚ7 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₅₀ₚ7 : Fin 2 → Mat₃
C₅₀ₚ7 k = (mm₃ L₅₀ₚ7 (mm₃ (B₁₄ k) R₅₀ₚ7))
A₅₀ₚ7 : Fin 2 → Fin 3 → Trit
A₅₀ₚ7 fzero = vec₃ T₁ T₀ T₂
A₅₀ₚ7 (fsuc fzero) = vec₃ T₀ T₁ T₀
eqA₅₀ₚ7 : ∀ k i j → sumFin (λ l → (A₅₀ₚ7 k l) ⊗ (B₅₀ l i j)) ≡ (C₅₀ₚ7 k i j)
eqA₅₀ₚ7 fzero fzero fzero = refl
eqA₅₀ₚ7 fzero fzero (fsuc fzero) = refl
eqA₅₀ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ7 fzero (fsuc fzero) fzero = refl
eqA₅₀ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ7 (fsuc fzero) fzero fzero = refl
eqA₅₀ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₀ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₅₀ₚ7 (C₅₀ₚ7 k)) R̂₅₀ₚ7) i j ≡ (B₁₄ k i j)
eqB₅₀ₚ7 fzero fzero fzero = refl
eqB₅₀ₚ7 fzero fzero (fsuc fzero) = refl
eqB₅₀ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ7 fzero (fsuc fzero) fzero = refl
eqB₅₀ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ7 (fsuc fzero) fzero fzero = refl
eqB₅₀ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₀ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₀ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₀ₚ7 c k) ⊗ (T₅₀ k y z))) r → 10 ≤ r
hyp₅₀ₚ7 {r} ρ = V₁₄-bound r (transport-mat C₅₀ₚ7 L̂₅₀ₚ7 R̂₅₀ₚ7 B₁₄ eqB₅₀ₚ7 (to-basis C₅₀ₚ7 (leaf-coef B₅₀ A₅₀ₚ7 C₅₀ₚ7 eqA₅₀ₚ7 ρ)))

--   这一块的叶子用到的候选编号（升序）[7], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₀ₚ7 : Fin 1 → Fin 13
Sel₅₀ₚ7 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
o₅₀ₚ7 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₀ₚ7 q ≡ i)) → sumFin (λ k → (A₅₀ₚ7 c k) ⊗ (ω₅₀ i k)) ≡ T₀
o₅₀ₚ7 fzero .(Sel₅₀ₚ7 fzero) (fzero , refl) = refl
o₅₀ₚ7 (fsuc fzero) .(Sel₅₀ₚ7 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₀ₚ7 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₀ₚ7 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₅₀ (Pos 3) (Out 3) T₅₀ (suc j) p b
lf₅₀ₚ7 pos pos-inj s pick h =
  leaf′ A₅₀ₚ7 pos pos-inj (λ q → Sel₅₀ₚ7 (s q)) pick (λ c q → o₅₀ₚ7 c (Sel₅₀ₚ7 (s q)) (s q , refl)) 10 hyp₅₀ₚ7 h

--   块 8: 目标轨道 15（flatten, 界 9）, 见证 q_l = 011001210, q_t = 000000000, s_r = 111100220（无转置）
L₅₀ₚ8 : Mat₃
L₅₀ₚ8 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₀ₚ8 : Mat₃
R₅₀ₚ8 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₀ₚ8 : Mat₃
L̂₅₀ₚ8 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₅₀ₚ8 : Mat₃
R̂₅₀ₚ8 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₅₀ₚ8 : Fin 2 → Mat₃
C₅₀ₚ8 k = (mm₃ L₅₀ₚ8 (mm₃ (B₁₅ k) R₅₀ₚ8))
A₅₀ₚ8 : Fin 2 → Fin 3 → Trit
A₅₀ₚ8 fzero = vec₃ T₁ T₀ T₂
A₅₀ₚ8 (fsuc fzero) = vec₃ T₀ T₁ T₂
eqA₅₀ₚ8 : ∀ k i j → sumFin (λ l → (A₅₀ₚ8 k l) ⊗ (B₅₀ l i j)) ≡ (C₅₀ₚ8 k i j)
eqA₅₀ₚ8 fzero fzero fzero = refl
eqA₅₀ₚ8 fzero fzero (fsuc fzero) = refl
eqA₅₀ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ8 fzero (fsuc fzero) fzero = refl
eqA₅₀ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ8 (fsuc fzero) fzero fzero = refl
eqA₅₀ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₀ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₅₀ₚ8 (C₅₀ₚ8 k)) R̂₅₀ₚ8) i j ≡ (B₁₅ k i j)
eqB₅₀ₚ8 fzero fzero fzero = refl
eqB₅₀ₚ8 fzero fzero (fsuc fzero) = refl
eqB₅₀ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ8 fzero (fsuc fzero) fzero = refl
eqB₅₀ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ8 (fsuc fzero) fzero fzero = refl
eqB₅₀ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₀ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₀ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₀ₚ8 c k) ⊗ (T₅₀ k y z))) r → 9 ≤ r
hyp₅₀ₚ8 {r} ρ = V₁₅-bound r (transport-mat C₅₀ₚ8 L̂₅₀ₚ8 R̂₅₀ₚ8 B₁₅ eqB₅₀ₚ8 (to-basis C₅₀ₚ8 (leaf-coef B₅₀ A₅₀ₚ8 C₅₀ₚ8 eqA₅₀ₚ8 ρ)))

--   这一块的叶子用到的候选编号（升序）[8], 叶子 8 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₀ₚ8 : Fin 1 → Fin 13
Sel₅₀ₚ8 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
o₅₀ₚ8 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₀ₚ8 q ≡ i)) → sumFin (λ k → (A₅₀ₚ8 c k) ⊗ (ω₅₀ i k)) ≡ T₀
o₅₀ₚ8 fzero .(Sel₅₀ₚ8 fzero) (fzero , refl) = refl
o₅₀ₚ8 (fsuc fzero) .(Sel₅₀ₚ8 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₀ₚ8 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₀ₚ8 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₅₀ (Pos 3) (Out 3) T₅₀ (suc j) p b
lf₅₀ₚ8 pos pos-inj s pick h =
  leaf′ A₅₀ₚ8 pos pos-inj (λ q → Sel₅₀ₚ8 (s q)) pick (λ c q → o₅₀ₚ8 c (Sel₅₀ₚ8 (s q)) (s q , refl)) 9 hyp₅₀ₚ8 h

--   块 9: 目标轨道 15（flatten, 界 9）, 见证 q_l = 021111001, q_t = 000000000, s_r = 200222120（无转置）
L₅₀ₚ9 : Mat₃
L₅₀ₚ9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₀ₚ9 : Mat₃
R₅₀ₚ9 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₀ₚ9 : Mat₃
L̂₅₀ₚ9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₀ₚ9 : Mat₃
R̂₅₀ₚ9 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₅₀ₚ9 : Fin 2 → Mat₃
C₅₀ₚ9 k = (mm₃ L₅₀ₚ9 (mm₃ (B₁₅ k) R₅₀ₚ9))
A₅₀ₚ9 : Fin 2 → Fin 3 → Trit
A₅₀ₚ9 fzero = vec₃ T₀ T₁ T₁
A₅₀ₚ9 (fsuc fzero) = vec₃ T₂ T₀ T₁
eqA₅₀ₚ9 : ∀ k i j → sumFin (λ l → (A₅₀ₚ9 k l) ⊗ (B₅₀ l i j)) ≡ (C₅₀ₚ9 k i j)
eqA₅₀ₚ9 fzero fzero fzero = refl
eqA₅₀ₚ9 fzero fzero (fsuc fzero) = refl
eqA₅₀ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ9 fzero (fsuc fzero) fzero = refl
eqA₅₀ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ9 (fsuc fzero) fzero fzero = refl
eqA₅₀ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₀ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₅₀ₚ9 (C₅₀ₚ9 k)) R̂₅₀ₚ9) i j ≡ (B₁₅ k i j)
eqB₅₀ₚ9 fzero fzero fzero = refl
eqB₅₀ₚ9 fzero fzero (fsuc fzero) = refl
eqB₅₀ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ9 fzero (fsuc fzero) fzero = refl
eqB₅₀ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ9 (fsuc fzero) fzero fzero = refl
eqB₅₀ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₀ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₀ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₀ₚ9 c k) ⊗ (T₅₀ k y z))) r → 9 ≤ r
hyp₅₀ₚ9 {r} ρ = V₁₅-bound r (transport-mat C₅₀ₚ9 L̂₅₀ₚ9 R̂₅₀ₚ9 B₁₅ eqB₅₀ₚ9 (to-basis C₅₀ₚ9 (leaf-coef B₅₀ A₅₀ₚ9 C₅₀ₚ9 eqA₅₀ₚ9 ρ)))


--   块 10: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010001101, q_t = 000000000, s_r = 112200020（无转置）
L₅₀ₚ10 : Mat₃
L₅₀ₚ10 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₀ₚ10 : Mat₃
R₅₀ₚ10 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₀ₚ10 : Mat₃
L̂₅₀ₚ10 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₅₀ₚ10 : Mat₃
R̂₅₀ₚ10 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₅₀ₚ10 : Fin 2 → Mat₃
C₅₀ₚ10 k = (mm₃ L₅₀ₚ10 (mm₃ (B₁₄ k) R₅₀ₚ10))
A₅₀ₚ10 : Fin 2 → Fin 3 → Trit
A₅₀ₚ10 fzero = vec₃ T₂ T₀ T₂
A₅₀ₚ10 (fsuc fzero) = vec₃ T₀ T₁ T₀
eqA₅₀ₚ10 : ∀ k i j → sumFin (λ l → (A₅₀ₚ10 k l) ⊗ (B₅₀ l i j)) ≡ (C₅₀ₚ10 k i j)
eqA₅₀ₚ10 fzero fzero fzero = refl
eqA₅₀ₚ10 fzero fzero (fsuc fzero) = refl
eqA₅₀ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ10 fzero (fsuc fzero) fzero = refl
eqA₅₀ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ10 (fsuc fzero) fzero fzero = refl
eqA₅₀ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₀ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₅₀ₚ10 (C₅₀ₚ10 k)) R̂₅₀ₚ10) i j ≡ (B₁₄ k i j)
eqB₅₀ₚ10 fzero fzero fzero = refl
eqB₅₀ₚ10 fzero fzero (fsuc fzero) = refl
eqB₅₀ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ10 fzero (fsuc fzero) fzero = refl
eqB₅₀ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ10 (fsuc fzero) fzero fzero = refl
eqB₅₀ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₀ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₀ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₀ₚ10 c k) ⊗ (T₅₀ k y z))) r → 10 ≤ r
hyp₅₀ₚ10 {r} ρ = V₁₄-bound r (transport-mat C₅₀ₚ10 L̂₅₀ₚ10 R̂₅₀ₚ10 B₁₄ eqB₅₀ₚ10 (to-basis C₅₀ₚ10 (leaf-coef B₅₀ A₅₀ₚ10 C₅₀ₚ10 eqA₅₀ₚ10 ρ)))


--   块 11: 目标轨道 15（flatten, 界 9）, 见证 q_l = 021001210, q_t = 000000000, s_r = 221100220（无转置）
L₅₀ₚ11 : Mat₃
L₅₀ₚ11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₀ₚ11 : Mat₃
R₅₀ₚ11 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₀ₚ11 : Mat₃
L̂₅₀ₚ11 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₅₀ₚ11 : Mat₃
R̂₅₀ₚ11 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₅₀ₚ11 : Fin 2 → Mat₃
C₅₀ₚ11 k = (mm₃ L₅₀ₚ11 (mm₃ (B₁₅ k) R₅₀ₚ11))
A₅₀ₚ11 : Fin 2 → Fin 3 → Trit
A₅₀ₚ11 fzero = vec₃ T₁ T₀ T₁
A₅₀ₚ11 (fsuc fzero) = vec₃ T₀ T₁ T₁
eqA₅₀ₚ11 : ∀ k i j → sumFin (λ l → (A₅₀ₚ11 k l) ⊗ (B₅₀ l i j)) ≡ (C₅₀ₚ11 k i j)
eqA₅₀ₚ11 fzero fzero fzero = refl
eqA₅₀ₚ11 fzero fzero (fsuc fzero) = refl
eqA₅₀ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ11 fzero (fsuc fzero) fzero = refl
eqA₅₀ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ11 (fsuc fzero) fzero fzero = refl
eqA₅₀ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₀ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₅₀ₚ11 (C₅₀ₚ11 k)) R̂₅₀ₚ11) i j ≡ (B₁₅ k i j)
eqB₅₀ₚ11 fzero fzero fzero = refl
eqB₅₀ₚ11 fzero fzero (fsuc fzero) = refl
eqB₅₀ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ11 fzero (fsuc fzero) fzero = refl
eqB₅₀ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ11 (fsuc fzero) fzero fzero = refl
eqB₅₀ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₀ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₀ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₀ₚ11 c k) ⊗ (T₅₀ k y z))) r → 9 ≤ r
hyp₅₀ₚ11 {r} ρ = V₁₅-bound r (transport-mat C₅₀ₚ11 L̂₅₀ₚ11 R̂₅₀ₚ11 B₁₅ eqB₅₀ₚ11 (to-basis C₅₀ₚ11 (leaf-coef B₅₀ A₅₀ₚ11 C₅₀ₚ11 eqA₅₀ₚ11 ρ)))


--   块 12: 目标轨道 15（flatten, 界 9）, 见证 q_l = 221011001, q_t = 000000000, s_r = 100210112（无转置）
L₅₀ₚ12 : Mat₃
L₅₀ₚ12 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₀ₚ12 : Mat₃
R₅₀ₚ12 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₀ₚ12 : Mat₃
L̂₅₀ₚ12 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₀ₚ12 : Mat₃
R̂₅₀ₚ12 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₀ₚ12 : Fin 2 → Mat₃
C₅₀ₚ12 k = (mm₃ L₅₀ₚ12 (mm₃ (B₁₅ k) R₅₀ₚ12))
A₅₀ₚ12 : Fin 2 → Fin 3 → Trit
A₅₀ₚ12 fzero = vec₃ T₀ T₁ T₂
A₅₀ₚ12 (fsuc fzero) = vec₃ T₁ T₁ T₀
eqA₅₀ₚ12 : ∀ k i j → sumFin (λ l → (A₅₀ₚ12 k l) ⊗ (B₅₀ l i j)) ≡ (C₅₀ₚ12 k i j)
eqA₅₀ₚ12 fzero fzero fzero = refl
eqA₅₀ₚ12 fzero fzero (fsuc fzero) = refl
eqA₅₀ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ12 fzero (fsuc fzero) fzero = refl
eqA₅₀ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ12 (fsuc fzero) fzero fzero = refl
eqA₅₀ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₀ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₅₀ₚ12 (C₅₀ₚ12 k)) R̂₅₀ₚ12) i j ≡ (B₁₅ k i j)
eqB₅₀ₚ12 fzero fzero fzero = refl
eqB₅₀ₚ12 fzero fzero (fsuc fzero) = refl
eqB₅₀ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ12 fzero (fsuc fzero) fzero = refl
eqB₅₀ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ12 (fsuc fzero) fzero fzero = refl
eqB₅₀ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₀ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₀ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₀ₚ12 c k) ⊗ (T₅₀ k y z))) r → 9 ≤ r
hyp₅₀ₚ12 {r} ρ = V₁₅-bound r (transport-mat C₅₀ₚ12 L̂₅₀ₚ12 R̂₅₀ₚ12 B₁₅ eqB₅₀ₚ12 (to-basis C₅₀ₚ12 (leaf-coef B₅₀ A₅₀ₚ12 C₅₀ₚ12 eqA₅₀ₚ12 ρ)))


-- 叶子（243 片: 直线 0、平面 243）: 路径、mask 选中的格（证书从最早的一格数起; 内核的 path-nth 从最新数起, 所以格取 n−1−格）
--   叶 0: 路径 (0, 0), 选格 [0, 1], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ0 : Fin 2 → Fin 1
s₅₀ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1: 路径 (1, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ1 : Fin 2 → Fin 1
s₅₀ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2: 路径 (1, 1), 选格 [0, 1], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ2 : Fin 2 → Fin 1
s₅₀ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 3: 路径 (2), 选格 [0], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ3 : Fin 1 → Fin 1
s₅₀ₗ3 = (λ { fzero → fzero })

--   叶 4: 路径 (3), 选格 [0], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ4 : Fin 1 → Fin 1
s₅₀ₗ4 = (λ { fzero → fzero })

--   叶 5: 路径 (4, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ5 : Fin 2 → Fin 1
s₅₀ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 6: 路径 (4, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ6 : Fin 2 → Fin 1
s₅₀ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 7: 路径 (4, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ7 : Fin 2 → Fin 1
s₅₀ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 8: 路径 (4, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ8 : Fin 1 → Fin 1
s₅₀ₗ8 = (λ { fzero → fzero })

--   叶 9: 路径 (4, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ9 : Fin 1 → Fin 1
s₅₀ₗ9 = (λ { fzero → fzero })

--   叶 10: 路径 (4, 4), 选格 [0, 1], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ10 : Fin 2 → Fin 1
s₅₀ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 11: 路径 (5), 选格 [0], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ11 : Fin 1 → Fin 1
s₅₀ₗ11 = (λ { fzero → fzero })

--   叶 12: 路径 (6), 选格 [0], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ12 : Fin 1 → Fin 1
s₅₀ₗ12 = (λ { fzero → fzero })

--   叶 13: 路径 (7), 选格 [0], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ13 : Fin 1 → Fin 1
s₅₀ₗ13 = (λ { fzero → fzero })

--   叶 14: 路径 (8, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ14 : Fin 2 → Fin 1
s₅₀ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 15: 路径 (8, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ15 : Fin 2 → Fin 1
s₅₀ₗ15 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 16: 路径 (8, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ16 : Fin 2 → Fin 1
s₅₀ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 17: 路径 (8, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ17 : Fin 1 → Fin 1
s₅₀ₗ17 = (λ { fzero → fzero })

--   叶 18: 路径 (8, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ18 : Fin 1 → Fin 1
s₅₀ₗ18 = (λ { fzero → fzero })

--   叶 19: 路径 (8, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ19 : Fin 2 → Fin 1
s₅₀ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 20: 路径 (8, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ20 : Fin 2 → Fin 1
s₅₀ₗ20 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 21: 路径 (8, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ21 : Fin 2 → Fin 1
s₅₀ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 22: 路径 (8, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ22 : Fin 1 → Fin 1
s₅₀ₗ22 = (λ { fzero → fzero })

--   叶 23: 路径 (8, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ23 : Fin 1 → Fin 1
s₅₀ₗ23 = (λ { fzero → fzero })

--   叶 24: 路径 (8, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ24 : Fin 2 → Fin 1
s₅₀ₗ24 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 25: 路径 (8, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ25 : Fin 1 → Fin 1
s₅₀ₗ25 = (λ { fzero → fzero })

--   叶 26: 路径 (8, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ26 : Fin 1 → Fin 1
s₅₀ₗ26 = (λ { fzero → fzero })

--   叶 27: 路径 (8, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ27 : Fin 1 → Fin 1
s₅₀ₗ27 = (λ { fzero → fzero })

--   叶 28: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ28 : Fin 2 → Fin 1
s₅₀ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 29: 路径 (9, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ29 : Fin 2 → Fin 1
s₅₀ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 30: 路径 (9, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ30 : Fin 2 → Fin 1
s₅₀ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 31: 路径 (9, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ31 : Fin 2 → Fin 1
s₅₀ₗ31 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 32: 路径 (9, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ32 : Fin 1 → Fin 1
s₅₀ₗ32 = (λ { fzero → fzero })

--   叶 33: 路径 (9, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ33 : Fin 1 → Fin 1
s₅₀ₗ33 = (λ { fzero → fzero })

--   叶 34: 路径 (9, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ34 : Fin 2 → Fin 1
s₅₀ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 35: 路径 (9, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ35 : Fin 2 → Fin 1
s₅₀ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 36: 路径 (9, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ36 : Fin 2 → Fin 1
s₅₀ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 37: 路径 (9, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ37 : Fin 1 → Fin 1
s₅₀ₗ37 = (λ { fzero → fzero })

--   叶 38: 路径 (9, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ38 : Fin 1 → Fin 1
s₅₀ₗ38 = (λ { fzero → fzero })

--   叶 39: 路径 (9, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ39 : Fin 2 → Fin 1
s₅₀ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 40: 路径 (9, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ40 : Fin 1 → Fin 1
s₅₀ₗ40 = (λ { fzero → fzero })

--   叶 41: 路径 (9, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ41 : Fin 1 → Fin 1
s₅₀ₗ41 = (λ { fzero → fzero })

--   叶 42: 路径 (9, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ42 : Fin 1 → Fin 1
s₅₀ₗ42 = (λ { fzero → fzero })

--   叶 43: 路径 (9, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ43 : Fin 2 → Fin 1
s₅₀ₗ43 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 44: 路径 (9, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ44 : Fin 2 → Fin 1
s₅₀ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 45: 路径 (9, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ45 : Fin 2 → Fin 1
s₅₀ₗ45 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 46: 路径 (9, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ46 : Fin 1 → Fin 1
s₅₀ₗ46 = (λ { fzero → fzero })

--   叶 47: 路径 (9, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ47 : Fin 1 → Fin 1
s₅₀ₗ47 = (λ { fzero → fzero })

--   叶 48: 路径 (9, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ48 : Fin 2 → Fin 1
s₅₀ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 49: 路径 (9, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ49 : Fin 2 → Fin 1
s₅₀ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 50: 路径 (9, 8, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ50 : Fin 2 → Fin 1
s₅₀ₗ50 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 51: 路径 (9, 8, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ51 : Fin 1 → Fin 1
s₅₀ₗ51 = (λ { fzero → fzero })

--   叶 52: 路径 (9, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ52 : Fin 1 → Fin 1
s₅₀ₗ52 = (λ { fzero → fzero })

--   叶 53: 路径 (9, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ53 : Fin 2 → Fin 1
s₅₀ₗ53 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 54: 路径 (9, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ54 : Fin 1 → Fin 1
s₅₀ₗ54 = (λ { fzero → fzero })

--   叶 55: 路径 (9, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ55 : Fin 1 → Fin 1
s₅₀ₗ55 = (λ { fzero → fzero })

--   叶 56: 路径 (9, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ56 : Fin 1 → Fin 1
s₅₀ₗ56 = (λ { fzero → fzero })

--   叶 57: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ57 : Fin 2 → Fin 1
s₅₀ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 58: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₅₀ₗ58 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₅₀ₚ9 c k) ⊗ (ω₅₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₀ₗ58 fzero fzero = refl
orth₅₀ₗ58 fzero (fsuc fzero) = refl
orth₅₀ₗ58 (fsuc fzero) fzero = refl
orth₅₀ₗ58 (fsuc fzero) (fsuc fzero) = refl

--   叶 59: 路径 (10), 选格 [0], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₅₀ₗ59 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₀ₚ10 c k) ⊗ (ω₅₀ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₀ₗ59 fzero fzero = refl
orth₅₀ₗ59 (fsuc fzero) fzero = refl

--   叶 60: 路径 (11, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ60 : Fin 2 → Fin 1
s₅₀ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 61: 路径 (11, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ61 : Fin 2 → Fin 1
s₅₀ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 62: 路径 (11, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ62 : Fin 2 → Fin 1
s₅₀ₗ62 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 63: 路径 (11, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ63 : Fin 1 → Fin 1
s₅₀ₗ63 = (λ { fzero → fzero })

--   叶 64: 路径 (11, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ64 : Fin 1 → Fin 1
s₅₀ₗ64 = (λ { fzero → fzero })

--   叶 65: 路径 (11, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ65 : Fin 2 → Fin 1
s₅₀ₗ65 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 66: 路径 (11, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ66 : Fin 2 → Fin 1
s₅₀ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 67: 路径 (11, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ67 : Fin 2 → Fin 1
s₅₀ₗ67 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 68: 路径 (11, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ68 : Fin 1 → Fin 1
s₅₀ₗ68 = (λ { fzero → fzero })

--   叶 69: 路径 (11, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ69 : Fin 1 → Fin 1
s₅₀ₗ69 = (λ { fzero → fzero })

--   叶 70: 路径 (11, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ70 : Fin 2 → Fin 1
s₅₀ₗ70 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 71: 路径 (11, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ71 : Fin 1 → Fin 1
s₅₀ₗ71 = (λ { fzero → fzero })

--   叶 72: 路径 (11, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ72 : Fin 1 → Fin 1
s₅₀ₗ72 = (λ { fzero → fzero })

--   叶 73: 路径 (11, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ73 : Fin 1 → Fin 1
s₅₀ₗ73 = (λ { fzero → fzero })

--   叶 74: 路径 (11, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ74 : Fin 2 → Fin 1
s₅₀ₗ74 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 75: 路径 (11, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ75 : Fin 2 → Fin 1
s₅₀ₗ75 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 76: 路径 (11, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ76 : Fin 2 → Fin 1
s₅₀ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 77: 路径 (11, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ77 : Fin 1 → Fin 1
s₅₀ₗ77 = (λ { fzero → fzero })

--   叶 78: 路径 (11, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ78 : Fin 1 → Fin 1
s₅₀ₗ78 = (λ { fzero → fzero })

--   叶 79: 路径 (11, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ79 : Fin 2 → Fin 1
s₅₀ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 80: 路径 (11, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ80 : Fin 2 → Fin 1
s₅₀ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 81: 路径 (11, 8, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ81 : Fin 2 → Fin 1
s₅₀ₗ81 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 82: 路径 (11, 8, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ82 : Fin 1 → Fin 1
s₅₀ₗ82 = (λ { fzero → fzero })

--   叶 83: 路径 (11, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ83 : Fin 1 → Fin 1
s₅₀ₗ83 = (λ { fzero → fzero })

--   叶 84: 路径 (11, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ84 : Fin 2 → Fin 1
s₅₀ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 85: 路径 (11, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ85 : Fin 1 → Fin 1
s₅₀ₗ85 = (λ { fzero → fzero })

--   叶 86: 路径 (11, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ86 : Fin 1 → Fin 1
s₅₀ₗ86 = (λ { fzero → fzero })

--   叶 87: 路径 (11, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ87 : Fin 1 → Fin 1
s₅₀ₗ87 = (λ { fzero → fzero })

--   叶 88: 路径 (11, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ88 : Fin 2 → Fin 1
s₅₀ₗ88 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 89: 路径 (11, 9, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ89 : Fin 2 → Fin 1
s₅₀ₗ89 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 90: 路径 (11, 9, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ90 : Fin 2 → Fin 1
s₅₀ₗ90 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 91: 路径 (11, 9, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ91 : Fin 2 → Fin 1
s₅₀ₗ91 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 92: 路径 (11, 9, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ92 : Fin 1 → Fin 1
s₅₀ₗ92 = (λ { fzero → fzero })

--   叶 93: 路径 (11, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ93 : Fin 1 → Fin 1
s₅₀ₗ93 = (λ { fzero → fzero })

--   叶 94: 路径 (11, 9, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ94 : Fin 2 → Fin 1
s₅₀ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 95: 路径 (11, 9, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ95 : Fin 2 → Fin 1
s₅₀ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 96: 路径 (11, 9, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ96 : Fin 2 → Fin 1
s₅₀ₗ96 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 97: 路径 (11, 9, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ97 : Fin 1 → Fin 1
s₅₀ₗ97 = (λ { fzero → fzero })

--   叶 98: 路径 (11, 9, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ98 : Fin 1 → Fin 1
s₅₀ₗ98 = (λ { fzero → fzero })

--   叶 99: 路径 (11, 9, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ99 : Fin 2 → Fin 1
s₅₀ₗ99 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 100: 路径 (11, 9, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ100 : Fin 1 → Fin 1
s₅₀ₗ100 = (λ { fzero → fzero })

--   叶 101: 路径 (11, 9, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ101 : Fin 1 → Fin 1
s₅₀ₗ101 = (λ { fzero → fzero })

--   叶 102: 路径 (11, 9, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ102 : Fin 1 → Fin 1
s₅₀ₗ102 = (λ { fzero → fzero })

--   叶 103: 路径 (11, 9, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ103 : Fin 2 → Fin 1
s₅₀ₗ103 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 104: 路径 (11, 9, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ104 : Fin 2 → Fin 1
s₅₀ₗ104 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 105: 路径 (11, 9, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ105 : Fin 2 → Fin 1
s₅₀ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 106: 路径 (11, 9, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ106 : Fin 1 → Fin 1
s₅₀ₗ106 = (λ { fzero → fzero })

--   叶 107: 路径 (11, 9, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ107 : Fin 1 → Fin 1
s₅₀ₗ107 = (λ { fzero → fzero })

--   叶 108: 路径 (11, 9, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ108 : Fin 2 → Fin 1
s₅₀ₗ108 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 109: 路径 (11, 9, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ109 : Fin 2 → Fin 1
s₅₀ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 110: 路径 (11, 9, 8, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ110 : Fin 2 → Fin 1
s₅₀ₗ110 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 111: 路径 (11, 9, 8, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ111 : Fin 1 → Fin 1
s₅₀ₗ111 = (λ { fzero → fzero })

--   叶 112: 路径 (11, 9, 8, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ112 : Fin 1 → Fin 1
s₅₀ₗ112 = (λ { fzero → fzero })

--   叶 113: 路径 (11, 9, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ113 : Fin 2 → Fin 1
s₅₀ₗ113 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 114: 路径 (11, 9, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ114 : Fin 1 → Fin 1
s₅₀ₗ114 = (λ { fzero → fzero })

--   叶 115: 路径 (11, 9, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ115 : Fin 1 → Fin 1
s₅₀ₗ115 = (λ { fzero → fzero })

--   叶 116: 路径 (11, 9, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ116 : Fin 1 → Fin 1
s₅₀ₗ116 = (λ { fzero → fzero })

--   叶 117: 路径 (11, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ117 : Fin 2 → Fin 1
s₅₀ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 118: 路径 (11, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₅₀ₗ118 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₅₀ₚ9 c k) ⊗ (ω₅₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₀ₗ118 fzero fzero = refl
orth₅₀ₗ118 fzero (fsuc fzero) = refl
orth₅₀ₗ118 (fsuc fzero) fzero = refl
orth₅₀ₗ118 (fsuc fzero) (fsuc fzero) = refl

--   叶 119: 路径 (11, 10), 选格 [1], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₅₀ₗ119 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₀ₚ10 c k) ⊗ (ω₅₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₀ₗ119 fzero fzero = refl
orth₅₀ₗ119 (fsuc fzero) fzero = refl

--   叶 120: 路径 (11, 11), 选格 [0, 1], 平面, 块 11; 证书: 轨道 15（flatten, 9）
orth₅₀ₗ120 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₅₀ₚ11 c k) ⊗ (ω₅₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₀ₗ120 fzero fzero = refl
orth₅₀ₗ120 fzero (fsuc fzero) = refl
orth₅₀ₗ120 (fsuc fzero) fzero = refl
orth₅₀ₗ120 (fsuc fzero) (fsuc fzero) = refl

--   叶 121: 路径 (12, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ121 : Fin 2 → Fin 1
s₅₀ₗ121 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 122: 路径 (12, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ122 : Fin 2 → Fin 1
s₅₀ₗ122 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 123: 路径 (12, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ123 : Fin 2 → Fin 1
s₅₀ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 124: 路径 (12, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ124 : Fin 1 → Fin 1
s₅₀ₗ124 = (λ { fzero → fzero })

--   叶 125: 路径 (12, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ125 : Fin 1 → Fin 1
s₅₀ₗ125 = (λ { fzero → fzero })

--   叶 126: 路径 (12, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ126 : Fin 2 → Fin 1
s₅₀ₗ126 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 127: 路径 (12, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ127 : Fin 2 → Fin 1
s₅₀ₗ127 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 128: 路径 (12, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ128 : Fin 2 → Fin 1
s₅₀ₗ128 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 129: 路径 (12, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ129 : Fin 1 → Fin 1
s₅₀ₗ129 = (λ { fzero → fzero })

--   叶 130: 路径 (12, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ130 : Fin 1 → Fin 1
s₅₀ₗ130 = (λ { fzero → fzero })

--   叶 131: 路径 (12, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ131 : Fin 2 → Fin 1
s₅₀ₗ131 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 132: 路径 (12, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ132 : Fin 1 → Fin 1
s₅₀ₗ132 = (λ { fzero → fzero })

--   叶 133: 路径 (12, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ133 : Fin 1 → Fin 1
s₅₀ₗ133 = (λ { fzero → fzero })

--   叶 134: 路径 (12, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ134 : Fin 1 → Fin 1
s₅₀ₗ134 = (λ { fzero → fzero })

--   叶 135: 路径 (12, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ135 : Fin 2 → Fin 1
s₅₀ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 136: 路径 (12, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ136 : Fin 2 → Fin 1
s₅₀ₗ136 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 137: 路径 (12, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ137 : Fin 2 → Fin 1
s₅₀ₗ137 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 138: 路径 (12, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ138 : Fin 1 → Fin 1
s₅₀ₗ138 = (λ { fzero → fzero })

--   叶 139: 路径 (12, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ139 : Fin 1 → Fin 1
s₅₀ₗ139 = (λ { fzero → fzero })

--   叶 140: 路径 (12, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ140 : Fin 2 → Fin 1
s₅₀ₗ140 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 141: 路径 (12, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ141 : Fin 2 → Fin 1
s₅₀ₗ141 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 142: 路径 (12, 8, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ142 : Fin 2 → Fin 1
s₅₀ₗ142 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 143: 路径 (12, 8, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ143 : Fin 1 → Fin 1
s₅₀ₗ143 = (λ { fzero → fzero })

--   叶 144: 路径 (12, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ144 : Fin 1 → Fin 1
s₅₀ₗ144 = (λ { fzero → fzero })

--   叶 145: 路径 (12, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ145 : Fin 2 → Fin 1
s₅₀ₗ145 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 146: 路径 (12, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ146 : Fin 1 → Fin 1
s₅₀ₗ146 = (λ { fzero → fzero })

--   叶 147: 路径 (12, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ147 : Fin 1 → Fin 1
s₅₀ₗ147 = (λ { fzero → fzero })

--   叶 148: 路径 (12, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ148 : Fin 1 → Fin 1
s₅₀ₗ148 = (λ { fzero → fzero })

--   叶 149: 路径 (12, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ149 : Fin 2 → Fin 1
s₅₀ₗ149 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 150: 路径 (12, 9, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ150 : Fin 2 → Fin 1
s₅₀ₗ150 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 151: 路径 (12, 9, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ151 : Fin 2 → Fin 1
s₅₀ₗ151 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 152: 路径 (12, 9, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ152 : Fin 2 → Fin 1
s₅₀ₗ152 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 153: 路径 (12, 9, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ153 : Fin 1 → Fin 1
s₅₀ₗ153 = (λ { fzero → fzero })

--   叶 154: 路径 (12, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ154 : Fin 1 → Fin 1
s₅₀ₗ154 = (λ { fzero → fzero })

--   叶 155: 路径 (12, 9, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ155 : Fin 2 → Fin 1
s₅₀ₗ155 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 156: 路径 (12, 9, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ156 : Fin 2 → Fin 1
s₅₀ₗ156 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 157: 路径 (12, 9, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ157 : Fin 2 → Fin 1
s₅₀ₗ157 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 158: 路径 (12, 9, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ158 : Fin 1 → Fin 1
s₅₀ₗ158 = (λ { fzero → fzero })

--   叶 159: 路径 (12, 9, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ159 : Fin 1 → Fin 1
s₅₀ₗ159 = (λ { fzero → fzero })

--   叶 160: 路径 (12, 9, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ160 : Fin 2 → Fin 1
s₅₀ₗ160 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 161: 路径 (12, 9, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ161 : Fin 1 → Fin 1
s₅₀ₗ161 = (λ { fzero → fzero })

--   叶 162: 路径 (12, 9, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ162 : Fin 1 → Fin 1
s₅₀ₗ162 = (λ { fzero → fzero })

--   叶 163: 路径 (12, 9, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ163 : Fin 1 → Fin 1
s₅₀ₗ163 = (λ { fzero → fzero })

--   叶 164: 路径 (12, 9, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ164 : Fin 2 → Fin 1
s₅₀ₗ164 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 165: 路径 (12, 9, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ165 : Fin 2 → Fin 1
s₅₀ₗ165 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 166: 路径 (12, 9, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ166 : Fin 2 → Fin 1
s₅₀ₗ166 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 167: 路径 (12, 9, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ167 : Fin 1 → Fin 1
s₅₀ₗ167 = (λ { fzero → fzero })

--   叶 168: 路径 (12, 9, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ168 : Fin 1 → Fin 1
s₅₀ₗ168 = (λ { fzero → fzero })

--   叶 169: 路径 (12, 9, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ169 : Fin 2 → Fin 1
s₅₀ₗ169 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 170: 路径 (12, 9, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ170 : Fin 2 → Fin 1
s₅₀ₗ170 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 171: 路径 (12, 9, 8, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ171 : Fin 2 → Fin 1
s₅₀ₗ171 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 172: 路径 (12, 9, 8, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ172 : Fin 1 → Fin 1
s₅₀ₗ172 = (λ { fzero → fzero })

--   叶 173: 路径 (12, 9, 8, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ173 : Fin 1 → Fin 1
s₅₀ₗ173 = (λ { fzero → fzero })

--   叶 174: 路径 (12, 9, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ174 : Fin 2 → Fin 1
s₅₀ₗ174 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 175: 路径 (12, 9, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ175 : Fin 1 → Fin 1
s₅₀ₗ175 = (λ { fzero → fzero })

--   叶 176: 路径 (12, 9, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ176 : Fin 1 → Fin 1
s₅₀ₗ176 = (λ { fzero → fzero })

--   叶 177: 路径 (12, 9, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ177 : Fin 1 → Fin 1
s₅₀ₗ177 = (λ { fzero → fzero })

--   叶 178: 路径 (12, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ178 : Fin 2 → Fin 1
s₅₀ₗ178 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 179: 路径 (12, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₅₀ₗ179 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₅₀ₚ9 c k) ⊗ (ω₅₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₀ₗ179 fzero fzero = refl
orth₅₀ₗ179 fzero (fsuc fzero) = refl
orth₅₀ₗ179 (fsuc fzero) fzero = refl
orth₅₀ₗ179 (fsuc fzero) (fsuc fzero) = refl

--   叶 180: 路径 (12, 10), 选格 [1], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₅₀ₗ180 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₀ₚ10 c k) ⊗ (ω₅₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₀ₗ180 fzero fzero = refl
orth₅₀ₗ180 (fsuc fzero) fzero = refl

--   叶 181: 路径 (12, 11, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ181 : Fin 2 → Fin 1
s₅₀ₗ181 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 182: 路径 (12, 11, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ182 : Fin 2 → Fin 1
s₅₀ₗ182 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 183: 路径 (12, 11, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ183 : Fin 2 → Fin 1
s₅₀ₗ183 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 184: 路径 (12, 11, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ184 : Fin 1 → Fin 1
s₅₀ₗ184 = (λ { fzero → fzero })

--   叶 185: 路径 (12, 11, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ185 : Fin 1 → Fin 1
s₅₀ₗ185 = (λ { fzero → fzero })

--   叶 186: 路径 (12, 11, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ186 : Fin 2 → Fin 1
s₅₀ₗ186 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 187: 路径 (12, 11, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ187 : Fin 2 → Fin 1
s₅₀ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 188: 路径 (12, 11, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ188 : Fin 2 → Fin 1
s₅₀ₗ188 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 189: 路径 (12, 11, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ189 : Fin 1 → Fin 1
s₅₀ₗ189 = (λ { fzero → fzero })

--   叶 190: 路径 (12, 11, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ190 : Fin 1 → Fin 1
s₅₀ₗ190 = (λ { fzero → fzero })

--   叶 191: 路径 (12, 11, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ191 : Fin 2 → Fin 1
s₅₀ₗ191 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 192: 路径 (12, 11, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ192 : Fin 1 → Fin 1
s₅₀ₗ192 = (λ { fzero → fzero })

--   叶 193: 路径 (12, 11, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ193 : Fin 1 → Fin 1
s₅₀ₗ193 = (λ { fzero → fzero })

--   叶 194: 路径 (12, 11, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ194 : Fin 1 → Fin 1
s₅₀ₗ194 = (λ { fzero → fzero })

--   叶 195: 路径 (12, 11, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ195 : Fin 2 → Fin 1
s₅₀ₗ195 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 196: 路径 (12, 11, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ196 : Fin 2 → Fin 1
s₅₀ₗ196 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 197: 路径 (12, 11, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ197 : Fin 2 → Fin 1
s₅₀ₗ197 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 198: 路径 (12, 11, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ198 : Fin 1 → Fin 1
s₅₀ₗ198 = (λ { fzero → fzero })

--   叶 199: 路径 (12, 11, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ199 : Fin 1 → Fin 1
s₅₀ₗ199 = (λ { fzero → fzero })

--   叶 200: 路径 (12, 11, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ200 : Fin 2 → Fin 1
s₅₀ₗ200 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 201: 路径 (12, 11, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ201 : Fin 2 → Fin 1
s₅₀ₗ201 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 202: 路径 (12, 11, 8, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ202 : Fin 2 → Fin 1
s₅₀ₗ202 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 203: 路径 (12, 11, 8, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ203 : Fin 1 → Fin 1
s₅₀ₗ203 = (λ { fzero → fzero })

--   叶 204: 路径 (12, 11, 8, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ204 : Fin 1 → Fin 1
s₅₀ₗ204 = (λ { fzero → fzero })

--   叶 205: 路径 (12, 11, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ205 : Fin 2 → Fin 1
s₅₀ₗ205 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 206: 路径 (12, 11, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ206 : Fin 1 → Fin 1
s₅₀ₗ206 = (λ { fzero → fzero })

--   叶 207: 路径 (12, 11, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ207 : Fin 1 → Fin 1
s₅₀ₗ207 = (λ { fzero → fzero })

--   叶 208: 路径 (12, 11, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ208 : Fin 1 → Fin 1
s₅₀ₗ208 = (λ { fzero → fzero })

--   叶 209: 路径 (12, 11, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ209 : Fin 2 → Fin 1
s₅₀ₗ209 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 210: 路径 (12, 11, 9, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ210 : Fin 2 → Fin 1
s₅₀ₗ210 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 211: 路径 (12, 11, 9, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ211 : Fin 2 → Fin 1
s₅₀ₗ211 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 212: 路径 (12, 11, 9, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ212 : Fin 2 → Fin 1
s₅₀ₗ212 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 213: 路径 (12, 11, 9, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ213 : Fin 1 → Fin 1
s₅₀ₗ213 = (λ { fzero → fzero })

--   叶 214: 路径 (12, 11, 9, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ214 : Fin 1 → Fin 1
s₅₀ₗ214 = (λ { fzero → fzero })

--   叶 215: 路径 (12, 11, 9, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ215 : Fin 2 → Fin 1
s₅₀ₗ215 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 216: 路径 (12, 11, 9, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ216 : Fin 2 → Fin 1
s₅₀ₗ216 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 217: 路径 (12, 11, 9, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ217 : Fin 2 → Fin 1
s₅₀ₗ217 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 218: 路径 (12, 11, 9, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ218 : Fin 1 → Fin 1
s₅₀ₗ218 = (λ { fzero → fzero })

--   叶 219: 路径 (12, 11, 9, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ219 : Fin 1 → Fin 1
s₅₀ₗ219 = (λ { fzero → fzero })

--   叶 220: 路径 (12, 11, 9, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ220 : Fin 2 → Fin 1
s₅₀ₗ220 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 221: 路径 (12, 11, 9, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ221 : Fin 1 → Fin 1
s₅₀ₗ221 = (λ { fzero → fzero })

--   叶 222: 路径 (12, 11, 9, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ222 : Fin 1 → Fin 1
s₅₀ₗ222 = (λ { fzero → fzero })

--   叶 223: 路径 (12, 11, 9, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ223 : Fin 1 → Fin 1
s₅₀ₗ223 = (λ { fzero → fzero })

--   叶 224: 路径 (12, 11, 9, 8, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ224 : Fin 2 → Fin 1
s₅₀ₗ224 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 225: 路径 (12, 11, 9, 8, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ225 : Fin 2 → Fin 1
s₅₀ₗ225 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 226: 路径 (12, 11, 9, 8, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ226 : Fin 2 → Fin 1
s₅₀ₗ226 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 227: 路径 (12, 11, 9, 8, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ227 : Fin 1 → Fin 1
s₅₀ₗ227 = (λ { fzero → fzero })

--   叶 228: 路径 (12, 11, 9, 8, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ228 : Fin 1 → Fin 1
s₅₀ₗ228 = (λ { fzero → fzero })

--   叶 229: 路径 (12, 11, 9, 8, 4, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ229 : Fin 2 → Fin 1
s₅₀ₗ229 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 230: 路径 (12, 11, 9, 8, 4, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ230 : Fin 2 → Fin 1
s₅₀ₗ230 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 231: 路径 (12, 11, 9, 8, 4, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ231 : Fin 2 → Fin 1
s₅₀ₗ231 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 232: 路径 (12, 11, 9, 8, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ232 : Fin 1 → Fin 1
s₅₀ₗ232 = (λ { fzero → fzero })

--   叶 233: 路径 (12, 11, 9, 8, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ233 : Fin 1 → Fin 1
s₅₀ₗ233 = (λ { fzero → fzero })

--   叶 234: 路径 (12, 11, 9, 8, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ234 : Fin 2 → Fin 1
s₅₀ₗ234 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 235: 路径 (12, 11, 9, 8, 5), 选格 [4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ235 : Fin 1 → Fin 1
s₅₀ₗ235 = (λ { fzero → fzero })

--   叶 236: 路径 (12, 11, 9, 8, 6), 选格 [4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ236 : Fin 1 → Fin 1
s₅₀ₗ236 = (λ { fzero → fzero })

--   叶 237: 路径 (12, 11, 9, 8, 7), 选格 [4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₅₀ₗ237 : Fin 1 → Fin 1
s₅₀ₗ237 = (λ { fzero → fzero })

--   叶 238: 路径 (12, 11, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₅₀ₗ238 : Fin 2 → Fin 1
s₅₀ₗ238 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 239: 路径 (12, 11, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₅₀ₗ239 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₅₀ₚ9 c k) ⊗ (ω₅₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₀ₗ239 fzero fzero = refl
orth₅₀ₗ239 fzero (fsuc fzero) = refl
orth₅₀ₗ239 (fsuc fzero) fzero = refl
orth₅₀ₗ239 (fsuc fzero) (fsuc fzero) = refl

--   叶 240: 路径 (12, 11, 10), 选格 [2], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₅₀ₗ240 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₀ₚ10 c k) ⊗ (ω₅₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₀ₗ240 fzero fzero = refl
orth₅₀ₗ240 (fsuc fzero) fzero = refl

--   叶 241: 路径 (12, 11, 11), 选格 [1, 2], 平面, 块 11; 证书: 轨道 15（flatten, 9）
orth₅₀ₗ241 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₅₀ₚ11 c k) ⊗ (ω₅₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₀ₗ241 fzero fzero = refl
orth₅₀ₗ241 fzero (fsuc fzero) = refl
orth₅₀ₗ241 (fsuc fzero) fzero = refl
orth₅₀ₗ241 (fsuc fzero) (fsuc fzero) = refl

--   叶 242: 路径 (12, 12), 选格 [0, 1], 平面, 块 12; 证书: 轨道 15（flatten, 9）
orth₅₀ₗ242 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₅₀ₚ12 c k) ⊗ (ω₅₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₀ₗ242 fzero fzero = refl
orth₅₀ₗ242 fzero (fsuc fzero) = refl
orth₅₀ₗ242 (fsuc fzero) fzero = refl
orth₅₀ₗ242 (fsuc fzero) (fsuc fzero) = refl

-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）
tree₅₀ : BT 13 11 3 ω₅₀ (Pos 3) (Out 3) T₅₀ zero ε 13
tree₅₀ = node (s≤s (s≤s z≤n))
  (λ {
    fzero h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
      )
  ; (fsuc fzero) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc fzero)) h → (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ3 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc fzero))) h → (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ4 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ9 (λ { fzero → refl }) ≤-refl)
       , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ8 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) h → (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ11 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) h → (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ12 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) h → (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ13 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₅₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ27 (λ { fzero → refl }) ≤-refl)
       , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ26 (λ { fzero → refl }) ≤-refl)
       , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ25 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ24 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ23 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ22 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ20 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ18 (λ { fzero → refl }) ≤-refl)
       , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ17 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ15 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₅₀ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₅₀ₗ58 9 hyp₅₀ₚ9 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ56 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ55 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ54 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ53 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ52 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ51 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ50 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ47 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ46 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ45 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ43 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ42 (λ { fzero → refl }) ≤-refl)
       , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ41 (λ { fzero → refl }) ≤-refl)
       , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ40 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ38 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ37 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ33 (λ { fzero → refl }) ≤-refl)
       , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ32 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ31 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) h → leaf 2 1 A₅₀ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₅₀ₗ59 10 hyp₅₀ₚ10 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₅₀ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₅₀ₗ120 9 hyp₅₀ₚ11 ≤-refl
       , leaf 2 1 A₅₀ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₅₀ₗ119 10 hyp₅₀ₚ10 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₅₀ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₅₀ₗ118 9 hyp₅₀ₚ9 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ116 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ115 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ114 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ113 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ112 (λ { fzero → refl }) ≤-refl)
                , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ111 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ110 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ108 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ107 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ106 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ104 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ103 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ102 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ101 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ100 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ99 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ98 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ97 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ96 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ93 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ92 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ91 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ90 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ89 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ88 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ87 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ86 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ85 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ83 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ82 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ81 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ78 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ77 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ75 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ74 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ73 (λ { fzero → refl }) ≤-refl)
       , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ72 (λ { fzero → refl }) ≤-refl)
       , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ71 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ70 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ69 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ68 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ67 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ65 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ64 (λ { fzero → refl }) ≤-refl)
       , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ63 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ62 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₅₀ₚ12 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₅₀ₗ242 9 hyp₅₀ₚ12 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₅₀ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₅₀ₗ241 9 hyp₅₀ₚ11 ≤-refl
          , leaf 2 1 A₅₀ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₅₀ₗ240 10 hyp₅₀ₚ10 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₅₀ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₅₀ₗ239 9 hyp₅₀ₚ9 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ238 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ237 (λ { fzero → refl }) ≤-refl)
                , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ236 (λ { fzero → refl }) ≤-refl)
                , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ235 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ234 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ233 (λ { fzero → refl }) ≤-refl)
                   , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ232 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ231 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ230 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ229 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ228 (λ { fzero → refl }) ≤-refl)
                , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ227 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ226 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ225 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ224 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ223 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ222 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ221 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ220 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ219 (λ { fzero → refl }) ≤-refl)
                , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ218 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ217 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ216 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ215 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ214 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ213 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ212 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ211 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ210 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ209 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ208 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ207 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ206 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ205 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ204 (λ { fzero → refl }) ≤-refl)
                , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ203 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ202 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ201 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ200 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ199 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ198 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ197 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ196 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ195 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ194 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ193 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ192 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ191 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ190 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ189 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ188 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ186 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ185 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ184 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ183 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ182 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ181 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 2 1 A₅₀ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₅₀ₗ180 10 hyp₅₀ₚ10 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₅₀ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₅₀ₗ179 9 hyp₅₀ₚ9 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ178 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ177 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ176 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ175 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ174 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ173 (λ { fzero → refl }) ≤-refl)
                , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ172 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ171 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ170 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ169 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ168 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ167 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ166 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ165 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ164 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ163 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ162 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ161 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ160 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ159 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ158 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ157 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ156 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ155 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ154 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ153 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ152 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ151 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ150 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ149 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ148 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ147 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ146 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ145 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ144 (λ { fzero → refl }) ≤-refl)
             , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ143 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ142 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ141 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ140 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ139 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ138 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ137 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ136 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₅₀ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ134 (λ { fzero → refl }) ≤-refl)
       , (lf₅₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ133 (λ { fzero → refl }) ≤-refl)
       , (lf₅₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ132 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ131 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ130 (λ { fzero → refl }) ≤-refl)
          , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ129 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ128 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ127 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ126 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₅₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ125 (λ { fzero → refl }) ≤-refl)
       , (lf₅₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₅₀ₗ124 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ122 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₀ₗ121 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  })

-- ★★ 轨道 50 上的张量至少 11 项
V₅₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₀) r → 11 ≤ r
V₅₀-bound r ρ = bt-sound ω₅₀ (Pos 3) (Out 3) T₅₀ fzero cov₅₀ tree₅₀ r (rank-ix B₅₀ ρ)
