{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy40GF3
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 40, 界 11）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: 668 片叶子（直线 93、平面 575）、512 个内部节点、13 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 1 个）;
--   树里有叶子只选路径的一部分（一般 mask）; mask 的格数分布 {1: 64, 2: 604}; 9 个块用共用的正交性表, 其余逐片写。
--   目标平面: 轨道 5（forced, 9）; 轨道 7（flatten, 9）; 轨道 11（backtracking, 10）; 轨道 15（flatten, 9）。
--   模块的组织: 668 片叶子, 不超过 1000, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V₄₀-bound 都在这里。
--   理由是编译的峰值内存: 叶子少的条目一个模块就够了, 峰值不大（读数见 PROVEN §三十九）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V₄₀-bound: 轨道 40 上的张量至少 11 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（6363 行）, 不打算手读; 要读的话从 V₄₀-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy40GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₅; V₁₅-bound)

--------------------------------------------------------------------------------
-- §1 轨道 40: 002010000; 002000100; 000000001, 界 11
--------------------------------------------------------------------------------

B₄₀ : Fin 3 → Mat₃
B₄₀ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₄₀ (fsuc fzero) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₄₀ (fsuc (fsuc fzero)) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))

T₄₀ : Fin 3 → Pos 3 → Out 3 → Trit
T₄₀ = ix B₄₀

-- 十三条候选限制到 V 上的泛函
ω₄₀ : Fin 13 → Fin 3 → Trit
ω₄₀ fzero = vec₃ T₂ T₂ T₀
ω₄₀ (fsuc fzero) = vec₃ T₁ T₀ T₀
ω₄₀ (fsuc (fsuc fzero)) = vec₃ T₀ T₂ T₀
ω₄₀ (fsuc (fsuc (fsuc fzero))) = vec₃ T₂ T₁ T₀
ω₄₀ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₀ T₀ T₁
ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₂ T₂ T₁
ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₁ T₁ T₁
ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₁ T₀ T₁
ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₀ T₂ T₁
ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₂ T₁ T₁
ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₂ T₀ T₁
ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₁ T₂ T₁
ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₀ T₁ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₄₀ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₄₀ i k))))
go₄₀ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₄₀ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₁ (ω₄₀ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₄₀ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₂ (ω₄₀ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₄₀ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₂ (ω₄₀ (fsuc (fsuc fzero))) refl refl refl k))
go₄₀ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₁ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₄₀ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₂ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₄₀ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₁ (ω₄₀ (fsuc (fsuc fzero))) refl refl refl k))
go₄₀ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₁ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₄₀ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₂ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₄₀ T₁ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₁ (ω₄₀ (fsuc fzero)) refl refl refl k))
go₄₀ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₁ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₄₀ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₂ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₄₀ T₁ T₁ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₂ (ω₄₀ fzero) refl refl refl k))
go₄₀ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₁ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₄₀ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₂ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₄₀ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₂ (ω₄₀ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₄₀ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₁ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₄₀ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₂ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₄₀ T₂ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₂ (ω₄₀ (fsuc fzero)) refl refl refl k))
go₄₀ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₁ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₄₀ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₂ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₄₀ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₁ (ω₄₀ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₄₀ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₁ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₄₀ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₂ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₄₀ T₂ T₂ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₁ (ω₄₀ fzero) refl refl refl k))
go₄₀ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₁ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₄₀ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₂ (ω₄₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))

cov₄₀ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₄₀ i k))))
cov₄₀ a (k , hk) = go₄₀ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200202020（无转置）
L₄₀ₚ0 : Mat₃
L₄₀ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₀ₚ0 : Mat₃
R₄₀ₚ0 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₀ₚ0 : Mat₃
L̂₄₀ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₀ₚ0 : Mat₃
R̂₄₀ₚ0 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₀ₚ0 : Fin 2 → Mat₃
C₄₀ₚ0 k = (mm₃ L₄₀ₚ0 (mm₃ (B₇ k) R₄₀ₚ0))
A₄₀ₚ0 : Fin 2 → Fin 3 → Trit
A₄₀ₚ0 fzero = vec₃ T₁ T₂ T₁
A₄₀ₚ0 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₄₀ₚ0 : ∀ k i j → sumFin (λ l → (A₄₀ₚ0 k l) ⊗ (B₄₀ l i j)) ≡ (C₄₀ₚ0 k i j)
eqA₄₀ₚ0 fzero fzero fzero = refl
eqA₄₀ₚ0 fzero fzero (fsuc fzero) = refl
eqA₄₀ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ0 fzero (fsuc fzero) fzero = refl
eqA₄₀ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ0 (fsuc fzero) fzero fzero = refl
eqA₄₀ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₀ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₄₀ₚ0 (C₄₀ₚ0 k)) R̂₄₀ₚ0) i j ≡ (B₇ k i j)
eqB₄₀ₚ0 fzero fzero fzero = refl
eqB₄₀ₚ0 fzero fzero (fsuc fzero) = refl
eqB₄₀ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ0 fzero (fsuc fzero) fzero = refl
eqB₄₀ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ0 (fsuc fzero) fzero fzero = refl
eqB₄₀ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₀ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₀ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₚ0 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₚ0 {r} ρ = V₇-bound r (transport-mat C₄₀ₚ0 L̂₄₀ₚ0 R̂₄₀ₚ0 B₇ eqB₄₀ₚ0 (to-basis C₄₀ₚ0 (leaf-coef B₄₀ A₄₀ₚ0 C₄₀ₚ0 eqA₄₀ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 256 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₀ₚ0 : Fin 1 → Fin 13
Sel₄₀ₚ0 fzero = fzero
o₄₀ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₀ₚ0 q ≡ i)) → sumFin (λ k → (A₄₀ₚ0 c k) ⊗ (ω₄₀ i k)) ≡ T₀
o₄₀ₚ0 fzero .(Sel₄₀ₚ0 fzero) (fzero , refl) = refl
o₄₀ₚ0 (fsuc fzero) .(Sel₄₀ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₀ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₀ₚ0 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₀ (Pos 3) (Out 3) T₄₀ (suc j) p b
lf₄₀ₚ0 pos pos-inj s pick h =
  leaf′ A₄₀ₚ0 pos pos-inj (λ q → Sel₄₀ₚ0 (s q)) pick (λ c q → o₄₀ₚ0 c (Sel₄₀ₚ0 (s q)) (s q , refl)) 9 hyp₄₀ₚ0 h

--   块 1: 目标轨道 5（forced, 界 9）, 见证 q_l = 010100001, q_t = 000000000, s_r = 020220222（无转置）
L₄₀ₚ1 : Mat₃
L₄₀ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₀ₚ1 : Mat₃
R₄₀ₚ1 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₀ₚ1 : Mat₃
L̂₄₀ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₀ₚ1 : Mat₃
R̂₄₀ₚ1 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₀ₚ1 : Fin 2 → Mat₃
C₄₀ₚ1 k = (mm₃ L₄₀ₚ1 (mm₃ (Bc₅ k) R₄₀ₚ1))
A₄₀ₚ1 : Fin 2 → Fin 3 → Trit
A₄₀ₚ1 fzero = vec₃ T₀ T₂ T₁
A₄₀ₚ1 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₄₀ₚ1 : ∀ k i j → sumFin (λ l → (A₄₀ₚ1 k l) ⊗ (B₄₀ l i j)) ≡ (C₄₀ₚ1 k i j)
eqA₄₀ₚ1 fzero fzero fzero = refl
eqA₄₀ₚ1 fzero fzero (fsuc fzero) = refl
eqA₄₀ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ1 fzero (fsuc fzero) fzero = refl
eqA₄₀ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ1 (fsuc fzero) fzero fzero = refl
eqA₄₀ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₀ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₄₀ₚ1 (C₄₀ₚ1 k)) R̂₄₀ₚ1) i j ≡ (Bc₅ k i j)
eqB₄₀ₚ1 fzero fzero fzero = refl
eqB₄₀ₚ1 fzero fzero (fsuc fzero) = refl
eqB₄₀ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ1 fzero (fsuc fzero) fzero = refl
eqB₄₀ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ1 (fsuc fzero) fzero fzero = refl
eqB₄₀ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₀ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₀ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₚ1 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₚ1 {r} ρ = V₅-bound r (transport-mat Bc₅ X₅ Y₅ B₅ eqBc₅ (to-basis Bc₅ (transport-mat C₄₀ₚ1 L̂₄₀ₚ1 R̂₄₀ₚ1 Bc₅ eqB₄₀ₚ1 (to-basis C₄₀ₚ1 (leaf-coef B₄₀ A₄₀ₚ1 C₄₀ₚ1 eqA₄₀ₚ1 ρ)))))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 128 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₀ₚ1 : Fin 1 → Fin 13
Sel₄₀ₚ1 fzero = (fsuc fzero)
o₄₀ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₀ₚ1 q ≡ i)) → sumFin (λ k → (A₄₀ₚ1 c k) ⊗ (ω₄₀ i k)) ≡ T₀
o₄₀ₚ1 fzero .(Sel₄₀ₚ1 fzero) (fzero , refl) = refl
o₄₀ₚ1 (fsuc fzero) .(Sel₄₀ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₀ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₀ₚ1 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₀ (Pos 3) (Out 3) T₄₀ (suc j) p b
lf₄₀ₚ1 pos pos-inj s pick h =
  leaf′ A₄₀ₚ1 pos pos-inj (λ q → Sel₄₀ₚ1 (s q)) pick (λ c q → o₄₀ₚ1 c (Sel₄₀ₚ1 (s q)) (s q , refl)) 9 hyp₄₀ₚ1 h

--   块 2: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100010001, q_t = 100000000, s_r = 200202020（有转置）
L₄₀ₚ2 : Mat₃
L₄₀ₚ2 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₀ₚ2 : Mat₃
R₄₀ₚ2 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₀ₚ2 : Mat₃
L̂₄₀ₚ2 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₀ₚ2 : Mat₃
R̂₄₀ₚ2 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₀ₚ2 : Fin 2 → Mat₃
C₄₀ₚ2 k = (tr₃ (mm₃ L₄₀ₚ2 (mm₃ (B₇ k) R₄₀ₚ2)))
A₄₀ₚ2 : Fin 2 → Fin 3 → Trit
A₄₀ₚ2 fzero = vec₃ T₁ T₀ T₁
A₄₀ₚ2 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₄₀ₚ2 : ∀ k i j → sumFin (λ l → (A₄₀ₚ2 k l) ⊗ (B₄₀ l i j)) ≡ (C₄₀ₚ2 k i j)
eqA₄₀ₚ2 fzero fzero fzero = refl
eqA₄₀ₚ2 fzero fzero (fsuc fzero) = refl
eqA₄₀ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ2 fzero (fsuc fzero) fzero = refl
eqA₄₀ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ2 (fsuc fzero) fzero fzero = refl
eqA₄₀ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₀ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₄₀ₚ2 (tr₃ (C₄₀ₚ2 k))) R̂₄₀ₚ2) i j ≡ (B₇ k i j)
eqB₄₀ₚ2 fzero fzero fzero = refl
eqB₄₀ₚ2 fzero fzero (fsuc fzero) = refl
eqB₄₀ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ2 fzero (fsuc fzero) fzero = refl
eqB₄₀ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ2 (fsuc fzero) fzero fzero = refl
eqB₄₀ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₀ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₀ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₚ2 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₚ2 {r} ρ = V₇-bound r (transport-matᵀ C₄₀ₚ2 L̂₄₀ₚ2 R̂₄₀ₚ2 B₇ eqB₄₀ₚ2 (to-basis C₄₀ₚ2 (leaf-coef B₄₀ A₄₀ₚ2 C₄₀ₚ2 eqA₄₀ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 64 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₀ₚ2 : Fin 1 → Fin 13
Sel₄₀ₚ2 fzero = (fsuc (fsuc fzero))
o₄₀ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₀ₚ2 q ≡ i)) → sumFin (λ k → (A₄₀ₚ2 c k) ⊗ (ω₄₀ i k)) ≡ T₀
o₄₀ₚ2 fzero .(Sel₄₀ₚ2 fzero) (fzero , refl) = refl
o₄₀ₚ2 (fsuc fzero) .(Sel₄₀ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₀ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₀ₚ2 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₀ (Pos 3) (Out 3) T₄₀ (suc j) p b
lf₄₀ₚ2 pos pos-inj s pick h =
  leaf′ A₄₀ₚ2 pos pos-inj (λ q → Sel₄₀ₚ2 (s q)) pick (λ c q → o₄₀ₚ2 c (Sel₄₀ₚ2 (s q)) (s q , refl)) 9 hyp₄₀ₚ2 h

--   块 3: 目标轨道 11（backtracking, 界 10）, 见证 q_l = 100010001, q_t = 000000000, s_r = 100010202（无转置）
L₄₀ₚ3 : Mat₃
L₄₀ₚ3 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₀ₚ3 : Mat₃
R₄₀ₚ3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₀ₚ3 : Mat₃
L̂₄₀ₚ3 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₀ₚ3 : Mat₃
R̂₄₀ₚ3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₀ₚ3 : Fin 2 → Mat₃
C₄₀ₚ3 k = (mm₃ L₄₀ₚ3 (mm₃ (B₁₁ k) R₄₀ₚ3))
A₄₀ₚ3 : Fin 2 → Fin 3 → Trit
A₄₀ₚ3 fzero = vec₃ T₁ T₁ T₂
A₄₀ₚ3 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₄₀ₚ3 : ∀ k i j → sumFin (λ l → (A₄₀ₚ3 k l) ⊗ (B₄₀ l i j)) ≡ (C₄₀ₚ3 k i j)
eqA₄₀ₚ3 fzero fzero fzero = refl
eqA₄₀ₚ3 fzero fzero (fsuc fzero) = refl
eqA₄₀ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ3 fzero (fsuc fzero) fzero = refl
eqA₄₀ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ3 (fsuc fzero) fzero fzero = refl
eqA₄₀ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₀ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₄₀ₚ3 (C₄₀ₚ3 k)) R̂₄₀ₚ3) i j ≡ (B₁₁ k i j)
eqB₄₀ₚ3 fzero fzero fzero = refl
eqB₄₀ₚ3 fzero fzero (fsuc fzero) = refl
eqB₄₀ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ3 fzero (fsuc fzero) fzero = refl
eqB₄₀ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ3 (fsuc fzero) fzero fzero = refl
eqB₄₀ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₀ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₀ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₚ3 c k) ⊗ (T₄₀ k y z))) r → 10 ≤ r
hyp₄₀ₚ3 {r} ρ = V₁₁-bound r (transport-mat C₄₀ₚ3 L̂₄₀ₚ3 R̂₄₀ₚ3 B₁₁ eqB₄₀ₚ3 (to-basis C₄₀ₚ3 (leaf-coef B₄₀ A₄₀ₚ3 C₄₀ₚ3 eqA₄₀ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 64 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₀ₚ3 : Fin 1 → Fin 13
Sel₄₀ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₄₀ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₀ₚ3 q ≡ i)) → sumFin (λ k → (A₄₀ₚ3 c k) ⊗ (ω₄₀ i k)) ≡ T₀
o₄₀ₚ3 fzero .(Sel₄₀ₚ3 fzero) (fzero , refl) = refl
o₄₀ₚ3 (fsuc fzero) .(Sel₄₀ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₀ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₀ₚ3 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₄₀ (Pos 3) (Out 3) T₄₀ (suc j) p b
lf₄₀ₚ3 pos pos-inj s pick h =
  leaf′ A₄₀ₚ3 pos pos-inj (λ q → Sel₄₀ₚ3 (s q)) pick (λ c q → o₄₀ₚ3 c (Sel₄₀ₚ3 (s q)) (s q , refl)) 10 hyp₄₀ₚ3 h

--   块 4: 目标轨道 15（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020002（无转置）
L₄₀ₚ4 : Mat₃
L₄₀ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₀ₚ4 : Mat₃
R₄₀ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₀ₚ4 : Mat₃
L̂₄₀ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₀ₚ4 : Mat₃
R̂₄₀ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₀ₚ4 : Fin 2 → Mat₃
C₄₀ₚ4 k = (mm₃ L₄₀ₚ4 (mm₃ (B₁₅ k) R₄₀ₚ4))
A₄₀ₚ4 : Fin 2 → Fin 3 → Trit
A₄₀ₚ4 fzero = vec₃ T₂ T₀ T₀
A₄₀ₚ4 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₄₀ₚ4 : ∀ k i j → sumFin (λ l → (A₄₀ₚ4 k l) ⊗ (B₄₀ l i j)) ≡ (C₄₀ₚ4 k i j)
eqA₄₀ₚ4 fzero fzero fzero = refl
eqA₄₀ₚ4 fzero fzero (fsuc fzero) = refl
eqA₄₀ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ4 fzero (fsuc fzero) fzero = refl
eqA₄₀ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ4 (fsuc fzero) fzero fzero = refl
eqA₄₀ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₀ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₄₀ₚ4 (C₄₀ₚ4 k)) R̂₄₀ₚ4) i j ≡ (B₁₅ k i j)
eqB₄₀ₚ4 fzero fzero fzero = refl
eqB₄₀ₚ4 fzero fzero (fsuc fzero) = refl
eqB₄₀ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ4 fzero (fsuc fzero) fzero = refl
eqB₄₀ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ4 (fsuc fzero) fzero fzero = refl
eqB₄₀ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₀ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₀ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₚ4 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₚ4 {r} ρ = V₁₅-bound r (transport-mat C₄₀ₚ4 L̂₄₀ₚ4 R̂₄₀ₚ4 B₁₅ eqB₄₀ₚ4 (to-basis C₄₀ₚ4 (leaf-coef B₄₀ A₄₀ₚ4 C₄₀ₚ4 eqA₄₀ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₀ₚ4 : Fin 1 → Fin 13
Sel₄₀ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₄₀ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₀ₚ4 q ≡ i)) → sumFin (λ k → (A₄₀ₚ4 c k) ⊗ (ω₄₀ i k)) ≡ T₀
o₄₀ₚ4 fzero .(Sel₄₀ₚ4 fzero) (fzero , refl) = refl
o₄₀ₚ4 (fsuc fzero) .(Sel₄₀ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₀ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₀ₚ4 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₀ (Pos 3) (Out 3) T₄₀ (suc j) p b
lf₄₀ₚ4 pos pos-inj s pick h =
  leaf′ A₄₀ₚ4 pos pos-inj (λ q → Sel₄₀ₚ4 (s q)) pick (λ c q → o₄₀ₚ4 c (Sel₄₀ₚ4 (s q)) (s q , refl)) 9 hyp₄₀ₚ4 h

--   块 5: 目标轨道 15（flatten, 界 9）, 见证 q_l = 201001010, q_t = 000000000, s_r = 010100002（无转置）
L₄₀ₚ5 : Mat₃
L₄₀ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₀ₚ5 : Mat₃
R₄₀ₚ5 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₀ₚ5 : Mat₃
L̂₄₀ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₀ₚ5 : Mat₃
R̂₄₀ₚ5 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₀ₚ5 : Fin 2 → Mat₃
C₄₀ₚ5 k = (mm₃ L₄₀ₚ5 (mm₃ (B₁₅ k) R₄₀ₚ5))
A₄₀ₚ5 : Fin 2 → Fin 3 → Trit
A₄₀ₚ5 fzero = vec₃ T₀ T₁ T₁
A₄₀ₚ5 (fsuc fzero) = vec₃ T₁ T₀ T₁
eqA₄₀ₚ5 : ∀ k i j → sumFin (λ l → (A₄₀ₚ5 k l) ⊗ (B₄₀ l i j)) ≡ (C₄₀ₚ5 k i j)
eqA₄₀ₚ5 fzero fzero fzero = refl
eqA₄₀ₚ5 fzero fzero (fsuc fzero) = refl
eqA₄₀ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ5 fzero (fsuc fzero) fzero = refl
eqA₄₀ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ5 (fsuc fzero) fzero fzero = refl
eqA₄₀ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₀ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₄₀ₚ5 (C₄₀ₚ5 k)) R̂₄₀ₚ5) i j ≡ (B₁₅ k i j)
eqB₄₀ₚ5 fzero fzero fzero = refl
eqB₄₀ₚ5 fzero fzero (fsuc fzero) = refl
eqB₄₀ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ5 fzero (fsuc fzero) fzero = refl
eqB₄₀ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ5 (fsuc fzero) fzero fzero = refl
eqB₄₀ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₀ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₀ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₚ5 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₚ5 {r} ρ = V₁₅-bound r (transport-mat C₄₀ₚ5 L̂₄₀ₚ5 R̂₄₀ₚ5 B₁₅ eqB₄₀ₚ5 (to-basis C₄₀ₚ5 (leaf-coef B₄₀ A₄₀ₚ5 C₄₀ₚ5 eqA₄₀ₚ5 ρ)))

--   这一块的叶子用到的候选编号（升序）[5], 叶子 12 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₀ₚ5 : Fin 1 → Fin 13
Sel₄₀ₚ5 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
o₄₀ₚ5 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₀ₚ5 q ≡ i)) → sumFin (λ k → (A₄₀ₚ5 c k) ⊗ (ω₄₀ i k)) ≡ T₀
o₄₀ₚ5 fzero .(Sel₄₀ₚ5 fzero) (fzero , refl) = refl
o₄₀ₚ5 (fsuc fzero) .(Sel₄₀ₚ5 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₀ₚ5 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₀ₚ5 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₀ (Pos 3) (Out 3) T₄₀ (suc j) p b
lf₄₀ₚ5 pos pos-inj s pick h =
  leaf′ A₄₀ₚ5 pos pos-inj (λ q → Sel₄₀ₚ5 (s q)) pick (λ c q → o₄₀ₚ5 c (Sel₄₀ₚ5 (s q)) (s q , refl)) 9 hyp₄₀ₚ5 h

--   块 6: 目标轨道 15（flatten, 界 9）, 见证 q_l = 101001010, q_t = 000000000, s_r = 020200002（无转置）
L₄₀ₚ6 : Mat₃
L₄₀ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₀ₚ6 : Mat₃
R₄₀ₚ6 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₀ₚ6 : Mat₃
L̂₄₀ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₀ₚ6 : Mat₃
R̂₄₀ₚ6 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₀ₚ6 : Fin 2 → Mat₃
C₄₀ₚ6 k = (mm₃ L₄₀ₚ6 (mm₃ (B₁₅ k) R₄₀ₚ6))
A₄₀ₚ6 : Fin 2 → Fin 3 → Trit
A₄₀ₚ6 fzero = vec₃ T₀ T₂ T₁
A₄₀ₚ6 (fsuc fzero) = vec₃ T₂ T₀ T₁
eqA₄₀ₚ6 : ∀ k i j → sumFin (λ l → (A₄₀ₚ6 k l) ⊗ (B₄₀ l i j)) ≡ (C₄₀ₚ6 k i j)
eqA₄₀ₚ6 fzero fzero fzero = refl
eqA₄₀ₚ6 fzero fzero (fsuc fzero) = refl
eqA₄₀ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ6 fzero (fsuc fzero) fzero = refl
eqA₄₀ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ6 (fsuc fzero) fzero fzero = refl
eqA₄₀ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₀ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₄₀ₚ6 (C₄₀ₚ6 k)) R̂₄₀ₚ6) i j ≡ (B₁₅ k i j)
eqB₄₀ₚ6 fzero fzero fzero = refl
eqB₄₀ₚ6 fzero fzero (fsuc fzero) = refl
eqB₄₀ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ6 fzero (fsuc fzero) fzero = refl
eqB₄₀ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ6 (fsuc fzero) fzero fzero = refl
eqB₄₀ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₀ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₀ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₚ6 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₚ6 {r} ρ = V₁₅-bound r (transport-mat C₄₀ₚ6 L̂₄₀ₚ6 R̂₄₀ₚ6 B₁₅ eqB₄₀ₚ6 (to-basis C₄₀ₚ6 (leaf-coef B₄₀ A₄₀ₚ6 C₄₀ₚ6 eqA₄₀ₚ6 ρ)))

--   这一块的叶子用到的候选编号（升序）[6], 叶子 9 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₀ₚ6 : Fin 1 → Fin 13
Sel₄₀ₚ6 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
o₄₀ₚ6 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₀ₚ6 q ≡ i)) → sumFin (λ k → (A₄₀ₚ6 c k) ⊗ (ω₄₀ i k)) ≡ T₀
o₄₀ₚ6 fzero .(Sel₄₀ₚ6 fzero) (fzero , refl) = refl
o₄₀ₚ6 (fsuc fzero) .(Sel₄₀ₚ6 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₀ₚ6 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₀ₚ6 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₀ (Pos 3) (Out 3) T₄₀ (suc j) p b
lf₄₀ₚ6 pos pos-inj s pick h =
  leaf′ A₄₀ₚ6 pos pos-inj (λ q → Sel₄₀ₚ6 (s q)) pick (λ c q → o₄₀ₚ6 c (Sel₄₀ₚ6 (s q)) (s q , refl)) 9 hyp₄₀ₚ6 h

--   块 7: 目标轨道 15（flatten, 界 9）, 见证 q_l = 101001010, q_t = 000000000, s_r = 020200102（无转置）
L₄₀ₚ7 : Mat₃
L₄₀ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₀ₚ7 : Mat₃
R₄₀ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₀ₚ7 : Mat₃
L̂₄₀ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₀ₚ7 : Mat₃
R̂₄₀ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₀ₚ7 : Fin 2 → Mat₃
C₄₀ₚ7 k = (mm₃ L₄₀ₚ7 (mm₃ (B₁₅ k) R₄₀ₚ7))
A₄₀ₚ7 : Fin 2 → Fin 3 → Trit
A₄₀ₚ7 fzero = vec₃ T₀ T₂ T₀
A₄₀ₚ7 (fsuc fzero) = vec₃ T₂ T₀ T₁
eqA₄₀ₚ7 : ∀ k i j → sumFin (λ l → (A₄₀ₚ7 k l) ⊗ (B₄₀ l i j)) ≡ (C₄₀ₚ7 k i j)
eqA₄₀ₚ7 fzero fzero fzero = refl
eqA₄₀ₚ7 fzero fzero (fsuc fzero) = refl
eqA₄₀ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ7 fzero (fsuc fzero) fzero = refl
eqA₄₀ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ7 (fsuc fzero) fzero fzero = refl
eqA₄₀ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₀ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₄₀ₚ7 (C₄₀ₚ7 k)) R̂₄₀ₚ7) i j ≡ (B₁₅ k i j)
eqB₄₀ₚ7 fzero fzero fzero = refl
eqB₄₀ₚ7 fzero fzero (fsuc fzero) = refl
eqB₄₀ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ7 fzero (fsuc fzero) fzero = refl
eqB₄₀ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ7 (fsuc fzero) fzero fzero = refl
eqB₄₀ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₀ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₀ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₚ7 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₚ7 {r} ρ = V₁₅-bound r (transport-mat C₄₀ₚ7 L̂₄₀ₚ7 R̂₄₀ₚ7 B₁₅ eqB₄₀ₚ7 (to-basis C₄₀ₚ7 (leaf-coef B₄₀ A₄₀ₚ7 C₄₀ₚ7 eqA₄₀ₚ7 ρ)))

--   这一块的叶子用到的候选编号（升序）[7], 叶子 9 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₀ₚ7 : Fin 1 → Fin 13
Sel₄₀ₚ7 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
o₄₀ₚ7 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₀ₚ7 q ≡ i)) → sumFin (λ k → (A₄₀ₚ7 c k) ⊗ (ω₄₀ i k)) ≡ T₀
o₄₀ₚ7 fzero .(Sel₄₀ₚ7 fzero) (fzero , refl) = refl
o₄₀ₚ7 (fsuc fzero) .(Sel₄₀ₚ7 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₀ₚ7 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₀ₚ7 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₀ (Pos 3) (Out 3) T₄₀ (suc j) p b
lf₄₀ₚ7 pos pos-inj s pick h =
  leaf′ A₄₀ₚ7 pos pos-inj (λ q → Sel₄₀ₚ7 (s q)) pick (λ c q → o₄₀ₚ7 c (Sel₄₀ₚ7 (s q)) (s q , refl)) 9 hyp₄₀ₚ7 h

--   块 8: 目标轨道 15（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020102（无转置）
L₄₀ₚ8 : Mat₃
L₄₀ₚ8 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₀ₚ8 : Mat₃
R₄₀ₚ8 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₀ₚ8 : Mat₃
L̂₄₀ₚ8 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₀ₚ8 : Mat₃
R̂₄₀ₚ8 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₀ₚ8 : Fin 2 → Mat₃
C₄₀ₚ8 k = (mm₃ L₄₀ₚ8 (mm₃ (B₁₅ k) R₄₀ₚ8))
A₄₀ₚ8 : Fin 2 → Fin 3 → Trit
A₄₀ₚ8 fzero = vec₃ T₂ T₀ T₀
A₄₀ₚ8 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₄₀ₚ8 : ∀ k i j → sumFin (λ l → (A₄₀ₚ8 k l) ⊗ (B₄₀ l i j)) ≡ (C₄₀ₚ8 k i j)
eqA₄₀ₚ8 fzero fzero fzero = refl
eqA₄₀ₚ8 fzero fzero (fsuc fzero) = refl
eqA₄₀ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ8 fzero (fsuc fzero) fzero = refl
eqA₄₀ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ8 (fsuc fzero) fzero fzero = refl
eqA₄₀ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₀ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₄₀ₚ8 (C₄₀ₚ8 k)) R̂₄₀ₚ8) i j ≡ (B₁₅ k i j)
eqB₄₀ₚ8 fzero fzero fzero = refl
eqB₄₀ₚ8 fzero fzero (fsuc fzero) = refl
eqB₄₀ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ8 fzero (fsuc fzero) fzero = refl
eqB₄₀ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ8 (fsuc fzero) fzero fzero = refl
eqB₄₀ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₀ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₀ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₚ8 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₚ8 {r} ρ = V₁₅-bound r (transport-mat C₄₀ₚ8 L̂₄₀ₚ8 R̂₄₀ₚ8 B₁₅ eqB₄₀ₚ8 (to-basis C₄₀ₚ8 (leaf-coef B₄₀ A₄₀ₚ8 C₄₀ₚ8 eqA₄₀ₚ8 ρ)))

--   这一块的叶子用到的候选编号（升序）[8], 叶子 6 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₀ₚ8 : Fin 1 → Fin 13
Sel₄₀ₚ8 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
o₄₀ₚ8 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₀ₚ8 q ≡ i)) → sumFin (λ k → (A₄₀ₚ8 c k) ⊗ (ω₄₀ i k)) ≡ T₀
o₄₀ₚ8 fzero .(Sel₄₀ₚ8 fzero) (fzero , refl) = refl
o₄₀ₚ8 (fsuc fzero) .(Sel₄₀ₚ8 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₀ₚ8 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₀ₚ8 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₀ (Pos 3) (Out 3) T₄₀ (suc j) p b
lf₄₀ₚ8 pos pos-inj s pick h =
  leaf′ A₄₀ₚ8 pos pos-inj (λ q → Sel₄₀ₚ8 (s q)) pick (λ c q → o₄₀ₚ8 c (Sel₄₀ₚ8 (s q)) (s q , refl)) 9 hyp₄₀ₚ8 h

--   块 9: 目标轨道 15（flatten, 界 9）, 见证 q_l = 201001010, q_t = 000000000, s_r = 010100102（无转置）
L₄₀ₚ9 : Mat₃
L₄₀ₚ9 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₀ₚ9 : Mat₃
R₄₀ₚ9 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₀ₚ9 : Mat₃
L̂₄₀ₚ9 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₀ₚ9 : Mat₃
R̂₄₀ₚ9 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₀ₚ9 : Fin 2 → Mat₃
C₄₀ₚ9 k = (mm₃ L₄₀ₚ9 (mm₃ (B₁₅ k) R₄₀ₚ9))
A₄₀ₚ9 : Fin 2 → Fin 3 → Trit
A₄₀ₚ9 fzero = vec₃ T₀ T₁ T₂
A₄₀ₚ9 (fsuc fzero) = vec₃ T₁ T₀ T₁
eqA₄₀ₚ9 : ∀ k i j → sumFin (λ l → (A₄₀ₚ9 k l) ⊗ (B₄₀ l i j)) ≡ (C₄₀ₚ9 k i j)
eqA₄₀ₚ9 fzero fzero fzero = refl
eqA₄₀ₚ9 fzero fzero (fsuc fzero) = refl
eqA₄₀ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ9 fzero (fsuc fzero) fzero = refl
eqA₄₀ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ9 (fsuc fzero) fzero fzero = refl
eqA₄₀ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₀ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₄₀ₚ9 (C₄₀ₚ9 k)) R̂₄₀ₚ9) i j ≡ (B₁₅ k i j)
eqB₄₀ₚ9 fzero fzero fzero = refl
eqB₄₀ₚ9 fzero fzero (fsuc fzero) = refl
eqB₄₀ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ9 fzero (fsuc fzero) fzero = refl
eqB₄₀ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ9 (fsuc fzero) fzero fzero = refl
eqB₄₀ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₀ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₀ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₚ9 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₚ9 {r} ρ = V₁₅-bound r (transport-mat C₄₀ₚ9 L̂₄₀ₚ9 R̂₄₀ₚ9 B₁₅ eqB₄₀ₚ9 (to-basis C₄₀ₚ9 (leaf-coef B₄₀ A₄₀ₚ9 C₄₀ₚ9 eqA₄₀ₚ9 ρ)))


--   块 10: 目标轨道 15（flatten, 界 9）, 见证 q_l = 201001010, q_t = 000000000, s_r = 010100202（无转置）
L₄₀ₚ10 : Mat₃
L₄₀ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₀ₚ10 : Mat₃
R₄₀ₚ10 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₀ₚ10 : Mat₃
L̂₄₀ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₀ₚ10 : Mat₃
R̂₄₀ₚ10 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₀ₚ10 : Fin 2 → Mat₃
C₄₀ₚ10 k = (mm₃ L₄₀ₚ10 (mm₃ (B₁₅ k) R₄₀ₚ10))
A₄₀ₚ10 : Fin 2 → Fin 3 → Trit
A₄₀ₚ10 fzero = vec₃ T₀ T₁ T₀
A₄₀ₚ10 (fsuc fzero) = vec₃ T₁ T₀ T₁
eqA₄₀ₚ10 : ∀ k i j → sumFin (λ l → (A₄₀ₚ10 k l) ⊗ (B₄₀ l i j)) ≡ (C₄₀ₚ10 k i j)
eqA₄₀ₚ10 fzero fzero fzero = refl
eqA₄₀ₚ10 fzero fzero (fsuc fzero) = refl
eqA₄₀ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ10 fzero (fsuc fzero) fzero = refl
eqA₄₀ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ10 (fsuc fzero) fzero fzero = refl
eqA₄₀ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₀ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₄₀ₚ10 (C₄₀ₚ10 k)) R̂₄₀ₚ10) i j ≡ (B₁₅ k i j)
eqB₄₀ₚ10 fzero fzero fzero = refl
eqB₄₀ₚ10 fzero fzero (fsuc fzero) = refl
eqB₄₀ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ10 fzero (fsuc fzero) fzero = refl
eqB₄₀ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ10 (fsuc fzero) fzero fzero = refl
eqB₄₀ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₀ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₀ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₚ10 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₚ10 {r} ρ = V₁₅-bound r (transport-mat C₄₀ₚ10 L̂₄₀ₚ10 R̂₄₀ₚ10 B₁₅ eqB₄₀ₚ10 (to-basis C₄₀ₚ10 (leaf-coef B₄₀ A₄₀ₚ10 C₄₀ₚ10 eqA₄₀ₚ10 ρ)))


--   块 11: 目标轨道 15（flatten, 界 9）, 见证 q_l = 101001010, q_t = 000000000, s_r = 020200202（无转置）
L₄₀ₚ11 : Mat₃
L₄₀ₚ11 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₀ₚ11 : Mat₃
R₄₀ₚ11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₀ₚ11 : Mat₃
L̂₄₀ₚ11 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₀ₚ11 : Mat₃
R̂₄₀ₚ11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₀ₚ11 : Fin 2 → Mat₃
C₄₀ₚ11 k = (mm₃ L₄₀ₚ11 (mm₃ (B₁₅ k) R₄₀ₚ11))
A₄₀ₚ11 : Fin 2 → Fin 3 → Trit
A₄₀ₚ11 fzero = vec₃ T₀ T₂ T₂
A₄₀ₚ11 (fsuc fzero) = vec₃ T₂ T₀ T₁
eqA₄₀ₚ11 : ∀ k i j → sumFin (λ l → (A₄₀ₚ11 k l) ⊗ (B₄₀ l i j)) ≡ (C₄₀ₚ11 k i j)
eqA₄₀ₚ11 fzero fzero fzero = refl
eqA₄₀ₚ11 fzero fzero (fsuc fzero) = refl
eqA₄₀ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ11 fzero (fsuc fzero) fzero = refl
eqA₄₀ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ11 (fsuc fzero) fzero fzero = refl
eqA₄₀ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₀ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₄₀ₚ11 (C₄₀ₚ11 k)) R̂₄₀ₚ11) i j ≡ (B₁₅ k i j)
eqB₄₀ₚ11 fzero fzero fzero = refl
eqB₄₀ₚ11 fzero fzero (fsuc fzero) = refl
eqB₄₀ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ11 fzero (fsuc fzero) fzero = refl
eqB₄₀ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ11 (fsuc fzero) fzero fzero = refl
eqB₄₀ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₀ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₀ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₚ11 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₚ11 {r} ρ = V₁₅-bound r (transport-mat C₄₀ₚ11 L̂₄₀ₚ11 R̂₄₀ₚ11 B₁₅ eqB₄₀ₚ11 (to-basis C₄₀ₚ11 (leaf-coef B₄₀ A₄₀ₚ11 C₄₀ₚ11 eqA₄₀ₚ11 ρ)))


--   块 12: 目标轨道 15（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020202（无转置）
L₄₀ₚ12 : Mat₃
L₄₀ₚ12 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₀ₚ12 : Mat₃
R₄₀ₚ12 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₀ₚ12 : Mat₃
L̂₄₀ₚ12 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₀ₚ12 : Mat₃
R̂₄₀ₚ12 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₀ₚ12 : Fin 2 → Mat₃
C₄₀ₚ12 k = (mm₃ L₄₀ₚ12 (mm₃ (B₁₅ k) R₄₀ₚ12))
A₄₀ₚ12 : Fin 2 → Fin 3 → Trit
A₄₀ₚ12 fzero = vec₃ T₂ T₀ T₀
A₄₀ₚ12 (fsuc fzero) = vec₃ T₀ T₂ T₁
eqA₄₀ₚ12 : ∀ k i j → sumFin (λ l → (A₄₀ₚ12 k l) ⊗ (B₄₀ l i j)) ≡ (C₄₀ₚ12 k i j)
eqA₄₀ₚ12 fzero fzero fzero = refl
eqA₄₀ₚ12 fzero fzero (fsuc fzero) = refl
eqA₄₀ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ12 fzero (fsuc fzero) fzero = refl
eqA₄₀ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ12 (fsuc fzero) fzero fzero = refl
eqA₄₀ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₀ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₄₀ₚ12 (C₄₀ₚ12 k)) R̂₄₀ₚ12) i j ≡ (B₁₅ k i j)
eqB₄₀ₚ12 fzero fzero fzero = refl
eqB₄₀ₚ12 fzero fzero (fsuc fzero) = refl
eqB₄₀ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ12 fzero (fsuc fzero) fzero = refl
eqB₄₀ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ12 (fsuc fzero) fzero fzero = refl
eqB₄₀ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₀ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₀ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₚ12 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₚ12 {r} ρ = V₁₅-bound r (transport-mat C₄₀ₚ12 L̂₄₀ₚ12 R̂₄₀ₚ12 B₁₅ eqB₄₀ₚ12 (to-basis C₄₀ₚ12 (leaf-coef B₄₀ A₄₀ₚ12 C₄₀ₚ12 eqA₄₀ₚ12 ρ)))


-- 叶子（668 片: 直线 93、平面 575）: 路径、mask 选中的格（证书从最早的一格数起; 内核的 path-nth 从最新数起, 所以格取 n−1−格）
--   叶 0: 路径 (0, 0), 选格 [0, 1], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ0 : Fin 2 → Fin 1
s₄₀ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1: 路径 (1, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ1 : Fin 2 → Fin 1
s₄₀ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2: 路径 (1, 1), 选格 [0, 1], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ2 : Fin 2 → Fin 1
s₄₀ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 3: 路径 (2, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ3 : Fin 2 → Fin 1
s₄₀ₗ3 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 4: 路径 (2, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ4 : Fin 2 → Fin 1
s₄₀ₗ4 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 5: 路径 (2, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ5 : Fin 2 → Fin 1
s₄₀ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 6: 路径 (2, 2), 选格 [0, 1], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ6 : Fin 2 → Fin 1
s₄₀ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 7: 路径 (3), 选格 [0], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ7 : Fin 1 → Fin 1
s₄₀ₗ7 = (λ { fzero → fzero })

--   叶 8: 路径 (4, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ8 : Fin 2 → Fin 1
s₄₀ₗ8 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 9: 路径 (4, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ9 : Fin 2 → Fin 1
s₄₀ₗ9 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 10: 路径 (4, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ10 : Fin 2 → Fin 1
s₄₀ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 11: 路径 (4, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ11 : Fin 2 → Fin 1
s₄₀ₗ11 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 12: 路径 (4, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ12 : Fin 2 → Fin 1
s₄₀ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 13: 路径 (4, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ13 : Fin 2 → Fin 1
s₄₀ₗ13 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 14: 路径 (4, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ14 : Fin 2 → Fin 1
s₄₀ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 15: 路径 (4, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ15 : Fin 1 → Fin 1
s₄₀ₗ15 = (λ { fzero → fzero })

--   叶 16: 路径 (4, 4), 选格 [0, 1], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ16 : Fin 2 → Fin 1
s₄₀ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 17: 路径 (5, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ17 : Fin 2 → Fin 1
s₄₀ₗ17 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 18: 路径 (5, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ18 : Fin 2 → Fin 1
s₄₀ₗ18 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 19: 路径 (5, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ19 : Fin 2 → Fin 1
s₄₀ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 20: 路径 (5, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ20 : Fin 2 → Fin 1
s₄₀ₗ20 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 21: 路径 (5, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ21 : Fin 2 → Fin 1
s₄₀ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 22: 路径 (5, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ22 : Fin 2 → Fin 1
s₄₀ₗ22 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 23: 路径 (5, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ23 : Fin 2 → Fin 1
s₄₀ₗ23 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 24: 路径 (5, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ24 : Fin 1 → Fin 1
s₄₀ₗ24 = (λ { fzero → fzero })

--   叶 25: 路径 (5, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ25 : Fin 2 → Fin 1
s₄₀ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 26: 路径 (5, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ26 : Fin 2 → Fin 1
s₄₀ₗ26 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 27: 路径 (5, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ27 : Fin 2 → Fin 1
s₄₀ₗ27 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 28: 路径 (5, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ28 : Fin 2 → Fin 1
s₄₀ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 29: 路径 (5, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ29 : Fin 2 → Fin 1
s₄₀ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 30: 路径 (5, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ30 : Fin 2 → Fin 1
s₄₀ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 31: 路径 (5, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ31 : Fin 2 → Fin 1
s₄₀ₗ31 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 32: 路径 (5, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ32 : Fin 1 → Fin 1
s₄₀ₗ32 = (λ { fzero → fzero })

--   叶 33: 路径 (5, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ33 : Fin 2 → Fin 1
s₄₀ₗ33 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 34: 路径 (5, 5), 选格 [0, 1], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ34 : Fin 2 → Fin 1
s₄₀ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 35: 路径 (6, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ35 : Fin 2 → Fin 1
s₄₀ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 36: 路径 (6, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ36 : Fin 2 → Fin 1
s₄₀ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 37: 路径 (6, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ37 : Fin 2 → Fin 1
s₄₀ₗ37 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 38: 路径 (6, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ38 : Fin 2 → Fin 1
s₄₀ₗ38 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 39: 路径 (6, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ39 : Fin 2 → Fin 1
s₄₀ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 40: 路径 (6, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ40 : Fin 2 → Fin 1
s₄₀ₗ40 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 41: 路径 (6, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ41 : Fin 2 → Fin 1
s₄₀ₗ41 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 42: 路径 (6, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ42 : Fin 1 → Fin 1
s₄₀ₗ42 = (λ { fzero → fzero })

--   叶 43: 路径 (6, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ43 : Fin 2 → Fin 1
s₄₀ₗ43 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 44: 路径 (6, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ44 : Fin 2 → Fin 1
s₄₀ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 45: 路径 (6, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ45 : Fin 2 → Fin 1
s₄₀ₗ45 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 46: 路径 (6, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ46 : Fin 2 → Fin 1
s₄₀ₗ46 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 47: 路径 (6, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ47 : Fin 2 → Fin 1
s₄₀ₗ47 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 48: 路径 (6, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ48 : Fin 2 → Fin 1
s₄₀ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 49: 路径 (6, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ49 : Fin 2 → Fin 1
s₄₀ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 50: 路径 (6, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ50 : Fin 1 → Fin 1
s₄₀ₗ50 = (λ { fzero → fzero })

--   叶 51: 路径 (6, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ51 : Fin 2 → Fin 1
s₄₀ₗ51 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 52: 路径 (6, 5, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ52 : Fin 2 → Fin 1
s₄₀ₗ52 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 53: 路径 (6, 5, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ53 : Fin 2 → Fin 1
s₄₀ₗ53 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 54: 路径 (6, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ54 : Fin 2 → Fin 1
s₄₀ₗ54 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 55: 路径 (6, 5, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ55 : Fin 2 → Fin 1
s₄₀ₗ55 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 56: 路径 (6, 5, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ56 : Fin 2 → Fin 1
s₄₀ₗ56 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 57: 路径 (6, 5, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ57 : Fin 2 → Fin 1
s₄₀ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 58: 路径 (6, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ58 : Fin 2 → Fin 1
s₄₀ₗ58 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 59: 路径 (6, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ59 : Fin 1 → Fin 1
s₄₀ₗ59 = (λ { fzero → fzero })

--   叶 60: 路径 (6, 5, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ60 : Fin 2 → Fin 1
s₄₀ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 61: 路径 (6, 5, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ61 : Fin 2 → Fin 1
s₄₀ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 62: 路径 (6, 5, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ62 : Fin 2 → Fin 1
s₄₀ₗ62 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 63: 路径 (6, 5, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ63 : Fin 2 → Fin 1
s₄₀ₗ63 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 64: 路径 (6, 5, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ64 : Fin 2 → Fin 1
s₄₀ₗ64 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 65: 路径 (6, 5, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ65 : Fin 2 → Fin 1
s₄₀ₗ65 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 66: 路径 (6, 5, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ66 : Fin 2 → Fin 1
s₄₀ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 67: 路径 (6, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ67 : Fin 1 → Fin 1
s₄₀ₗ67 = (λ { fzero → fzero })

--   叶 68: 路径 (6, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ68 : Fin 2 → Fin 1
s₄₀ₗ68 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 69: 路径 (6, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ69 : Fin 2 → Fin 1
s₄₀ₗ69 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 70: 路径 (6, 6), 选格 [0, 1], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ70 : Fin 2 → Fin 1
s₄₀ₗ70 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 71: 路径 (7, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ71 : Fin 2 → Fin 1
s₄₀ₗ71 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 72: 路径 (7, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ72 : Fin 2 → Fin 1
s₄₀ₗ72 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 73: 路径 (7, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ73 : Fin 2 → Fin 1
s₄₀ₗ73 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 74: 路径 (7, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ74 : Fin 2 → Fin 1
s₄₀ₗ74 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 75: 路径 (7, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ75 : Fin 2 → Fin 1
s₄₀ₗ75 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 76: 路径 (7, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ76 : Fin 2 → Fin 1
s₄₀ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 77: 路径 (7, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ77 : Fin 2 → Fin 1
s₄₀ₗ77 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 78: 路径 (7, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ78 : Fin 1 → Fin 1
s₄₀ₗ78 = (λ { fzero → fzero })

--   叶 79: 路径 (7, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ79 : Fin 2 → Fin 1
s₄₀ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 80: 路径 (7, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ80 : Fin 2 → Fin 1
s₄₀ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 81: 路径 (7, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ81 : Fin 2 → Fin 1
s₄₀ₗ81 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 82: 路径 (7, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ82 : Fin 2 → Fin 1
s₄₀ₗ82 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 83: 路径 (7, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ83 : Fin 2 → Fin 1
s₄₀ₗ83 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 84: 路径 (7, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ84 : Fin 2 → Fin 1
s₄₀ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 85: 路径 (7, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ85 : Fin 2 → Fin 1
s₄₀ₗ85 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 86: 路径 (7, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ86 : Fin 1 → Fin 1
s₄₀ₗ86 = (λ { fzero → fzero })

--   叶 87: 路径 (7, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ87 : Fin 2 → Fin 1
s₄₀ₗ87 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 88: 路径 (7, 5), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ88 : Fin 1 → Fin 3 → Trit
A₄₀ₗ88 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ88 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ88 c k) ⊗ (ω₄₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ88 fzero fzero = refl
orth₄₀ₗ88 fzero (fsuc fzero) = refl
hyp₄₀ₗ88 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ88 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ88 = line-bound≡ B₄₀ A₄₀ₗ88 9 refl

--   叶 89: 路径 (7, 6, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ89 : Fin 2 → Fin 1
s₄₀ₗ89 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 90: 路径 (7, 6, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ90 : Fin 2 → Fin 1
s₄₀ₗ90 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 91: 路径 (7, 6, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ91 : Fin 2 → Fin 1
s₄₀ₗ91 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 92: 路径 (7, 6, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ92 : Fin 2 → Fin 1
s₄₀ₗ92 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 93: 路径 (7, 6, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ93 : Fin 2 → Fin 1
s₄₀ₗ93 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 94: 路径 (7, 6, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ94 : Fin 2 → Fin 1
s₄₀ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 95: 路径 (7, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ95 : Fin 2 → Fin 1
s₄₀ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 96: 路径 (7, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ96 : Fin 1 → Fin 1
s₄₀ₗ96 = (λ { fzero → fzero })

--   叶 97: 路径 (7, 6, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ97 : Fin 2 → Fin 1
s₄₀ₗ97 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 98: 路径 (7, 6, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ98 : Fin 2 → Fin 1
s₄₀ₗ98 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 99: 路径 (7, 6, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ99 : Fin 2 → Fin 1
s₄₀ₗ99 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 100: 路径 (7, 6, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ100 : Fin 2 → Fin 1
s₄₀ₗ100 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 101: 路径 (7, 6, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ101 : Fin 2 → Fin 1
s₄₀ₗ101 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 102: 路径 (7, 6, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ102 : Fin 2 → Fin 1
s₄₀ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 103: 路径 (7, 6, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ103 : Fin 2 → Fin 1
s₄₀ₗ103 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 104: 路径 (7, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ104 : Fin 1 → Fin 1
s₄₀ₗ104 = (λ { fzero → fzero })

--   叶 105: 路径 (7, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ105 : Fin 2 → Fin 1
s₄₀ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 106: 路径 (7, 6, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ106 : Fin 1 → Fin 3 → Trit
A₄₀ₗ106 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ106 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ106 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ106 fzero fzero = refl
orth₄₀ₗ106 fzero (fsuc fzero) = refl
hyp₄₀ₗ106 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ106 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ106 = line-bound≡ B₄₀ A₄₀ₗ106 9 refl

--   叶 107: 路径 (7, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ107 : Fin 2 → Fin 1
s₄₀ₗ107 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 108: 路径 (7, 7), 选格 [0, 1], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ108 : Fin 2 → Fin 1
s₄₀ₗ108 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 109: 路径 (8, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ109 : Fin 2 → Fin 1
s₄₀ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 110: 路径 (8, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ110 : Fin 2 → Fin 1
s₄₀ₗ110 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 111: 路径 (8, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ111 : Fin 2 → Fin 1
s₄₀ₗ111 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 112: 路径 (8, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ112 : Fin 2 → Fin 1
s₄₀ₗ112 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 113: 路径 (8, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ113 : Fin 2 → Fin 1
s₄₀ₗ113 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 114: 路径 (8, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ114 : Fin 2 → Fin 1
s₄₀ₗ114 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 115: 路径 (8, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ115 : Fin 2 → Fin 1
s₄₀ₗ115 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 116: 路径 (8, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ116 : Fin 1 → Fin 1
s₄₀ₗ116 = (λ { fzero → fzero })

--   叶 117: 路径 (8, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ117 : Fin 2 → Fin 1
s₄₀ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 118: 路径 (8, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ118 : Fin 2 → Fin 1
s₄₀ₗ118 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 119: 路径 (8, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ119 : Fin 2 → Fin 1
s₄₀ₗ119 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 120: 路径 (8, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ120 : Fin 2 → Fin 1
s₄₀ₗ120 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 121: 路径 (8, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ121 : Fin 2 → Fin 1
s₄₀ₗ121 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 122: 路径 (8, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ122 : Fin 2 → Fin 1
s₄₀ₗ122 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 123: 路径 (8, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ123 : Fin 2 → Fin 1
s₄₀ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 124: 路径 (8, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ124 : Fin 1 → Fin 1
s₄₀ₗ124 = (λ { fzero → fzero })

--   叶 125: 路径 (8, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ125 : Fin 2 → Fin 1
s₄₀ₗ125 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 126: 路径 (8, 5, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ126 : Fin 2 → Fin 1
s₄₀ₗ126 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 127: 路径 (8, 5, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ127 : Fin 2 → Fin 1
s₄₀ₗ127 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 128: 路径 (8, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ128 : Fin 2 → Fin 1
s₄₀ₗ128 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 129: 路径 (8, 5, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ129 : Fin 2 → Fin 1
s₄₀ₗ129 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 130: 路径 (8, 5, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ130 : Fin 2 → Fin 1
s₄₀ₗ130 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 131: 路径 (8, 5, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ131 : Fin 2 → Fin 1
s₄₀ₗ131 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 132: 路径 (8, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ132 : Fin 2 → Fin 1
s₄₀ₗ132 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 133: 路径 (8, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ133 : Fin 1 → Fin 1
s₄₀ₗ133 = (λ { fzero → fzero })

--   叶 134: 路径 (8, 5, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ134 : Fin 2 → Fin 1
s₄₀ₗ134 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 135: 路径 (8, 5, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ135 : Fin 2 → Fin 1
s₄₀ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 136: 路径 (8, 5, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ136 : Fin 2 → Fin 1
s₄₀ₗ136 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 137: 路径 (8, 5, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ137 : Fin 2 → Fin 1
s₄₀ₗ137 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 138: 路径 (8, 5, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ138 : Fin 2 → Fin 1
s₄₀ₗ138 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 139: 路径 (8, 5, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ139 : Fin 2 → Fin 1
s₄₀ₗ139 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 140: 路径 (8, 5, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ140 : Fin 2 → Fin 1
s₄₀ₗ140 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 141: 路径 (8, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ141 : Fin 1 → Fin 1
s₄₀ₗ141 = (λ { fzero → fzero })

--   叶 142: 路径 (8, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ142 : Fin 2 → Fin 1
s₄₀ₗ142 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 143: 路径 (8, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ143 : Fin 2 → Fin 1
s₄₀ₗ143 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 144: 路径 (8, 6), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ144 : Fin 1 → Fin 3 → Trit
A₄₀ₗ144 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ144 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ144 c k) ⊗ (ω₄₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ144 fzero fzero = refl
orth₄₀ₗ144 fzero (fsuc fzero) = refl
hyp₄₀ₗ144 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ144 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ144 = line-bound≡ B₄₀ A₄₀ₗ144 9 refl

--   叶 145: 路径 (8, 7, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ145 : Fin 2 → Fin 1
s₄₀ₗ145 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 146: 路径 (8, 7, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ146 : Fin 2 → Fin 1
s₄₀ₗ146 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 147: 路径 (8, 7, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ147 : Fin 2 → Fin 1
s₄₀ₗ147 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 148: 路径 (8, 7, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ148 : Fin 2 → Fin 1
s₄₀ₗ148 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 149: 路径 (8, 7, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ149 : Fin 2 → Fin 1
s₄₀ₗ149 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 150: 路径 (8, 7, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ150 : Fin 2 → Fin 1
s₄₀ₗ150 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 151: 路径 (8, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ151 : Fin 2 → Fin 1
s₄₀ₗ151 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 152: 路径 (8, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ152 : Fin 1 → Fin 1
s₄₀ₗ152 = (λ { fzero → fzero })

--   叶 153: 路径 (8, 7, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ153 : Fin 2 → Fin 1
s₄₀ₗ153 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 154: 路径 (8, 7, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ154 : Fin 2 → Fin 1
s₄₀ₗ154 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 155: 路径 (8, 7, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ155 : Fin 2 → Fin 1
s₄₀ₗ155 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 156: 路径 (8, 7, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ156 : Fin 2 → Fin 1
s₄₀ₗ156 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 157: 路径 (8, 7, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ157 : Fin 2 → Fin 1
s₄₀ₗ157 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 158: 路径 (8, 7, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ158 : Fin 2 → Fin 1
s₄₀ₗ158 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 159: 路径 (8, 7, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ159 : Fin 2 → Fin 1
s₄₀ₗ159 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 160: 路径 (8, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ160 : Fin 1 → Fin 1
s₄₀ₗ160 = (λ { fzero → fzero })

--   叶 161: 路径 (8, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ161 : Fin 2 → Fin 1
s₄₀ₗ161 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 162: 路径 (8, 7, 5), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ162 : Fin 1 → Fin 3 → Trit
A₄₀ₗ162 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ162 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ162 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ162 fzero fzero = refl
orth₄₀ₗ162 fzero (fsuc fzero) = refl
hyp₄₀ₗ162 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ162 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ162 = line-bound≡ B₄₀ A₄₀ₗ162 9 refl

--   叶 163: 路径 (8, 7, 6), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ163 : Fin 1 → Fin 3 → Trit
A₄₀ₗ163 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ163 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ163 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ163 fzero fzero = refl
orth₄₀ₗ163 fzero (fsuc fzero) = refl
hyp₄₀ₗ163 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ163 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ163 = line-bound≡ B₄₀ A₄₀ₗ163 9 refl

--   叶 164: 路径 (8, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ164 : Fin 2 → Fin 1
s₄₀ₗ164 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 165: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ165 : Fin 2 → Fin 1
s₄₀ₗ165 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 166: 路径 (9, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ166 : Fin 2 → Fin 1
s₄₀ₗ166 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 167: 路径 (9, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ167 : Fin 2 → Fin 1
s₄₀ₗ167 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 168: 路径 (9, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ168 : Fin 2 → Fin 1
s₄₀ₗ168 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 169: 路径 (9, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ169 : Fin 2 → Fin 1
s₄₀ₗ169 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 170: 路径 (9, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ170 : Fin 2 → Fin 1
s₄₀ₗ170 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 171: 路径 (9, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ171 : Fin 2 → Fin 1
s₄₀ₗ171 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 172: 路径 (9, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ172 : Fin 2 → Fin 1
s₄₀ₗ172 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 173: 路径 (9, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ173 : Fin 1 → Fin 1
s₄₀ₗ173 = (λ { fzero → fzero })

--   叶 174: 路径 (9, 4), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ174 : Fin 1 → Fin 3 → Trit
A₄₀ₗ174 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ174 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ174 c k) ⊗ (ω₄₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ174 fzero fzero = refl
orth₄₀ₗ174 fzero (fsuc fzero) = refl
hyp₄₀ₗ174 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ174 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ174 = line-bound≡ B₄₀ A₄₀ₗ174 9 refl

--   叶 175: 路径 (9, 5, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ175 : Fin 2 → Fin 1
s₄₀ₗ175 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 176: 路径 (9, 5, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ176 : Fin 2 → Fin 1
s₄₀ₗ176 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 177: 路径 (9, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ177 : Fin 2 → Fin 1
s₄₀ₗ177 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 178: 路径 (9, 5, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ178 : Fin 2 → Fin 1
s₄₀ₗ178 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 179: 路径 (9, 5, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ179 : Fin 2 → Fin 1
s₄₀ₗ179 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 180: 路径 (9, 5, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ180 : Fin 2 → Fin 1
s₄₀ₗ180 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 181: 路径 (9, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ181 : Fin 2 → Fin 1
s₄₀ₗ181 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 182: 路径 (9, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ182 : Fin 1 → Fin 1
s₄₀ₗ182 = (λ { fzero → fzero })

--   叶 183: 路径 (9, 5, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ183 : Fin 1 → Fin 3 → Trit
A₄₀ₗ183 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ183 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ183 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ183 fzero fzero = refl
orth₄₀ₗ183 fzero (fsuc fzero) = refl
hyp₄₀ₗ183 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ183 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ183 = line-bound≡ B₄₀ A₄₀ₗ183 9 refl

--   叶 184: 路径 (9, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ184 : Fin 2 → Fin 1
s₄₀ₗ184 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 185: 路径 (9, 6, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ185 : Fin 2 → Fin 1
s₄₀ₗ185 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 186: 路径 (9, 6, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ186 : Fin 2 → Fin 1
s₄₀ₗ186 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 187: 路径 (9, 6, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ187 : Fin 2 → Fin 1
s₄₀ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 188: 路径 (9, 6, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ188 : Fin 2 → Fin 1
s₄₀ₗ188 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 189: 路径 (9, 6, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ189 : Fin 2 → Fin 1
s₄₀ₗ189 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 190: 路径 (9, 6, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ190 : Fin 2 → Fin 1
s₄₀ₗ190 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 191: 路径 (9, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ191 : Fin 2 → Fin 1
s₄₀ₗ191 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 192: 路径 (9, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ192 : Fin 1 → Fin 1
s₄₀ₗ192 = (λ { fzero → fzero })

--   叶 193: 路径 (9, 6, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ193 : Fin 1 → Fin 3 → Trit
A₄₀ₗ193 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ193 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ193 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ193 fzero fzero = refl
orth₄₀ₗ193 fzero (fsuc fzero) = refl
hyp₄₀ₗ193 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ193 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ193 = line-bound≡ B₄₀ A₄₀ₗ193 9 refl

--   叶 194: 路径 (9, 6, 5, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ194 : Fin 2 → Fin 1
s₄₀ₗ194 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 195: 路径 (9, 6, 5, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ195 : Fin 2 → Fin 1
s₄₀ₗ195 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 196: 路径 (9, 6, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ196 : Fin 2 → Fin 1
s₄₀ₗ196 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 197: 路径 (9, 6, 5, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ197 : Fin 2 → Fin 1
s₄₀ₗ197 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 198: 路径 (9, 6, 5, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ198 : Fin 2 → Fin 1
s₄₀ₗ198 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 199: 路径 (9, 6, 5, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ199 : Fin 2 → Fin 1
s₄₀ₗ199 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 200: 路径 (9, 6, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ200 : Fin 2 → Fin 1
s₄₀ₗ200 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 201: 路径 (9, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ201 : Fin 1 → Fin 1
s₄₀ₗ201 = (λ { fzero → fzero })

--   叶 202: 路径 (9, 6, 5, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ202 : Fin 1 → Fin 3 → Trit
A₄₀ₗ202 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ202 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ202 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ202 fzero fzero = refl
orth₄₀ₗ202 fzero (fsuc fzero) = refl
hyp₄₀ₗ202 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ202 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ202 = line-bound≡ B₄₀ A₄₀ₗ202 9 refl

--   叶 203: 路径 (9, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ203 : Fin 2 → Fin 1
s₄₀ₗ203 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 204: 路径 (9, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ204 : Fin 2 → Fin 1
s₄₀ₗ204 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 205: 路径 (9, 7, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ205 : Fin 2 → Fin 1
s₄₀ₗ205 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 206: 路径 (9, 7, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ206 : Fin 2 → Fin 1
s₄₀ₗ206 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 207: 路径 (9, 7, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ207 : Fin 2 → Fin 1
s₄₀ₗ207 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 208: 路径 (9, 7, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ208 : Fin 2 → Fin 1
s₄₀ₗ208 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 209: 路径 (9, 7, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ209 : Fin 2 → Fin 1
s₄₀ₗ209 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 210: 路径 (9, 7, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ210 : Fin 2 → Fin 1
s₄₀ₗ210 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 211: 路径 (9, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ211 : Fin 2 → Fin 1
s₄₀ₗ211 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 212: 路径 (9, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ212 : Fin 1 → Fin 1
s₄₀ₗ212 = (λ { fzero → fzero })

--   叶 213: 路径 (9, 7, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ213 : Fin 1 → Fin 3 → Trit
A₄₀ₗ213 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ213 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ213 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ213 fzero fzero = refl
orth₄₀ₗ213 fzero (fsuc fzero) = refl
hyp₄₀ₗ213 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ213 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ213 = line-bound≡ B₄₀ A₄₀ₗ213 9 refl

--   叶 214: 路径 (9, 7, 5), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ214 : Fin 1 → Fin 3 → Trit
A₄₀ₗ214 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ214 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ214 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ214 fzero fzero = refl
orth₄₀ₗ214 fzero (fsuc fzero) = refl
hyp₄₀ₗ214 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ214 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ214 = line-bound≡ B₄₀ A₄₀ₗ214 9 refl

--   叶 215: 路径 (9, 7, 6, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ215 : Fin 2 → Fin 1
s₄₀ₗ215 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 216: 路径 (9, 7, 6, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ216 : Fin 2 → Fin 1
s₄₀ₗ216 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 217: 路径 (9, 7, 6, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ217 : Fin 2 → Fin 1
s₄₀ₗ217 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 218: 路径 (9, 7, 6, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ218 : Fin 2 → Fin 1
s₄₀ₗ218 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 219: 路径 (9, 7, 6, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ219 : Fin 2 → Fin 1
s₄₀ₗ219 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 220: 路径 (9, 7, 6, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ220 : Fin 2 → Fin 1
s₄₀ₗ220 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 221: 路径 (9, 7, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ221 : Fin 2 → Fin 1
s₄₀ₗ221 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 222: 路径 (9, 7, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ222 : Fin 1 → Fin 1
s₄₀ₗ222 = (λ { fzero → fzero })

--   叶 223: 路径 (9, 7, 6, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ223 : Fin 1 → Fin 3 → Trit
A₄₀ₗ223 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ223 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ223 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ223 fzero fzero = refl
orth₄₀ₗ223 fzero (fsuc fzero) = refl
hyp₄₀ₗ223 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ223 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ223 = line-bound≡ B₄₀ A₄₀ₗ223 9 refl

--   叶 224: 路径 (9, 7, 6, 5), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ224 : Fin 1 → Fin 3 → Trit
A₄₀ₗ224 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ224 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ224 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ224 fzero fzero = refl
orth₄₀ₗ224 fzero (fsuc fzero) = refl
hyp₄₀ₗ224 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ224 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ224 = line-bound≡ B₄₀ A₄₀ₗ224 9 refl

--   叶 225: 路径 (9, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ225 : Fin 2 → Fin 1
s₄₀ₗ225 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 226: 路径 (9, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ226 : Fin 2 → Fin 1
s₄₀ₗ226 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 227: 路径 (9, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ227 : Fin 2 → Fin 1
s₄₀ₗ227 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 228: 路径 (9, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ228 : Fin 2 → Fin 1
s₄₀ₗ228 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 229: 路径 (9, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ229 : Fin 2 → Fin 1
s₄₀ₗ229 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 230: 路径 (9, 8, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ230 : Fin 2 → Fin 1
s₄₀ₗ230 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 231: 路径 (9, 8, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ231 : Fin 2 → Fin 1
s₄₀ₗ231 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 232: 路径 (9, 8, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ232 : Fin 2 → Fin 1
s₄₀ₗ232 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 233: 路径 (9, 8, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ233 : Fin 2 → Fin 1
s₄₀ₗ233 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 234: 路径 (9, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ234 : Fin 1 → Fin 1
s₄₀ₗ234 = (λ { fzero → fzero })

--   叶 235: 路径 (9, 8, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ235 : Fin 1 → Fin 3 → Trit
A₄₀ₗ235 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ235 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ235 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ235 fzero fzero = refl
orth₄₀ₗ235 fzero (fsuc fzero) = refl
hyp₄₀ₗ235 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ235 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ235 = line-bound≡ B₄₀ A₄₀ₗ235 9 refl

--   叶 236: 路径 (9, 8, 5, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ236 : Fin 2 → Fin 1
s₄₀ₗ236 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 237: 路径 (9, 8, 5, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ237 : Fin 2 → Fin 1
s₄₀ₗ237 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 238: 路径 (9, 8, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ238 : Fin 2 → Fin 1
s₄₀ₗ238 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 239: 路径 (9, 8, 5, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ239 : Fin 2 → Fin 1
s₄₀ₗ239 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 240: 路径 (9, 8, 5, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ240 : Fin 2 → Fin 1
s₄₀ₗ240 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 241: 路径 (9, 8, 5, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ241 : Fin 2 → Fin 1
s₄₀ₗ241 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 242: 路径 (9, 8, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ242 : Fin 2 → Fin 1
s₄₀ₗ242 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 243: 路径 (9, 8, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ243 : Fin 1 → Fin 1
s₄₀ₗ243 = (λ { fzero → fzero })

--   叶 244: 路径 (9, 8, 5, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ244 : Fin 1 → Fin 3 → Trit
A₄₀ₗ244 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ244 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ244 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ244 fzero fzero = refl
orth₄₀ₗ244 fzero (fsuc fzero) = refl
hyp₄₀ₗ244 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ244 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ244 = line-bound≡ B₄₀ A₄₀ₗ244 9 refl

--   叶 245: 路径 (9, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ245 : Fin 2 → Fin 1
s₄₀ₗ245 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 246: 路径 (9, 8, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ246 : Fin 1 → Fin 3 → Trit
A₄₀ₗ246 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ246 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ246 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ246 fzero fzero = refl
orth₄₀ₗ246 fzero (fsuc fzero) = refl
hyp₄₀ₗ246 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ246 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ246 = line-bound≡ B₄₀ A₄₀ₗ246 9 refl

--   叶 247: 路径 (9, 8, 7, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ247 : Fin 2 → Fin 1
s₄₀ₗ247 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 248: 路径 (9, 8, 7, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ248 : Fin 2 → Fin 1
s₄₀ₗ248 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 249: 路径 (9, 8, 7, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ249 : Fin 2 → Fin 1
s₄₀ₗ249 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 250: 路径 (9, 8, 7, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ250 : Fin 2 → Fin 1
s₄₀ₗ250 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 251: 路径 (9, 8, 7, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ251 : Fin 2 → Fin 1
s₄₀ₗ251 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 252: 路径 (9, 8, 7, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ252 : Fin 2 → Fin 1
s₄₀ₗ252 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 253: 路径 (9, 8, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ253 : Fin 2 → Fin 1
s₄₀ₗ253 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 254: 路径 (9, 8, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ254 : Fin 1 → Fin 1
s₄₀ₗ254 = (λ { fzero → fzero })

--   叶 255: 路径 (9, 8, 7, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ255 : Fin 1 → Fin 3 → Trit
A₄₀ₗ255 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ255 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ255 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ255 fzero fzero = refl
orth₄₀ₗ255 fzero (fsuc fzero) = refl
hyp₄₀ₗ255 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ255 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ255 = line-bound≡ B₄₀ A₄₀ₗ255 9 refl

--   叶 256: 路径 (9, 8, 7, 5), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ256 : Fin 1 → Fin 3 → Trit
A₄₀ₗ256 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ256 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ256 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ256 fzero fzero = refl
orth₄₀ₗ256 fzero (fsuc fzero) = refl
hyp₄₀ₗ256 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ256 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ256 = line-bound≡ B₄₀ A₄₀ₗ256 9 refl

--   叶 257: 路径 (9, 8, 7, 6), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ257 : Fin 1 → Fin 3 → Trit
A₄₀ₗ257 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ257 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ257 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ257 fzero fzero = refl
orth₄₀ₗ257 fzero (fsuc fzero) = refl
hyp₄₀ₗ257 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ257 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ257 = line-bound≡ B₄₀ A₄₀ₗ257 9 refl

--   叶 258: 路径 (9, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ258 : Fin 2 → Fin 1
s₄₀ₗ258 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 259: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ259 : Fin 2 → Fin 1
s₄₀ₗ259 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 260: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₀ₗ260 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₀ₚ9 c k) ⊗ (ω₄₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ260 fzero fzero = refl
orth₄₀ₗ260 fzero (fsuc fzero) = refl
orth₄₀ₗ260 (fsuc fzero) fzero = refl
orth₄₀ₗ260 (fsuc fzero) (fsuc fzero) = refl

--   叶 261: 路径 (10, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ261 : Fin 2 → Fin 1
s₄₀ₗ261 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 262: 路径 (10, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ262 : Fin 2 → Fin 1
s₄₀ₗ262 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 263: 路径 (10, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ263 : Fin 2 → Fin 1
s₄₀ₗ263 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 264: 路径 (10, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ264 : Fin 2 → Fin 1
s₄₀ₗ264 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 265: 路径 (10, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ265 : Fin 2 → Fin 1
s₄₀ₗ265 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 266: 路径 (10, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ266 : Fin 2 → Fin 1
s₄₀ₗ266 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 267: 路径 (10, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ267 : Fin 2 → Fin 1
s₄₀ₗ267 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 268: 路径 (10, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ268 : Fin 1 → Fin 1
s₄₀ₗ268 = (λ { fzero → fzero })

--   叶 269: 路径 (10, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ269 : Fin 2 → Fin 1
s₄₀ₗ269 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 270: 路径 (10, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ270 : Fin 2 → Fin 1
s₄₀ₗ270 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 271: 路径 (10, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ271 : Fin 2 → Fin 1
s₄₀ₗ271 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 272: 路径 (10, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ272 : Fin 2 → Fin 1
s₄₀ₗ272 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 273: 路径 (10, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ273 : Fin 2 → Fin 1
s₄₀ₗ273 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 274: 路径 (10, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ274 : Fin 2 → Fin 1
s₄₀ₗ274 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 275: 路径 (10, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ275 : Fin 2 → Fin 1
s₄₀ₗ275 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 276: 路径 (10, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ276 : Fin 1 → Fin 1
s₄₀ₗ276 = (λ { fzero → fzero })

--   叶 277: 路径 (10, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ277 : Fin 2 → Fin 1
s₄₀ₗ277 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 278: 路径 (10, 5, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ278 : Fin 2 → Fin 1
s₄₀ₗ278 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 279: 路径 (10, 5, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ279 : Fin 2 → Fin 1
s₄₀ₗ279 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 280: 路径 (10, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ280 : Fin 2 → Fin 1
s₄₀ₗ280 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 281: 路径 (10, 5, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ281 : Fin 2 → Fin 1
s₄₀ₗ281 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 282: 路径 (10, 5, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ282 : Fin 2 → Fin 1
s₄₀ₗ282 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 283: 路径 (10, 5, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ283 : Fin 2 → Fin 1
s₄₀ₗ283 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 284: 路径 (10, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ284 : Fin 2 → Fin 1
s₄₀ₗ284 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 285: 路径 (10, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ285 : Fin 1 → Fin 1
s₄₀ₗ285 = (λ { fzero → fzero })

--   叶 286: 路径 (10, 5, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ286 : Fin 2 → Fin 1
s₄₀ₗ286 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 287: 路径 (10, 5, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ287 : Fin 2 → Fin 1
s₄₀ₗ287 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 288: 路径 (10, 5, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ288 : Fin 2 → Fin 1
s₄₀ₗ288 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 289: 路径 (10, 5, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ289 : Fin 2 → Fin 1
s₄₀ₗ289 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 290: 路径 (10, 5, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ290 : Fin 2 → Fin 1
s₄₀ₗ290 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 291: 路径 (10, 5, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ291 : Fin 2 → Fin 1
s₄₀ₗ291 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 292: 路径 (10, 5, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ292 : Fin 2 → Fin 1
s₄₀ₗ292 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 293: 路径 (10, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ293 : Fin 1 → Fin 1
s₄₀ₗ293 = (λ { fzero → fzero })

--   叶 294: 路径 (10, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ294 : Fin 2 → Fin 1
s₄₀ₗ294 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 295: 路径 (10, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ295 : Fin 2 → Fin 1
s₄₀ₗ295 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 296: 路径 (10, 6), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ296 : Fin 1 → Fin 3 → Trit
A₄₀ₗ296 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ296 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ296 c k) ⊗ (ω₄₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ296 fzero fzero = refl
orth₄₀ₗ296 fzero (fsuc fzero) = refl
hyp₄₀ₗ296 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ296 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ296 = line-bound≡ B₄₀ A₄₀ₗ296 9 refl

--   叶 297: 路径 (10, 7, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ297 : Fin 2 → Fin 1
s₄₀ₗ297 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 298: 路径 (10, 7, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ298 : Fin 2 → Fin 1
s₄₀ₗ298 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 299: 路径 (10, 7, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ299 : Fin 2 → Fin 1
s₄₀ₗ299 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 300: 路径 (10, 7, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ300 : Fin 2 → Fin 1
s₄₀ₗ300 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 301: 路径 (10, 7, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ301 : Fin 2 → Fin 1
s₄₀ₗ301 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 302: 路径 (10, 7, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ302 : Fin 2 → Fin 1
s₄₀ₗ302 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 303: 路径 (10, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ303 : Fin 2 → Fin 1
s₄₀ₗ303 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 304: 路径 (10, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ304 : Fin 1 → Fin 1
s₄₀ₗ304 = (λ { fzero → fzero })

--   叶 305: 路径 (10, 7, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ305 : Fin 2 → Fin 1
s₄₀ₗ305 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 306: 路径 (10, 7, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ306 : Fin 2 → Fin 1
s₄₀ₗ306 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 307: 路径 (10, 7, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ307 : Fin 2 → Fin 1
s₄₀ₗ307 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 308: 路径 (10, 7, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ308 : Fin 2 → Fin 1
s₄₀ₗ308 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 309: 路径 (10, 7, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ309 : Fin 2 → Fin 1
s₄₀ₗ309 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 310: 路径 (10, 7, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ310 : Fin 2 → Fin 1
s₄₀ₗ310 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 311: 路径 (10, 7, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ311 : Fin 2 → Fin 1
s₄₀ₗ311 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 312: 路径 (10, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ312 : Fin 1 → Fin 1
s₄₀ₗ312 = (λ { fzero → fzero })

--   叶 313: 路径 (10, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ313 : Fin 2 → Fin 1
s₄₀ₗ313 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 314: 路径 (10, 7, 5), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ314 : Fin 1 → Fin 3 → Trit
A₄₀ₗ314 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ314 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ314 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ314 fzero fzero = refl
orth₄₀ₗ314 fzero (fsuc fzero) = refl
hyp₄₀ₗ314 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ314 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ314 = line-bound≡ B₄₀ A₄₀ₗ314 9 refl

--   叶 315: 路径 (10, 7, 6), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ315 : Fin 1 → Fin 3 → Trit
A₄₀ₗ315 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ315 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ315 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ315 fzero fzero = refl
orth₄₀ₗ315 fzero (fsuc fzero) = refl
hyp₄₀ₗ315 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ315 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ315 = line-bound≡ B₄₀ A₄₀ₗ315 9 refl

--   叶 316: 路径 (10, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ316 : Fin 2 → Fin 1
s₄₀ₗ316 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 317: 路径 (10, 8), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ317 : Fin 1 → Fin 3 → Trit
A₄₀ₗ317 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ317 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ317 c k) ⊗ (ω₄₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ317 fzero fzero = refl
orth₄₀ₗ317 fzero (fsuc fzero) = refl
hyp₄₀ₗ317 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ317 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ317 = line-bound≡ B₄₀ A₄₀ₗ317 9 refl

--   叶 318: 路径 (10, 9, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ318 : Fin 2 → Fin 1
s₄₀ₗ318 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 319: 路径 (10, 9, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ319 : Fin 2 → Fin 1
s₄₀ₗ319 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 320: 路径 (10, 9, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ320 : Fin 2 → Fin 1
s₄₀ₗ320 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 321: 路径 (10, 9, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ321 : Fin 2 → Fin 1
s₄₀ₗ321 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 322: 路径 (10, 9, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ322 : Fin 2 → Fin 1
s₄₀ₗ322 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 323: 路径 (10, 9, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ323 : Fin 2 → Fin 1
s₄₀ₗ323 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 324: 路径 (10, 9, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ324 : Fin 2 → Fin 1
s₄₀ₗ324 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 325: 路径 (10, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ325 : Fin 1 → Fin 1
s₄₀ₗ325 = (λ { fzero → fzero })

--   叶 326: 路径 (10, 9, 4), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ326 : Fin 1 → Fin 3 → Trit
A₄₀ₗ326 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ326 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ326 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ326 fzero fzero = refl
orth₄₀ₗ326 fzero (fsuc fzero) = refl
hyp₄₀ₗ326 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ326 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ326 = line-bound≡ B₄₀ A₄₀ₗ326 9 refl

--   叶 327: 路径 (10, 9, 5, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ327 : Fin 2 → Fin 1
s₄₀ₗ327 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 328: 路径 (10, 9, 5, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ328 : Fin 2 → Fin 1
s₄₀ₗ328 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 329: 路径 (10, 9, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ329 : Fin 2 → Fin 1
s₄₀ₗ329 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 330: 路径 (10, 9, 5, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ330 : Fin 2 → Fin 1
s₄₀ₗ330 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 331: 路径 (10, 9, 5, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ331 : Fin 2 → Fin 1
s₄₀ₗ331 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 332: 路径 (10, 9, 5, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ332 : Fin 2 → Fin 1
s₄₀ₗ332 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 333: 路径 (10, 9, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ333 : Fin 2 → Fin 1
s₄₀ₗ333 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 334: 路径 (10, 9, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ334 : Fin 1 → Fin 1
s₄₀ₗ334 = (λ { fzero → fzero })

--   叶 335: 路径 (10, 9, 5, 4), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ335 : Fin 1 → Fin 3 → Trit
A₄₀ₗ335 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ335 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ335 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ335 fzero fzero = refl
orth₄₀ₗ335 fzero (fsuc fzero) = refl
hyp₄₀ₗ335 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ335 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ335 = line-bound≡ B₄₀ A₄₀ₗ335 9 refl

--   叶 336: 路径 (10, 9, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ336 : Fin 2 → Fin 1
s₄₀ₗ336 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 337: 路径 (10, 9, 6), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ337 : Fin 1 → Fin 3 → Trit
A₄₀ₗ337 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ337 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ337 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ337 fzero fzero = refl
orth₄₀ₗ337 fzero (fsuc fzero) = refl
hyp₄₀ₗ337 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ337 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ337 = line-bound≡ B₄₀ A₄₀ₗ337 9 refl

--   叶 338: 路径 (10, 9, 7, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ338 : Fin 2 → Fin 1
s₄₀ₗ338 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 339: 路径 (10, 9, 7, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ339 : Fin 2 → Fin 1
s₄₀ₗ339 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 340: 路径 (10, 9, 7, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ340 : Fin 2 → Fin 1
s₄₀ₗ340 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 341: 路径 (10, 9, 7, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ341 : Fin 2 → Fin 1
s₄₀ₗ341 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 342: 路径 (10, 9, 7, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ342 : Fin 2 → Fin 1
s₄₀ₗ342 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 343: 路径 (10, 9, 7, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ343 : Fin 2 → Fin 1
s₄₀ₗ343 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 344: 路径 (10, 9, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ344 : Fin 2 → Fin 1
s₄₀ₗ344 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 345: 路径 (10, 9, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ345 : Fin 1 → Fin 1
s₄₀ₗ345 = (λ { fzero → fzero })

--   叶 346: 路径 (10, 9, 7, 4), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ346 : Fin 1 → Fin 3 → Trit
A₄₀ₗ346 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ346 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ346 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ346 fzero fzero = refl
orth₄₀ₗ346 fzero (fsuc fzero) = refl
hyp₄₀ₗ346 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ346 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ346 = line-bound≡ B₄₀ A₄₀ₗ346 9 refl

--   叶 347: 路径 (10, 9, 7, 5), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ347 : Fin 1 → Fin 3 → Trit
A₄₀ₗ347 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ347 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ347 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ347 fzero fzero = refl
orth₄₀ₗ347 fzero (fsuc fzero) = refl
hyp₄₀ₗ347 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ347 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ347 = line-bound≡ B₄₀ A₄₀ₗ347 9 refl

--   叶 348: 路径 (10, 9, 7, 6), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ348 : Fin 1 → Fin 3 → Trit
A₄₀ₗ348 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ348 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ348 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ348 fzero fzero = refl
orth₄₀ₗ348 fzero (fsuc fzero) = refl
hyp₄₀ₗ348 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ348 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ348 = line-bound≡ B₄₀ A₄₀ₗ348 9 refl

--   叶 349: 路径 (10, 9, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ349 : Fin 2 → Fin 1
s₄₀ₗ349 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 350: 路径 (10, 9, 8), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ350 : Fin 1 → Fin 3 → Trit
A₄₀ₗ350 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ350 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ350 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ350 fzero fzero = refl
orth₄₀ₗ350 fzero (fsuc fzero) = refl
hyp₄₀ₗ350 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ350 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ350 = line-bound≡ B₄₀ A₄₀ₗ350 9 refl

--   叶 351: 路径 (10, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₀ₗ351 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₀ₚ9 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ351 fzero fzero = refl
orth₄₀ₗ351 fzero (fsuc fzero) = refl
orth₄₀ₗ351 (fsuc fzero) fzero = refl
orth₄₀ₗ351 (fsuc fzero) (fsuc fzero) = refl

--   叶 352: 路径 (10, 10), 选格 [0, 1], 平面, 块 10; 证书: 轨道 15（flatten, 9）
orth₄₀ₗ352 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₀ₚ10 c k) ⊗ (ω₄₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ352 fzero fzero = refl
orth₄₀ₗ352 fzero (fsuc fzero) = refl
orth₄₀ₗ352 (fsuc fzero) fzero = refl
orth₄₀ₗ352 (fsuc fzero) (fsuc fzero) = refl

--   叶 353: 路径 (11, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ353 : Fin 2 → Fin 1
s₄₀ₗ353 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 354: 路径 (11, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ354 : Fin 2 → Fin 1
s₄₀ₗ354 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 355: 路径 (11, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ355 : Fin 2 → Fin 1
s₄₀ₗ355 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 356: 路径 (11, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ356 : Fin 2 → Fin 1
s₄₀ₗ356 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 357: 路径 (11, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ357 : Fin 2 → Fin 1
s₄₀ₗ357 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 358: 路径 (11, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ358 : Fin 2 → Fin 1
s₄₀ₗ358 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 359: 路径 (11, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ359 : Fin 2 → Fin 1
s₄₀ₗ359 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 360: 路径 (11, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ360 : Fin 1 → Fin 1
s₄₀ₗ360 = (λ { fzero → fzero })

--   叶 361: 路径 (11, 4), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ361 : Fin 1 → Fin 3 → Trit
A₄₀ₗ361 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ361 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ361 c k) ⊗ (ω₄₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ361 fzero fzero = refl
orth₄₀ₗ361 fzero (fsuc fzero) = refl
hyp₄₀ₗ361 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ361 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ361 = line-bound≡ B₄₀ A₄₀ₗ361 9 refl

--   叶 362: 路径 (11, 5, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ362 : Fin 2 → Fin 1
s₄₀ₗ362 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 363: 路径 (11, 5, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ363 : Fin 2 → Fin 1
s₄₀ₗ363 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 364: 路径 (11, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ364 : Fin 2 → Fin 1
s₄₀ₗ364 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 365: 路径 (11, 5, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ365 : Fin 2 → Fin 1
s₄₀ₗ365 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 366: 路径 (11, 5, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ366 : Fin 2 → Fin 1
s₄₀ₗ366 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 367: 路径 (11, 5, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ367 : Fin 2 → Fin 1
s₄₀ₗ367 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 368: 路径 (11, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ368 : Fin 2 → Fin 1
s₄₀ₗ368 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 369: 路径 (11, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ369 : Fin 1 → Fin 1
s₄₀ₗ369 = (λ { fzero → fzero })

--   叶 370: 路径 (11, 5, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ370 : Fin 1 → Fin 3 → Trit
A₄₀ₗ370 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ370 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ370 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ370 fzero fzero = refl
orth₄₀ₗ370 fzero (fsuc fzero) = refl
hyp₄₀ₗ370 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ370 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ370 = line-bound≡ B₄₀ A₄₀ₗ370 9 refl

--   叶 371: 路径 (11, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ371 : Fin 2 → Fin 1
s₄₀ₗ371 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 372: 路径 (11, 6, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ372 : Fin 2 → Fin 1
s₄₀ₗ372 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 373: 路径 (11, 6, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ373 : Fin 2 → Fin 1
s₄₀ₗ373 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 374: 路径 (11, 6, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ374 : Fin 2 → Fin 1
s₄₀ₗ374 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 375: 路径 (11, 6, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ375 : Fin 2 → Fin 1
s₄₀ₗ375 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 376: 路径 (11, 6, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ376 : Fin 2 → Fin 1
s₄₀ₗ376 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 377: 路径 (11, 6, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ377 : Fin 2 → Fin 1
s₄₀ₗ377 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 378: 路径 (11, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ378 : Fin 2 → Fin 1
s₄₀ₗ378 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 379: 路径 (11, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ379 : Fin 1 → Fin 1
s₄₀ₗ379 = (λ { fzero → fzero })

--   叶 380: 路径 (11, 6, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ380 : Fin 1 → Fin 3 → Trit
A₄₀ₗ380 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ380 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ380 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ380 fzero fzero = refl
orth₄₀ₗ380 fzero (fsuc fzero) = refl
hyp₄₀ₗ380 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ380 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ380 = line-bound≡ B₄₀ A₄₀ₗ380 9 refl

--   叶 381: 路径 (11, 6, 5, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ381 : Fin 2 → Fin 1
s₄₀ₗ381 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 382: 路径 (11, 6, 5, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ382 : Fin 2 → Fin 1
s₄₀ₗ382 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 383: 路径 (11, 6, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ383 : Fin 2 → Fin 1
s₄₀ₗ383 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 384: 路径 (11, 6, 5, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ384 : Fin 2 → Fin 1
s₄₀ₗ384 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 385: 路径 (11, 6, 5, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ385 : Fin 2 → Fin 1
s₄₀ₗ385 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 386: 路径 (11, 6, 5, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ386 : Fin 2 → Fin 1
s₄₀ₗ386 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 387: 路径 (11, 6, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ387 : Fin 2 → Fin 1
s₄₀ₗ387 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 388: 路径 (11, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ388 : Fin 1 → Fin 1
s₄₀ₗ388 = (λ { fzero → fzero })

--   叶 389: 路径 (11, 6, 5, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ389 : Fin 1 → Fin 3 → Trit
A₄₀ₗ389 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ389 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ389 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ389 fzero fzero = refl
orth₄₀ₗ389 fzero (fsuc fzero) = refl
hyp₄₀ₗ389 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ389 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ389 = line-bound≡ B₄₀ A₄₀ₗ389 9 refl

--   叶 390: 路径 (11, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ390 : Fin 2 → Fin 1
s₄₀ₗ390 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 391: 路径 (11, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ391 : Fin 2 → Fin 1
s₄₀ₗ391 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 392: 路径 (11, 7, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ392 : Fin 2 → Fin 1
s₄₀ₗ392 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 393: 路径 (11, 7, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ393 : Fin 2 → Fin 1
s₄₀ₗ393 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 394: 路径 (11, 7, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ394 : Fin 2 → Fin 1
s₄₀ₗ394 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 395: 路径 (11, 7, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ395 : Fin 2 → Fin 1
s₄₀ₗ395 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 396: 路径 (11, 7, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ396 : Fin 2 → Fin 1
s₄₀ₗ396 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 397: 路径 (11, 7, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ397 : Fin 2 → Fin 1
s₄₀ₗ397 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 398: 路径 (11, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ398 : Fin 2 → Fin 1
s₄₀ₗ398 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 399: 路径 (11, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ399 : Fin 1 → Fin 1
s₄₀ₗ399 = (λ { fzero → fzero })

--   叶 400: 路径 (11, 7, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ400 : Fin 1 → Fin 3 → Trit
A₄₀ₗ400 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ400 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ400 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ400 fzero fzero = refl
orth₄₀ₗ400 fzero (fsuc fzero) = refl
hyp₄₀ₗ400 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ400 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ400 = line-bound≡ B₄₀ A₄₀ₗ400 9 refl

--   叶 401: 路径 (11, 7, 5), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ401 : Fin 1 → Fin 3 → Trit
A₄₀ₗ401 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ401 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ401 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ401 fzero fzero = refl
orth₄₀ₗ401 fzero (fsuc fzero) = refl
hyp₄₀ₗ401 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ401 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ401 = line-bound≡ B₄₀ A₄₀ₗ401 9 refl

--   叶 402: 路径 (11, 7, 6, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ402 : Fin 2 → Fin 1
s₄₀ₗ402 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 403: 路径 (11, 7, 6, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ403 : Fin 2 → Fin 1
s₄₀ₗ403 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 404: 路径 (11, 7, 6, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ404 : Fin 2 → Fin 1
s₄₀ₗ404 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 405: 路径 (11, 7, 6, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ405 : Fin 2 → Fin 1
s₄₀ₗ405 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 406: 路径 (11, 7, 6, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ406 : Fin 2 → Fin 1
s₄₀ₗ406 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 407: 路径 (11, 7, 6, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ407 : Fin 2 → Fin 1
s₄₀ₗ407 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 408: 路径 (11, 7, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ408 : Fin 2 → Fin 1
s₄₀ₗ408 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 409: 路径 (11, 7, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ409 : Fin 1 → Fin 1
s₄₀ₗ409 = (λ { fzero → fzero })

--   叶 410: 路径 (11, 7, 6, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ410 : Fin 1 → Fin 3 → Trit
A₄₀ₗ410 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ410 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ410 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ410 fzero fzero = refl
orth₄₀ₗ410 fzero (fsuc fzero) = refl
hyp₄₀ₗ410 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ410 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ410 = line-bound≡ B₄₀ A₄₀ₗ410 9 refl

--   叶 411: 路径 (11, 7, 6, 5), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ411 : Fin 1 → Fin 3 → Trit
A₄₀ₗ411 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ411 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ411 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ411 fzero fzero = refl
orth₄₀ₗ411 fzero (fsuc fzero) = refl
hyp₄₀ₗ411 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ411 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ411 = line-bound≡ B₄₀ A₄₀ₗ411 9 refl

--   叶 412: 路径 (11, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ412 : Fin 2 → Fin 1
s₄₀ₗ412 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 413: 路径 (11, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ413 : Fin 2 → Fin 1
s₄₀ₗ413 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 414: 路径 (11, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ414 : Fin 2 → Fin 1
s₄₀ₗ414 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 415: 路径 (11, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ415 : Fin 2 → Fin 1
s₄₀ₗ415 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 416: 路径 (11, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ416 : Fin 2 → Fin 1
s₄₀ₗ416 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 417: 路径 (11, 8, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ417 : Fin 2 → Fin 1
s₄₀ₗ417 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 418: 路径 (11, 8, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ418 : Fin 2 → Fin 1
s₄₀ₗ418 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 419: 路径 (11, 8, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ419 : Fin 2 → Fin 1
s₄₀ₗ419 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 420: 路径 (11, 8, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ420 : Fin 2 → Fin 1
s₄₀ₗ420 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 421: 路径 (11, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ421 : Fin 1 → Fin 1
s₄₀ₗ421 = (λ { fzero → fzero })

--   叶 422: 路径 (11, 8, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ422 : Fin 1 → Fin 3 → Trit
A₄₀ₗ422 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ422 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ422 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ422 fzero fzero = refl
orth₄₀ₗ422 fzero (fsuc fzero) = refl
hyp₄₀ₗ422 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ422 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ422 = line-bound≡ B₄₀ A₄₀ₗ422 9 refl

--   叶 423: 路径 (11, 8, 5, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ423 : Fin 2 → Fin 1
s₄₀ₗ423 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 424: 路径 (11, 8, 5, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ424 : Fin 2 → Fin 1
s₄₀ₗ424 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 425: 路径 (11, 8, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ425 : Fin 2 → Fin 1
s₄₀ₗ425 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 426: 路径 (11, 8, 5, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ426 : Fin 2 → Fin 1
s₄₀ₗ426 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 427: 路径 (11, 8, 5, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ427 : Fin 2 → Fin 1
s₄₀ₗ427 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 428: 路径 (11, 8, 5, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ428 : Fin 2 → Fin 1
s₄₀ₗ428 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 429: 路径 (11, 8, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ429 : Fin 2 → Fin 1
s₄₀ₗ429 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 430: 路径 (11, 8, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ430 : Fin 1 → Fin 1
s₄₀ₗ430 = (λ { fzero → fzero })

--   叶 431: 路径 (11, 8, 5, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ431 : Fin 1 → Fin 3 → Trit
A₄₀ₗ431 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ431 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ431 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ431 fzero fzero = refl
orth₄₀ₗ431 fzero (fsuc fzero) = refl
hyp₄₀ₗ431 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ431 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ431 = line-bound≡ B₄₀ A₄₀ₗ431 9 refl

--   叶 432: 路径 (11, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ432 : Fin 2 → Fin 1
s₄₀ₗ432 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 433: 路径 (11, 8, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ433 : Fin 1 → Fin 3 → Trit
A₄₀ₗ433 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ433 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ433 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ433 fzero fzero = refl
orth₄₀ₗ433 fzero (fsuc fzero) = refl
hyp₄₀ₗ433 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ433 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ433 = line-bound≡ B₄₀ A₄₀ₗ433 9 refl

--   叶 434: 路径 (11, 8, 7, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ434 : Fin 2 → Fin 1
s₄₀ₗ434 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 435: 路径 (11, 8, 7, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ435 : Fin 2 → Fin 1
s₄₀ₗ435 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 436: 路径 (11, 8, 7, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ436 : Fin 2 → Fin 1
s₄₀ₗ436 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 437: 路径 (11, 8, 7, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ437 : Fin 2 → Fin 1
s₄₀ₗ437 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 438: 路径 (11, 8, 7, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ438 : Fin 2 → Fin 1
s₄₀ₗ438 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 439: 路径 (11, 8, 7, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ439 : Fin 2 → Fin 1
s₄₀ₗ439 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 440: 路径 (11, 8, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ440 : Fin 2 → Fin 1
s₄₀ₗ440 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 441: 路径 (11, 8, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ441 : Fin 1 → Fin 1
s₄₀ₗ441 = (λ { fzero → fzero })

--   叶 442: 路径 (11, 8, 7, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ442 : Fin 1 → Fin 3 → Trit
A₄₀ₗ442 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ442 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ442 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ442 fzero fzero = refl
orth₄₀ₗ442 fzero (fsuc fzero) = refl
hyp₄₀ₗ442 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ442 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ442 = line-bound≡ B₄₀ A₄₀ₗ442 9 refl

--   叶 443: 路径 (11, 8, 7, 5), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ443 : Fin 1 → Fin 3 → Trit
A₄₀ₗ443 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ443 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ443 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ443 fzero fzero = refl
orth₄₀ₗ443 fzero (fsuc fzero) = refl
hyp₄₀ₗ443 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ443 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ443 = line-bound≡ B₄₀ A₄₀ₗ443 9 refl

--   叶 444: 路径 (11, 8, 7, 6), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ444 : Fin 1 → Fin 3 → Trit
A₄₀ₗ444 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ444 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ444 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ444 fzero fzero = refl
orth₄₀ₗ444 fzero (fsuc fzero) = refl
hyp₄₀ₗ444 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ444 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ444 = line-bound≡ B₄₀ A₄₀ₗ444 9 refl

--   叶 445: 路径 (11, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ445 : Fin 2 → Fin 1
s₄₀ₗ445 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 446: 路径 (11, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ446 : Fin 2 → Fin 1
s₄₀ₗ446 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 447: 路径 (11, 9), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ447 : Fin 1 → Fin 3 → Trit
A₄₀ₗ447 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ447 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ447 c k) ⊗ (ω₄₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ447 fzero fzero = refl
orth₄₀ₗ447 fzero (fsuc fzero) = refl
hyp₄₀ₗ447 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ447 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ447 = line-bound≡ B₄₀ A₄₀ₗ447 9 refl

--   叶 448: 路径 (11, 10, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ448 : Fin 2 → Fin 1
s₄₀ₗ448 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 449: 路径 (11, 10, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ449 : Fin 2 → Fin 1
s₄₀ₗ449 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 450: 路径 (11, 10, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ450 : Fin 2 → Fin 1
s₄₀ₗ450 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 451: 路径 (11, 10, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ451 : Fin 2 → Fin 1
s₄₀ₗ451 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 452: 路径 (11, 10, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ452 : Fin 2 → Fin 1
s₄₀ₗ452 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 453: 路径 (11, 10, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ453 : Fin 2 → Fin 1
s₄₀ₗ453 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 454: 路径 (11, 10, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ454 : Fin 2 → Fin 1
s₄₀ₗ454 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 455: 路径 (11, 10, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ455 : Fin 1 → Fin 1
s₄₀ₗ455 = (λ { fzero → fzero })

--   叶 456: 路径 (11, 10, 4), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ456 : Fin 1 → Fin 3 → Trit
A₄₀ₗ456 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ456 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ456 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ456 fzero fzero = refl
orth₄₀ₗ456 fzero (fsuc fzero) = refl
hyp₄₀ₗ456 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ456 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ456 = line-bound≡ B₄₀ A₄₀ₗ456 9 refl

--   叶 457: 路径 (11, 10, 5, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ457 : Fin 2 → Fin 1
s₄₀ₗ457 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 458: 路径 (11, 10, 5, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ458 : Fin 2 → Fin 1
s₄₀ₗ458 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 459: 路径 (11, 10, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ459 : Fin 2 → Fin 1
s₄₀ₗ459 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 460: 路径 (11, 10, 5, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ460 : Fin 2 → Fin 1
s₄₀ₗ460 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 461: 路径 (11, 10, 5, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ461 : Fin 2 → Fin 1
s₄₀ₗ461 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 462: 路径 (11, 10, 5, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ462 : Fin 2 → Fin 1
s₄₀ₗ462 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 463: 路径 (11, 10, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ463 : Fin 2 → Fin 1
s₄₀ₗ463 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 464: 路径 (11, 10, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ464 : Fin 1 → Fin 1
s₄₀ₗ464 = (λ { fzero → fzero })

--   叶 465: 路径 (11, 10, 5, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ465 : Fin 1 → Fin 3 → Trit
A₄₀ₗ465 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ465 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ465 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ465 fzero fzero = refl
orth₄₀ₗ465 fzero (fsuc fzero) = refl
hyp₄₀ₗ465 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ465 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ465 = line-bound≡ B₄₀ A₄₀ₗ465 9 refl

--   叶 466: 路径 (11, 10, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ466 : Fin 2 → Fin 1
s₄₀ₗ466 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 467: 路径 (11, 10, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ467 : Fin 1 → Fin 3 → Trit
A₄₀ₗ467 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ467 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ467 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ467 fzero fzero = refl
orth₄₀ₗ467 fzero (fsuc fzero) = refl
hyp₄₀ₗ467 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ467 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ467 = line-bound≡ B₄₀ A₄₀ₗ467 9 refl

--   叶 468: 路径 (11, 10, 7, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ468 : Fin 2 → Fin 1
s₄₀ₗ468 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 469: 路径 (11, 10, 7, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ469 : Fin 2 → Fin 1
s₄₀ₗ469 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 470: 路径 (11, 10, 7, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ470 : Fin 2 → Fin 1
s₄₀ₗ470 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 471: 路径 (11, 10, 7, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ471 : Fin 2 → Fin 1
s₄₀ₗ471 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 472: 路径 (11, 10, 7, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ472 : Fin 2 → Fin 1
s₄₀ₗ472 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 473: 路径 (11, 10, 7, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ473 : Fin 2 → Fin 1
s₄₀ₗ473 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 474: 路径 (11, 10, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ474 : Fin 2 → Fin 1
s₄₀ₗ474 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 475: 路径 (11, 10, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ475 : Fin 1 → Fin 1
s₄₀ₗ475 = (λ { fzero → fzero })

--   叶 476: 路径 (11, 10, 7, 4), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ476 : Fin 1 → Fin 3 → Trit
A₄₀ₗ476 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ476 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ476 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ476 fzero fzero = refl
orth₄₀ₗ476 fzero (fsuc fzero) = refl
hyp₄₀ₗ476 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ476 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ476 = line-bound≡ B₄₀ A₄₀ₗ476 9 refl

--   叶 477: 路径 (11, 10, 7, 5), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ477 : Fin 1 → Fin 3 → Trit
A₄₀ₗ477 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ477 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ477 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ477 fzero fzero = refl
orth₄₀ₗ477 fzero (fsuc fzero) = refl
hyp₄₀ₗ477 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ477 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ477 = line-bound≡ B₄₀ A₄₀ₗ477 9 refl

--   叶 478: 路径 (11, 10, 7, 6), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ478 : Fin 1 → Fin 3 → Trit
A₄₀ₗ478 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ478 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ478 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ478 fzero fzero = refl
orth₄₀ₗ478 fzero (fsuc fzero) = refl
hyp₄₀ₗ478 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ478 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ478 = line-bound≡ B₄₀ A₄₀ₗ478 9 refl

--   叶 479: 路径 (11, 10, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ479 : Fin 2 → Fin 1
s₄₀ₗ479 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 480: 路径 (11, 10, 8), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ480 : Fin 1 → Fin 3 → Trit
A₄₀ₗ480 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ480 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ480 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ480 fzero fzero = refl
orth₄₀ₗ480 fzero (fsuc fzero) = refl
hyp₄₀ₗ480 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ480 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ480 = line-bound≡ B₄₀ A₄₀ₗ480 9 refl

--   叶 481: 路径 (11, 10, 9), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ481 : Fin 1 → Fin 3 → Trit
A₄₀ₗ481 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ481 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ481 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ481 fzero fzero = refl
orth₄₀ₗ481 fzero (fsuc fzero) = refl
hyp₄₀ₗ481 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ481 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ481 = line-bound≡ B₄₀ A₄₀ₗ481 9 refl

--   叶 482: 路径 (11, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 15（flatten, 9）
orth₄₀ₗ482 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₀ₚ10 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ482 fzero fzero = refl
orth₄₀ₗ482 fzero (fsuc fzero) = refl
orth₄₀ₗ482 (fsuc fzero) fzero = refl
orth₄₀ₗ482 (fsuc fzero) (fsuc fzero) = refl

--   叶 483: 路径 (11, 11), 选格 [0, 1], 平面, 块 11; 证书: 轨道 15（flatten, 9）
orth₄₀ₗ483 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₀ₚ11 c k) ⊗ (ω₄₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ483 fzero fzero = refl
orth₄₀ₗ483 fzero (fsuc fzero) = refl
orth₄₀ₗ483 (fsuc fzero) fzero = refl
orth₄₀ₗ483 (fsuc fzero) (fsuc fzero) = refl

--   叶 484: 路径 (12, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ484 : Fin 2 → Fin 1
s₄₀ₗ484 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 485: 路径 (12, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ485 : Fin 2 → Fin 1
s₄₀ₗ485 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 486: 路径 (12, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ486 : Fin 2 → Fin 1
s₄₀ₗ486 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 487: 路径 (12, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ487 : Fin 2 → Fin 1
s₄₀ₗ487 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 488: 路径 (12, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ488 : Fin 2 → Fin 1
s₄₀ₗ488 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 489: 路径 (12, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ489 : Fin 2 → Fin 1
s₄₀ₗ489 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 490: 路径 (12, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ490 : Fin 2 → Fin 1
s₄₀ₗ490 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 491: 路径 (12, 3), 选格 [1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ491 : Fin 1 → Fin 1
s₄₀ₗ491 = (λ { fzero → fzero })

--   叶 492: 路径 (12, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ492 : Fin 2 → Fin 1
s₄₀ₗ492 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 493: 路径 (12, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ493 : Fin 2 → Fin 1
s₄₀ₗ493 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 494: 路径 (12, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ494 : Fin 2 → Fin 1
s₄₀ₗ494 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 495: 路径 (12, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ495 : Fin 2 → Fin 1
s₄₀ₗ495 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 496: 路径 (12, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ496 : Fin 2 → Fin 1
s₄₀ₗ496 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 497: 路径 (12, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ497 : Fin 2 → Fin 1
s₄₀ₗ497 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 498: 路径 (12, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ498 : Fin 2 → Fin 1
s₄₀ₗ498 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 499: 路径 (12, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ499 : Fin 1 → Fin 1
s₄₀ₗ499 = (λ { fzero → fzero })

--   叶 500: 路径 (12, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ500 : Fin 2 → Fin 1
s₄₀ₗ500 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 501: 路径 (12, 5), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ501 : Fin 1 → Fin 3 → Trit
A₄₀ₗ501 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ501 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ501 c k) ⊗ (ω₄₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ501 fzero fzero = refl
orth₄₀ₗ501 fzero (fsuc fzero) = refl
hyp₄₀ₗ501 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ501 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ501 = line-bound≡ B₄₀ A₄₀ₗ501 9 refl

--   叶 502: 路径 (12, 6, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ502 : Fin 2 → Fin 1
s₄₀ₗ502 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 503: 路径 (12, 6, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ503 : Fin 2 → Fin 1
s₄₀ₗ503 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 504: 路径 (12, 6, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ504 : Fin 2 → Fin 1
s₄₀ₗ504 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 505: 路径 (12, 6, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ505 : Fin 2 → Fin 1
s₄₀ₗ505 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 506: 路径 (12, 6, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ506 : Fin 2 → Fin 1
s₄₀ₗ506 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 507: 路径 (12, 6, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ507 : Fin 2 → Fin 1
s₄₀ₗ507 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 508: 路径 (12, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ508 : Fin 2 → Fin 1
s₄₀ₗ508 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 509: 路径 (12, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ509 : Fin 1 → Fin 1
s₄₀ₗ509 = (λ { fzero → fzero })

--   叶 510: 路径 (12, 6, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ510 : Fin 2 → Fin 1
s₄₀ₗ510 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 511: 路径 (12, 6, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ511 : Fin 2 → Fin 1
s₄₀ₗ511 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 512: 路径 (12, 6, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ512 : Fin 2 → Fin 1
s₄₀ₗ512 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 513: 路径 (12, 6, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ513 : Fin 2 → Fin 1
s₄₀ₗ513 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 514: 路径 (12, 6, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ514 : Fin 2 → Fin 1
s₄₀ₗ514 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 515: 路径 (12, 6, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ515 : Fin 2 → Fin 1
s₄₀ₗ515 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 516: 路径 (12, 6, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ516 : Fin 2 → Fin 1
s₄₀ₗ516 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 517: 路径 (12, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ517 : Fin 1 → Fin 1
s₄₀ₗ517 = (λ { fzero → fzero })

--   叶 518: 路径 (12, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ518 : Fin 2 → Fin 1
s₄₀ₗ518 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 519: 路径 (12, 6, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ519 : Fin 1 → Fin 3 → Trit
A₄₀ₗ519 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ519 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ519 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ519 fzero fzero = refl
orth₄₀ₗ519 fzero (fsuc fzero) = refl
hyp₄₀ₗ519 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ519 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ519 = line-bound≡ B₄₀ A₄₀ₗ519 9 refl

--   叶 520: 路径 (12, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ520 : Fin 2 → Fin 1
s₄₀ₗ520 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 521: 路径 (12, 7), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ521 : Fin 1 → Fin 3 → Trit
A₄₀ₗ521 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ521 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ521 c k) ⊗ (ω₄₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ521 fzero fzero = refl
orth₄₀ₗ521 fzero (fsuc fzero) = refl
hyp₄₀ₗ521 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ521 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ521 = line-bound≡ B₄₀ A₄₀ₗ521 9 refl

--   叶 522: 路径 (12, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ522 : Fin 2 → Fin 1
s₄₀ₗ522 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 523: 路径 (12, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ523 : Fin 2 → Fin 1
s₄₀ₗ523 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 524: 路径 (12, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ524 : Fin 2 → Fin 1
s₄₀ₗ524 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 525: 路径 (12, 8, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ525 : Fin 2 → Fin 1
s₄₀ₗ525 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 526: 路径 (12, 8, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ526 : Fin 2 → Fin 1
s₄₀ₗ526 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 527: 路径 (12, 8, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ527 : Fin 2 → Fin 1
s₄₀ₗ527 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 528: 路径 (12, 8, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ528 : Fin 2 → Fin 1
s₄₀ₗ528 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 529: 路径 (12, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ529 : Fin 1 → Fin 1
s₄₀ₗ529 = (λ { fzero → fzero })

--   叶 530: 路径 (12, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ530 : Fin 2 → Fin 1
s₄₀ₗ530 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 531: 路径 (12, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ531 : Fin 2 → Fin 1
s₄₀ₗ531 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 532: 路径 (12, 8, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ532 : Fin 2 → Fin 1
s₄₀ₗ532 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 533: 路径 (12, 8, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ533 : Fin 2 → Fin 1
s₄₀ₗ533 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 534: 路径 (12, 8, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ534 : Fin 2 → Fin 1
s₄₀ₗ534 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 535: 路径 (12, 8, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ535 : Fin 2 → Fin 1
s₄₀ₗ535 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 536: 路径 (12, 8, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ536 : Fin 2 → Fin 1
s₄₀ₗ536 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 537: 路径 (12, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ537 : Fin 1 → Fin 1
s₄₀ₗ537 = (λ { fzero → fzero })

--   叶 538: 路径 (12, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ538 : Fin 2 → Fin 1
s₄₀ₗ538 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 539: 路径 (12, 8, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ539 : Fin 1 → Fin 3 → Trit
A₄₀ₗ539 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ539 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ539 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ539 fzero fzero = refl
orth₄₀ₗ539 fzero (fsuc fzero) = refl
hyp₄₀ₗ539 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ539 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ539 = line-bound≡ B₄₀ A₄₀ₗ539 9 refl

--   叶 540: 路径 (12, 8, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ540 : Fin 1 → Fin 3 → Trit
A₄₀ₗ540 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ540 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ540 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ540 fzero fzero = refl
orth₄₀ₗ540 fzero (fsuc fzero) = refl
hyp₄₀ₗ540 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ540 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ540 = line-bound≡ B₄₀ A₄₀ₗ540 9 refl

--   叶 541: 路径 (12, 8, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ541 : Fin 1 → Fin 3 → Trit
A₄₀ₗ541 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ541 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ541 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ541 fzero fzero = refl
orth₄₀ₗ541 fzero (fsuc fzero) = refl
hyp₄₀ₗ541 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ541 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ541 = line-bound≡ B₄₀ A₄₀ₗ541 9 refl

--   叶 542: 路径 (12, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ542 : Fin 2 → Fin 1
s₄₀ₗ542 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 543: 路径 (12, 9, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ543 : Fin 2 → Fin 1
s₄₀ₗ543 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 544: 路径 (12, 9, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ544 : Fin 2 → Fin 1
s₄₀ₗ544 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 545: 路径 (12, 9, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ545 : Fin 2 → Fin 1
s₄₀ₗ545 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 546: 路径 (12, 9, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ546 : Fin 2 → Fin 1
s₄₀ₗ546 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 547: 路径 (12, 9, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ547 : Fin 2 → Fin 1
s₄₀ₗ547 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 548: 路径 (12, 9, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ548 : Fin 2 → Fin 1
s₄₀ₗ548 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 549: 路径 (12, 9, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ549 : Fin 2 → Fin 1
s₄₀ₗ549 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 550: 路径 (12, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ550 : Fin 1 → Fin 1
s₄₀ₗ550 = (λ { fzero → fzero })

--   叶 551: 路径 (12, 9, 4), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ551 : Fin 1 → Fin 3 → Trit
A₄₀ₗ551 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ551 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ551 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ551 fzero fzero = refl
orth₄₀ₗ551 fzero (fsuc fzero) = refl
hyp₄₀ₗ551 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ551 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ551 = line-bound≡ B₄₀ A₄₀ₗ551 9 refl

--   叶 552: 路径 (12, 9, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ552 : Fin 1 → Fin 3 → Trit
A₄₀ₗ552 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ552 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ552 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ552 fzero fzero = refl
orth₄₀ₗ552 fzero (fsuc fzero) = refl
hyp₄₀ₗ552 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ552 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ552 = line-bound≡ B₄₀ A₄₀ₗ552 9 refl

--   叶 553: 路径 (12, 9, 6, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ553 : Fin 2 → Fin 1
s₄₀ₗ553 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 554: 路径 (12, 9, 6, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ554 : Fin 2 → Fin 1
s₄₀ₗ554 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 555: 路径 (12, 9, 6, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ555 : Fin 2 → Fin 1
s₄₀ₗ555 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 556: 路径 (12, 9, 6, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ556 : Fin 2 → Fin 1
s₄₀ₗ556 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 557: 路径 (12, 9, 6, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ557 : Fin 2 → Fin 1
s₄₀ₗ557 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 558: 路径 (12, 9, 6, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ558 : Fin 2 → Fin 1
s₄₀ₗ558 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 559: 路径 (12, 9, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ559 : Fin 2 → Fin 1
s₄₀ₗ559 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 560: 路径 (12, 9, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ560 : Fin 1 → Fin 1
s₄₀ₗ560 = (λ { fzero → fzero })

--   叶 561: 路径 (12, 9, 6, 4), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ561 : Fin 1 → Fin 3 → Trit
A₄₀ₗ561 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ561 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ561 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ561 fzero fzero = refl
orth₄₀ₗ561 fzero (fsuc fzero) = refl
hyp₄₀ₗ561 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ561 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ561 = line-bound≡ B₄₀ A₄₀ₗ561 9 refl

--   叶 562: 路径 (12, 9, 6, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ562 : Fin 1 → Fin 3 → Trit
A₄₀ₗ562 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ562 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ562 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ562 fzero fzero = refl
orth₄₀ₗ562 fzero (fsuc fzero) = refl
hyp₄₀ₗ562 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ562 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ562 = line-bound≡ B₄₀ A₄₀ₗ562 9 refl

--   叶 563: 路径 (12, 9, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ563 : Fin 2 → Fin 1
s₄₀ₗ563 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 564: 路径 (12, 9, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ564 : Fin 1 → Fin 3 → Trit
A₄₀ₗ564 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ564 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ564 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ564 fzero fzero = refl
orth₄₀ₗ564 fzero (fsuc fzero) = refl
hyp₄₀ₗ564 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ564 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ564 = line-bound≡ B₄₀ A₄₀ₗ564 9 refl

--   叶 565: 路径 (12, 9, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ565 : Fin 2 → Fin 1
s₄₀ₗ565 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 566: 路径 (12, 9, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ566 : Fin 2 → Fin 1
s₄₀ₗ566 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 567: 路径 (12, 9, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ567 : Fin 2 → Fin 1
s₄₀ₗ567 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 568: 路径 (12, 9, 8, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ568 : Fin 2 → Fin 1
s₄₀ₗ568 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 569: 路径 (12, 9, 8, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ569 : Fin 2 → Fin 1
s₄₀ₗ569 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 570: 路径 (12, 9, 8, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ570 : Fin 2 → Fin 1
s₄₀ₗ570 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 571: 路径 (12, 9, 8, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ571 : Fin 2 → Fin 1
s₄₀ₗ571 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 572: 路径 (12, 9, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ572 : Fin 1 → Fin 1
s₄₀ₗ572 = (λ { fzero → fzero })

--   叶 573: 路径 (12, 9, 8, 4), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ573 : Fin 1 → Fin 3 → Trit
A₄₀ₗ573 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ573 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ573 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ573 fzero fzero = refl
orth₄₀ₗ573 fzero (fsuc fzero) = refl
hyp₄₀ₗ573 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ573 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ573 = line-bound≡ B₄₀ A₄₀ₗ573 9 refl

--   叶 574: 路径 (12, 9, 8, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ574 : Fin 1 → Fin 3 → Trit
A₄₀ₗ574 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ574 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ574 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ574 fzero fzero = refl
orth₄₀ₗ574 fzero (fsuc fzero) = refl
hyp₄₀ₗ574 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ574 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ574 = line-bound≡ B₄₀ A₄₀ₗ574 9 refl

--   叶 575: 路径 (12, 9, 8, 6), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ575 : Fin 1 → Fin 3 → Trit
A₄₀ₗ575 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ575 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ575 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ575 fzero fzero = refl
orth₄₀ₗ575 fzero (fsuc fzero) = refl
hyp₄₀ₗ575 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ575 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ575 = line-bound≡ B₄₀ A₄₀ₗ575 9 refl

--   叶 576: 路径 (12, 9, 8, 7), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ576 : Fin 1 → Fin 3 → Trit
A₄₀ₗ576 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ576 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ576 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ576 fzero fzero = refl
orth₄₀ₗ576 fzero (fsuc fzero) = refl
hyp₄₀ₗ576 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ576 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ576 = line-bound≡ B₄₀ A₄₀ₗ576 9 refl

--   叶 577: 路径 (12, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ577 : Fin 2 → Fin 1
s₄₀ₗ577 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 578: 路径 (12, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₀ₗ578 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₀ₚ9 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ578 fzero fzero = refl
orth₄₀ₗ578 fzero (fsuc fzero) = refl
orth₄₀ₗ578 (fsuc fzero) fzero = refl
orth₄₀ₗ578 (fsuc fzero) (fsuc fzero) = refl

--   叶 579: 路径 (12, 10, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ579 : Fin 2 → Fin 1
s₄₀ₗ579 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 580: 路径 (12, 10, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ580 : Fin 2 → Fin 1
s₄₀ₗ580 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 581: 路径 (12, 10, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ581 : Fin 2 → Fin 1
s₄₀ₗ581 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 582: 路径 (12, 10, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ582 : Fin 2 → Fin 1
s₄₀ₗ582 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 583: 路径 (12, 10, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ583 : Fin 2 → Fin 1
s₄₀ₗ583 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 584: 路径 (12, 10, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ584 : Fin 2 → Fin 1
s₄₀ₗ584 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 585: 路径 (12, 10, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ585 : Fin 2 → Fin 1
s₄₀ₗ585 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 586: 路径 (12, 10, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ586 : Fin 1 → Fin 1
s₄₀ₗ586 = (λ { fzero → fzero })

--   叶 587: 路径 (12, 10, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ587 : Fin 2 → Fin 1
s₄₀ₗ587 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 588: 路径 (12, 10, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ588 : Fin 2 → Fin 1
s₄₀ₗ588 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 589: 路径 (12, 10, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ589 : Fin 2 → Fin 1
s₄₀ₗ589 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 590: 路径 (12, 10, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ590 : Fin 2 → Fin 1
s₄₀ₗ590 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 591: 路径 (12, 10, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ591 : Fin 2 → Fin 1
s₄₀ₗ591 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 592: 路径 (12, 10, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ592 : Fin 2 → Fin 1
s₄₀ₗ592 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 593: 路径 (12, 10, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ593 : Fin 2 → Fin 1
s₄₀ₗ593 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 594: 路径 (12, 10, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ594 : Fin 1 → Fin 1
s₄₀ₗ594 = (λ { fzero → fzero })

--   叶 595: 路径 (12, 10, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ595 : Fin 2 → Fin 1
s₄₀ₗ595 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 596: 路径 (12, 10, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ596 : Fin 1 → Fin 3 → Trit
A₄₀ₗ596 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ596 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ596 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ596 fzero fzero = refl
orth₄₀ₗ596 fzero (fsuc fzero) = refl
hyp₄₀ₗ596 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ596 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ596 = line-bound≡ B₄₀ A₄₀ₗ596 9 refl

--   叶 597: 路径 (12, 10, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ597 : Fin 1 → Fin 3 → Trit
A₄₀ₗ597 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ597 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ597 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ597 fzero fzero = refl
orth₄₀ₗ597 fzero (fsuc fzero) = refl
hyp₄₀ₗ597 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ597 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ597 = line-bound≡ B₄₀ A₄₀ₗ597 9 refl

--   叶 598: 路径 (12, 10, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ598 : Fin 1 → Fin 3 → Trit
A₄₀ₗ598 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ598 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ598 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ598 fzero fzero = refl
orth₄₀ₗ598 fzero (fsuc fzero) = refl
hyp₄₀ₗ598 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ598 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ598 = line-bound≡ B₄₀ A₄₀ₗ598 9 refl

--   叶 599: 路径 (12, 10, 8), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ599 : Fin 1 → Fin 3 → Trit
A₄₀ₗ599 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ599 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ599 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ599 fzero fzero = refl
orth₄₀ₗ599 fzero (fsuc fzero) = refl
hyp₄₀ₗ599 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ599 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ599 = line-bound≡ B₄₀ A₄₀ₗ599 9 refl

--   叶 600: 路径 (12, 10, 9, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ600 : Fin 2 → Fin 1
s₄₀ₗ600 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 601: 路径 (12, 10, 9, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ601 : Fin 2 → Fin 1
s₄₀ₗ601 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 602: 路径 (12, 10, 9, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ602 : Fin 2 → Fin 1
s₄₀ₗ602 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 603: 路径 (12, 10, 9, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ603 : Fin 2 → Fin 1
s₄₀ₗ603 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 604: 路径 (12, 10, 9, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ604 : Fin 2 → Fin 1
s₄₀ₗ604 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 605: 路径 (12, 10, 9, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ605 : Fin 2 → Fin 1
s₄₀ₗ605 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 606: 路径 (12, 10, 9, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ606 : Fin 2 → Fin 1
s₄₀ₗ606 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 607: 路径 (12, 10, 9, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ607 : Fin 1 → Fin 1
s₄₀ₗ607 = (λ { fzero → fzero })

--   叶 608: 路径 (12, 10, 9, 4), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ608 : Fin 1 → Fin 3 → Trit
A₄₀ₗ608 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ608 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ608 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ608 fzero fzero = refl
orth₄₀ₗ608 fzero (fsuc fzero) = refl
hyp₄₀ₗ608 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ608 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ608 = line-bound≡ B₄₀ A₄₀ₗ608 9 refl

--   叶 609: 路径 (12, 10, 9, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ609 : Fin 1 → Fin 3 → Trit
A₄₀ₗ609 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ609 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ609 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ609 fzero fzero = refl
orth₄₀ₗ609 fzero (fsuc fzero) = refl
hyp₄₀ₗ609 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ609 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ609 = line-bound≡ B₄₀ A₄₀ₗ609 9 refl

--   叶 610: 路径 (12, 10, 9, 6), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ610 : Fin 1 → Fin 3 → Trit
A₄₀ₗ610 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ610 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ610 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ610 fzero fzero = refl
orth₄₀ₗ610 fzero (fsuc fzero) = refl
hyp₄₀ₗ610 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ610 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ610 = line-bound≡ B₄₀ A₄₀ₗ610 9 refl

--   叶 611: 路径 (12, 10, 9, 7), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ611 : Fin 1 → Fin 3 → Trit
A₄₀ₗ611 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ611 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ611 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ611 fzero fzero = refl
orth₄₀ₗ611 fzero (fsuc fzero) = refl
hyp₄₀ₗ611 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ611 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ611 = line-bound≡ B₄₀ A₄₀ₗ611 9 refl

--   叶 612: 路径 (12, 10, 9, 8), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ612 : Fin 1 → Fin 3 → Trit
A₄₀ₗ612 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ612 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ612 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ612 fzero fzero = refl
orth₄₀ₗ612 fzero (fsuc fzero) = refl
hyp₄₀ₗ612 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ612 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ612 = line-bound≡ B₄₀ A₄₀ₗ612 9 refl

--   叶 613: 路径 (12, 10, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₀ₗ613 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₀ₚ9 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ613 fzero fzero = refl
orth₄₀ₗ613 fzero (fsuc fzero) = refl
orth₄₀ₗ613 (fsuc fzero) fzero = refl
orth₄₀ₗ613 (fsuc fzero) (fsuc fzero) = refl

--   叶 614: 路径 (12, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 15（flatten, 9）
orth₄₀ₗ614 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₀ₚ10 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ614 fzero fzero = refl
orth₄₀ₗ614 fzero (fsuc fzero) = refl
orth₄₀ₗ614 (fsuc fzero) fzero = refl
orth₄₀ₗ614 (fsuc fzero) (fsuc fzero) = refl

--   叶 615: 路径 (12, 11, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ615 : Fin 2 → Fin 1
s₄₀ₗ615 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 616: 路径 (12, 11, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ616 : Fin 2 → Fin 1
s₄₀ₗ616 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 617: 路径 (12, 11, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ617 : Fin 2 → Fin 1
s₄₀ₗ617 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 618: 路径 (12, 11, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ618 : Fin 2 → Fin 1
s₄₀ₗ618 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 619: 路径 (12, 11, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ619 : Fin 2 → Fin 1
s₄₀ₗ619 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 620: 路径 (12, 11, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ620 : Fin 2 → Fin 1
s₄₀ₗ620 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 621: 路径 (12, 11, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ621 : Fin 2 → Fin 1
s₄₀ₗ621 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 622: 路径 (12, 11, 3), 选格 [2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ622 : Fin 1 → Fin 1
s₄₀ₗ622 = (λ { fzero → fzero })

--   叶 623: 路径 (12, 11, 4), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ623 : Fin 1 → Fin 3 → Trit
A₄₀ₗ623 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ623 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ623 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ623 fzero fzero = refl
orth₄₀ₗ623 fzero (fsuc fzero) = refl
hyp₄₀ₗ623 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ623 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ623 = line-bound≡ B₄₀ A₄₀ₗ623 9 refl

--   叶 624: 路径 (12, 11, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ624 : Fin 1 → Fin 3 → Trit
A₄₀ₗ624 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ624 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ624 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ624 fzero fzero = refl
orth₄₀ₗ624 fzero (fsuc fzero) = refl
hyp₄₀ₗ624 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ624 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ624 = line-bound≡ B₄₀ A₄₀ₗ624 9 refl

--   叶 625: 路径 (12, 11, 6, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ625 : Fin 2 → Fin 1
s₄₀ₗ625 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 626: 路径 (12, 11, 6, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ626 : Fin 2 → Fin 1
s₄₀ₗ626 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 627: 路径 (12, 11, 6, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ627 : Fin 2 → Fin 1
s₄₀ₗ627 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 628: 路径 (12, 11, 6, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ628 : Fin 2 → Fin 1
s₄₀ₗ628 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 629: 路径 (12, 11, 6, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ629 : Fin 2 → Fin 1
s₄₀ₗ629 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 630: 路径 (12, 11, 6, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ630 : Fin 2 → Fin 1
s₄₀ₗ630 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 631: 路径 (12, 11, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ631 : Fin 2 → Fin 1
s₄₀ₗ631 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 632: 路径 (12, 11, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ632 : Fin 1 → Fin 1
s₄₀ₗ632 = (λ { fzero → fzero })

--   叶 633: 路径 (12, 11, 6, 4), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ633 : Fin 1 → Fin 3 → Trit
A₄₀ₗ633 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ633 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ633 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ633 fzero fzero = refl
orth₄₀ₗ633 fzero (fsuc fzero) = refl
hyp₄₀ₗ633 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ633 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ633 = line-bound≡ B₄₀ A₄₀ₗ633 9 refl

--   叶 634: 路径 (12, 11, 6, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ634 : Fin 1 → Fin 3 → Trit
A₄₀ₗ634 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ634 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ634 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ634 fzero fzero = refl
orth₄₀ₗ634 fzero (fsuc fzero) = refl
hyp₄₀ₗ634 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ634 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ634 = line-bound≡ B₄₀ A₄₀ₗ634 9 refl

--   叶 635: 路径 (12, 11, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ635 : Fin 2 → Fin 1
s₄₀ₗ635 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 636: 路径 (12, 11, 7), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ636 : Fin 1 → Fin 3 → Trit
A₄₀ₗ636 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ636 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ636 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ636 fzero fzero = refl
orth₄₀ₗ636 fzero (fsuc fzero) = refl
hyp₄₀ₗ636 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ636 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ636 = line-bound≡ B₄₀ A₄₀ₗ636 9 refl

--   叶 637: 路径 (12, 11, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ637 : Fin 2 → Fin 1
s₄₀ₗ637 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 638: 路径 (12, 11, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ638 : Fin 2 → Fin 1
s₄₀ₗ638 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 639: 路径 (12, 11, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ639 : Fin 2 → Fin 1
s₄₀ₗ639 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 640: 路径 (12, 11, 8, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ640 : Fin 2 → Fin 1
s₄₀ₗ640 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 641: 路径 (12, 11, 8, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ641 : Fin 2 → Fin 1
s₄₀ₗ641 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 642: 路径 (12, 11, 8, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ642 : Fin 2 → Fin 1
s₄₀ₗ642 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 643: 路径 (12, 11, 8, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ643 : Fin 2 → Fin 1
s₄₀ₗ643 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 644: 路径 (12, 11, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ644 : Fin 1 → Fin 1
s₄₀ₗ644 = (λ { fzero → fzero })

--   叶 645: 路径 (12, 11, 8, 4), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ645 : Fin 1 → Fin 3 → Trit
A₄₀ₗ645 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ645 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ645 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ645 fzero fzero = refl
orth₄₀ₗ645 fzero (fsuc fzero) = refl
hyp₄₀ₗ645 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ645 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ645 = line-bound≡ B₄₀ A₄₀ₗ645 9 refl

--   叶 646: 路径 (12, 11, 8, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ646 : Fin 1 → Fin 3 → Trit
A₄₀ₗ646 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ646 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ646 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ646 fzero fzero = refl
orth₄₀ₗ646 fzero (fsuc fzero) = refl
hyp₄₀ₗ646 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ646 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ646 = line-bound≡ B₄₀ A₄₀ₗ646 9 refl

--   叶 647: 路径 (12, 11, 8, 6), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ647 : Fin 1 → Fin 3 → Trit
A₄₀ₗ647 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ647 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ647 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ647 fzero fzero = refl
orth₄₀ₗ647 fzero (fsuc fzero) = refl
hyp₄₀ₗ647 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ647 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ647 = line-bound≡ B₄₀ A₄₀ₗ647 9 refl

--   叶 648: 路径 (12, 11, 8, 7), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ648 : Fin 1 → Fin 3 → Trit
A₄₀ₗ648 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ648 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ648 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ648 fzero fzero = refl
orth₄₀ₗ648 fzero (fsuc fzero) = refl
hyp₄₀ₗ648 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ648 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ648 = line-bound≡ B₄₀ A₄₀ₗ648 9 refl

--   叶 649: 路径 (12, 11, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ649 : Fin 2 → Fin 1
s₄₀ₗ649 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 650: 路径 (12, 11, 9), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ650 : Fin 1 → Fin 3 → Trit
A₄₀ₗ650 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ650 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ650 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ650 fzero fzero = refl
orth₄₀ₗ650 fzero (fsuc fzero) = refl
hyp₄₀ₗ650 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ650 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ650 = line-bound≡ B₄₀ A₄₀ₗ650 9 refl

--   叶 651: 路径 (12, 11, 10, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ651 : Fin 2 → Fin 1
s₄₀ₗ651 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 652: 路径 (12, 11, 10, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ652 : Fin 2 → Fin 1
s₄₀ₗ652 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 653: 路径 (12, 11, 10, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ653 : Fin 2 → Fin 1
s₄₀ₗ653 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 654: 路径 (12, 11, 10, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ654 : Fin 2 → Fin 1
s₄₀ₗ654 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 655: 路径 (12, 11, 10, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ655 : Fin 2 → Fin 1
s₄₀ₗ655 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 656: 路径 (12, 11, 10, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ656 : Fin 2 → Fin 1
s₄₀ₗ656 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 657: 路径 (12, 11, 10, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₀ₗ657 : Fin 2 → Fin 1
s₄₀ₗ657 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 658: 路径 (12, 11, 10, 3), 选格 [3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0]
s₄₀ₗ658 : Fin 1 → Fin 1
s₄₀ₗ658 = (λ { fzero → fzero })

--   叶 659: 路径 (12, 11, 10, 4), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ659 : Fin 1 → Fin 3 → Trit
A₄₀ₗ659 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ659 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ659 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ659 fzero fzero = refl
orth₄₀ₗ659 fzero (fsuc fzero) = refl
hyp₄₀ₗ659 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ659 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ659 = line-bound≡ B₄₀ A₄₀ₗ659 9 refl

--   叶 660: 路径 (12, 11, 10, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ660 : Fin 1 → Fin 3 → Trit
A₄₀ₗ660 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ660 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ660 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ660 fzero fzero = refl
orth₄₀ₗ660 fzero (fsuc fzero) = refl
hyp₄₀ₗ660 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ660 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ660 = line-bound≡ B₄₀ A₄₀ₗ660 9 refl

--   叶 661: 路径 (12, 11, 10, 6), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ661 : Fin 1 → Fin 3 → Trit
A₄₀ₗ661 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ661 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ661 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ661 fzero fzero = refl
orth₄₀ₗ661 fzero (fsuc fzero) = refl
hyp₄₀ₗ661 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ661 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ661 = line-bound≡ B₄₀ A₄₀ₗ661 9 refl

--   叶 662: 路径 (12, 11, 10, 7), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ662 : Fin 1 → Fin 3 → Trit
A₄₀ₗ662 fzero = vec₃ T₂ T₂ T₁
orth₄₀ₗ662 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ662 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₀ₗ662 fzero fzero = refl
orth₄₀ₗ662 fzero (fsuc fzero) = refl
hyp₄₀ₗ662 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ662 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ662 = line-bound≡ B₄₀ A₄₀ₗ662 9 refl

--   叶 663: 路径 (12, 11, 10, 8), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ663 : Fin 1 → Fin 3 → Trit
A₄₀ₗ663 fzero = vec₃ T₁ T₁ T₁
orth₄₀ₗ663 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ663 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ663 fzero fzero = refl
orth₄₀ₗ663 fzero (fsuc fzero) = refl
hyp₄₀ₗ663 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ663 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ663 = line-bound≡ B₄₀ A₄₀ₗ663 9 refl

--   叶 664: 路径 (12, 11, 10, 9), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₀ₗ664 : Fin 1 → Fin 3 → Trit
A₄₀ₗ664 fzero = vec₃ T₁ T₁ T₀
orth₄₀ₗ664 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₀ₗ664 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₀ₗ664 fzero fzero = refl
orth₄₀ₗ664 fzero (fsuc fzero) = refl
hyp₄₀ₗ664 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₀ₗ664 c k) ⊗ (T₄₀ k y z))) r → 9 ≤ r
hyp₄₀ₗ664 = line-bound≡ B₄₀ A₄₀ₗ664 9 refl

--   叶 665: 路径 (12, 11, 10, 10), 选格 [2, 3], 平面, 块 10; 证书: 轨道 15（flatten, 9）
orth₄₀ₗ665 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₀ₚ10 c k) ⊗ (ω₄₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ665 fzero fzero = refl
orth₄₀ₗ665 fzero (fsuc fzero) = refl
orth₄₀ₗ665 (fsuc fzero) fzero = refl
orth₄₀ₗ665 (fsuc fzero) (fsuc fzero) = refl

--   叶 666: 路径 (12, 11, 11), 选格 [1, 2], 平面, 块 11; 证书: 轨道 15（flatten, 9）
orth₄₀ₗ666 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₀ₚ11 c k) ⊗ (ω₄₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ666 fzero fzero = refl
orth₄₀ₗ666 fzero (fsuc fzero) = refl
orth₄₀ₗ666 (fsuc fzero) fzero = refl
orth₄₀ₗ666 (fsuc fzero) (fsuc fzero) = refl

--   叶 667: 路径 (12, 12), 选格 [0, 1], 平面, 块 12; 证书: 轨道 15（flatten, 9）
orth₄₀ₗ667 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₀ₚ12 c k) ⊗ (ω₄₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₀ₗ667 fzero fzero = refl
orth₄₀ₗ667 fzero (fsuc fzero) = refl
orth₄₀ₗ667 (fsuc fzero) fzero = refl
orth₄₀ₗ667 (fsuc fzero) (fsuc fzero) = refl

-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）
tree₄₀ : BT 13 11 3 ω₄₀ (Pos 3) (Out 3) T₄₀ zero ε 13
tree₄₀ = node (s≤s (s≤s z≤n))
  (λ {
    fzero h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
      )
  ; (fsuc fzero) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc fzero)) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ4 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ3 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc fzero))) h → (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ7 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ15 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ13 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ11 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ9 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ8 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ33 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ32 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ31 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ27 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ26 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ24 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ23 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ22 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ20 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ18 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ17 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ70 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ69 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ68 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ67 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ65 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ64 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ63 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ62 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ59 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ58 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ56 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ55 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ54 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ53 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ52 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ51 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ50 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ47 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ46 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ45 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ43 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ42 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ41 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ40 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ38 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ37 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₀ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ108 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ107 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₀ₗ106 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ106 9 hyp₄₀ₗ106 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ104 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ103 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ101 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ100 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ99 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ98 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ97 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ96 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ93 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ92 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ91 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ90 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ89 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₀ₗ88 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ88 9 hyp₄₀ₗ88 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ87 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ86 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ85 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ83 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ82 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ81 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ78 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ77 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ75 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ74 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ73 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ72 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ71 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ165 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ164 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₀ₗ163 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ163 9 hyp₄₀ₗ163 ≤-refl
          , leaf 1 2 A₄₀ₗ162 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ162 9 hyp₄₀ₗ162 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ161 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ160 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ159 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ158 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ157 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ156 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ155 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ154 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ153 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ152 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ151 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ150 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ149 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ148 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ147 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ146 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ145 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₀ₗ144 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ144 9 hyp₄₀ₗ144 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ143 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ142 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ141 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ140 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ139 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ138 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ137 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ136 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ134 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ133 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ132 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ131 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ130 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ129 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ128 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ127 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ126 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ125 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ124 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ122 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ121 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ120 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ119 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ118 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ116 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ115 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ114 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ113 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ112 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ111 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ110 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₀ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ260 9 hyp₄₀ₚ9 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ259 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ258 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ257 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ257 9 hyp₄₀ₗ257 ≤-refl
             , leaf 1 2 A₄₀ₗ256 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ256 9 hyp₄₀ₗ256 ≤-refl
             , leaf 1 2 A₄₀ₗ255 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ255 9 hyp₄₀ₗ255 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ254 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ253 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ252 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ251 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ250 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ249 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ248 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ247 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ246 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ246 9 hyp₄₀ₗ246 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ245 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ244 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ244 9 hyp₄₀ₗ244 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ243 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ242 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ241 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ240 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ239 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ238 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ237 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ236 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ235 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ235 9 hyp₄₀ₗ235 ≤-refl
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ234 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ233 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ232 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ231 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ230 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ229 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ228 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ227 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ226 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ225 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ224 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ224 9 hyp₄₀ₗ224 ≤-refl
             , leaf 1 2 A₄₀ₗ223 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ223 9 hyp₄₀ₗ223 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ222 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ221 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ220 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ219 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ218 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ217 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ216 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ215 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ214 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ214 9 hyp₄₀ₗ214 ≤-refl
          , leaf 1 2 A₄₀ₗ213 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ213 9 hyp₄₀ₗ213 ≤-refl
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ212 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ211 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ210 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ209 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ208 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ207 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ206 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ205 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ204 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ203 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ202 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ202 9 hyp₄₀ₗ202 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ201 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ200 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ199 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ198 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ197 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ196 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ195 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ194 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ193 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ193 9 hyp₄₀ₗ193 ≤-refl
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ192 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ191 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ190 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ189 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ188 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ186 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ185 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ184 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₀ₗ183 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ183 9 hyp₄₀ₗ183 ≤-refl
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ182 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ181 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ180 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ179 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ178 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ177 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ176 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ175 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₀ₗ174 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ174 9 hyp₄₀ₗ174 ≤-refl
       , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ173 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ172 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ171 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ170 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ169 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ168 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ167 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ166 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₀ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ352 9 hyp₄₀ₚ10 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₀ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ351 9 hyp₄₀ₚ9 ≤-refl
          , leaf 1 2 A₄₀ₗ350 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ350 9 hyp₄₀ₗ350 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ349 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ348 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ348 9 hyp₄₀ₗ348 ≤-refl
             , leaf 1 2 A₄₀ₗ347 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ347 9 hyp₄₀ₗ347 ≤-refl
             , leaf 1 2 A₄₀ₗ346 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ346 9 hyp₄₀ₗ346 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ345 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ344 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ343 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ342 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ341 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ340 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ339 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ338 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ337 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ337 9 hyp₄₀ₗ337 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ336 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ335 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ335 9 hyp₄₀ₗ335 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ334 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ333 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ332 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ331 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ330 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ329 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ328 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ327 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ326 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ326 9 hyp₄₀ₗ326 ≤-refl
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ325 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ324 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ323 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ322 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ321 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ320 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ319 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ318 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₀ₗ317 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ317 9 hyp₄₀ₗ317 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ316 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₀ₗ315 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ315 9 hyp₄₀ₗ315 ≤-refl
          , leaf 1 2 A₄₀ₗ314 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ314 9 hyp₄₀ₗ314 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ313 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ312 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ311 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ310 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ309 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ308 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ307 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ306 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ305 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ304 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ303 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ302 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ301 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ300 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ299 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ298 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ297 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₀ₗ296 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ296 9 hyp₄₀ₗ296 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ295 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ294 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ293 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ292 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ291 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ290 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ289 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ288 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ287 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ286 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ285 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ284 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ283 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ282 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ281 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ280 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ279 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ278 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ277 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ276 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ275 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ274 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ273 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ272 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ271 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ270 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ269 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ268 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ267 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ266 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ265 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ264 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ263 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ262 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ261 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₀ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ483 9 hyp₄₀ₚ11 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₀ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ482 9 hyp₄₀ₚ10 ≤-refl
          , leaf 1 2 A₄₀ₗ481 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ481 9 hyp₄₀ₗ481 ≤-refl
          , leaf 1 2 A₄₀ₗ480 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ480 9 hyp₄₀ₗ480 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ479 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ478 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ478 9 hyp₄₀ₗ478 ≤-refl
             , leaf 1 2 A₄₀ₗ477 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ477 9 hyp₄₀ₗ477 ≤-refl
             , leaf 1 2 A₄₀ₗ476 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ476 9 hyp₄₀ₗ476 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ475 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ474 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ473 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ472 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ471 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ470 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ469 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ468 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ467 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ467 9 hyp₄₀ₗ467 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ466 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ465 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ465 9 hyp₄₀ₗ465 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ464 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ463 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ462 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ461 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ460 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ459 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ458 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ457 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ456 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ456 9 hyp₄₀ₗ456 ≤-refl
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ455 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ454 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ453 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ452 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ451 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ450 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ449 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ448 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₀ₗ447 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ447 9 hyp₄₀ₗ447 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ446 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ445 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ444 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ444 9 hyp₄₀ₗ444 ≤-refl
             , leaf 1 2 A₄₀ₗ443 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ443 9 hyp₄₀ₗ443 ≤-refl
             , leaf 1 2 A₄₀ₗ442 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ442 9 hyp₄₀ₗ442 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ441 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ440 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ439 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ438 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ437 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ436 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ435 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ434 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ433 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ433 9 hyp₄₀ₗ433 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ432 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ431 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ431 9 hyp₄₀ₗ431 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ430 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ429 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ428 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ427 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ426 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ425 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ424 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ423 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ422 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ422 9 hyp₄₀ₗ422 ≤-refl
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ421 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ420 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ419 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ418 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ417 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ416 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ415 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ414 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ413 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ412 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ411 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ411 9 hyp₄₀ₗ411 ≤-refl
             , leaf 1 2 A₄₀ₗ410 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ410 9 hyp₄₀ₗ410 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ409 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ408 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ407 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ406 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ405 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ404 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ403 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ402 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ401 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ401 9 hyp₄₀ₗ401 ≤-refl
          , leaf 1 2 A₄₀ₗ400 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ400 9 hyp₄₀ₗ400 ≤-refl
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ399 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ398 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ397 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ396 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ395 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ394 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ393 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ392 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ391 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ390 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ389 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ389 9 hyp₄₀ₗ389 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ388 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ387 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ386 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ385 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ384 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ383 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ382 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ381 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ380 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ380 9 hyp₄₀ₗ380 ≤-refl
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ379 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ378 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ377 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ376 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ375 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ374 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ373 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ372 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ371 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₀ₗ370 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ370 9 hyp₄₀ₗ370 ≤-refl
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ369 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ368 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ367 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ366 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ365 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ364 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ363 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ362 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₀ₗ361 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ361 9 hyp₄₀ₗ361 ≤-refl
       , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ360 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ359 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ358 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ357 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ356 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ355 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ354 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ353 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₀ₚ12 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ667 9 hyp₄₀ₚ12 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₀ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ666 9 hyp₄₀ₚ11 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₄₀ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ665 9 hyp₄₀ₚ10 ≤-refl
             , leaf 1 2 A₄₀ₗ664 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ664 9 hyp₄₀ₗ664 ≤-refl
             , leaf 1 2 A₄₀ₗ663 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ663 9 hyp₄₀ₗ663 ≤-refl
             , leaf 1 2 A₄₀ₗ662 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ662 9 hyp₄₀ₗ662 ≤-refl
             , leaf 1 2 A₄₀ₗ661 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ661 9 hyp₄₀ₗ661 ≤-refl
             , leaf 1 2 A₄₀ₗ660 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ660 9 hyp₄₀ₗ660 ≤-refl
             , leaf 1 2 A₄₀ₗ659 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ659 9 hyp₄₀ₗ659 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ658 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ657 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ656 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ655 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ654 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ653 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ652 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ651 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ650 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ650 9 hyp₄₀ₗ650 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ649 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ648 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ648 9 hyp₄₀ₗ648 ≤-refl
             , leaf 1 2 A₄₀ₗ647 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ647 9 hyp₄₀ₗ647 ≤-refl
             , leaf 1 2 A₄₀ₗ646 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ646 9 hyp₄₀ₗ646 ≤-refl
             , leaf 1 2 A₄₀ₗ645 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ645 9 hyp₄₀ₗ645 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ644 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ643 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ642 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ641 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ640 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ639 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ638 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ637 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ636 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ636 9 hyp₄₀ₗ636 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ635 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ634 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ634 9 hyp₄₀ₗ634 ≤-refl
             , leaf 1 2 A₄₀ₗ633 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ633 9 hyp₄₀ₗ633 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ632 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ631 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ630 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ629 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ628 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ627 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ626 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ625 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ624 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ624 9 hyp₄₀ₗ624 ≤-refl
          , leaf 1 2 A₄₀ₗ623 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ623 9 hyp₄₀ₗ623 ≤-refl
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ622 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ621 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ620 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ619 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ618 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ617 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ616 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ615 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₀ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ614 9 hyp₄₀ₚ10 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₄₀ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ613 9 hyp₄₀ₚ9 ≤-refl
             , leaf 1 2 A₄₀ₗ612 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ612 9 hyp₄₀ₗ612 ≤-refl
             , leaf 1 2 A₄₀ₗ611 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ611 9 hyp₄₀ₗ611 ≤-refl
             , leaf 1 2 A₄₀ₗ610 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ610 9 hyp₄₀ₗ610 ≤-refl
             , leaf 1 2 A₄₀ₗ609 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ609 9 hyp₄₀ₗ609 ≤-refl
             , leaf 1 2 A₄₀ₗ608 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ608 9 hyp₄₀ₗ608 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ607 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ606 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ605 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ604 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ603 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ602 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ601 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ600 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ599 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ599 9 hyp₄₀ₗ599 ≤-refl
          , leaf 1 2 A₄₀ₗ598 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ598 9 hyp₄₀ₗ598 ≤-refl
          , leaf 1 2 A₄₀ₗ597 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ597 9 hyp₄₀ₗ597 ≤-refl
          , leaf 1 2 A₄₀ₗ596 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ596 9 hyp₄₀ₗ596 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ595 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ594 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ593 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ592 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ591 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ590 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ589 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ588 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ587 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ586 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ585 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ584 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ583 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ582 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ581 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ580 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ579 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₀ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ578 9 hyp₄₀ₚ9 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ577 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ576 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ576 9 hyp₄₀ₗ576 ≤-refl
             , leaf 1 2 A₄₀ₗ575 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ575 9 hyp₄₀ₗ575 ≤-refl
             , leaf 1 2 A₄₀ₗ574 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ574 9 hyp₄₀ₗ574 ≤-refl
             , leaf 1 2 A₄₀ₗ573 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ573 9 hyp₄₀ₗ573 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ572 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ571 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ570 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ569 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ568 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ567 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ566 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ565 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ564 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ564 9 hyp₄₀ₗ564 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ563 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₀ₗ562 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₀ₗ562 9 hyp₄₀ₗ562 ≤-refl
             , leaf 1 2 A₄₀ₗ561 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ561 9 hyp₄₀ₗ561 ≤-refl
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ560 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ559 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ558 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ557 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ556 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ555 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ554 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ553 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₀ₗ552 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ552 9 hyp₄₀ₗ552 ≤-refl
          , leaf 1 2 A₄₀ₗ551 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ551 9 hyp₄₀ₗ551 ≤-refl
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ550 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ549 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ548 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ547 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ546 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ545 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ544 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ543 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ542 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₀ₗ541 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ541 9 hyp₄₀ₗ541 ≤-refl
          , leaf 1 2 A₄₀ₗ540 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ540 9 hyp₄₀ₗ540 ≤-refl
          , leaf 1 2 A₄₀ₗ539 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ539 9 hyp₄₀ₗ539 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ538 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ537 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ536 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ535 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ534 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ533 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ532 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ531 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ530 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ529 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ528 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ527 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ526 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ525 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ524 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ523 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ522 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₀ₗ521 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ521 9 hyp₄₀ₗ521 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ520 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₀ₗ519 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₀ₗ519 9 hyp₄₀ₗ519 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ518 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ517 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ516 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ515 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ514 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ513 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ512 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ511 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ510 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ509 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ508 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ507 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ506 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ505 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ504 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ503 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ502 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₀ₗ501 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₀ₗ501 9 hyp₄₀ₗ501 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ500 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ499 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ498 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ497 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ496 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ495 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ494 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ493 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ492 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₀ₗ491 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ490 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ489 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ488 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ487 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ486 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ485 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₀ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₀ₗ484 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  })

-- ★★ 轨道 40 上的张量至少 11 项
V₄₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₀) r → 11 ≤ r
V₄₀-bound r ρ = bt-sound ω₄₀ (Pos 3) (Out 3) T₄₀ fzero cov₄₀ tree₄₀ r (rank-ix B₄₀ ρ)
