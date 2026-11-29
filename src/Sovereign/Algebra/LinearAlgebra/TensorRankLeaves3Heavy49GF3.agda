{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy49GF3
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 49, 界 11）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: 346 片叶子（直线 27、平面 319）、200 个内部节点、13 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 1 个）;
--   树里有叶子只选路径的一部分（一般 mask）; mask 的格数分布 {1: 120, 2: 226}; 7 个块用共用的正交性表, 其余逐片写。
--   目标平面: 轨道 7（flatten, 9）; 轨道 10（flatten, 9）; 轨道 12（flatten, 9）; 轨道 14（backtracking, 10）; 轨道 15（flatten, 9）。
--   模块的组织: 346 片叶子, 不超过 1000, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V₄₉-bound 都在这里。
--   理由是编译的峰值内存: 叶子少的条目一个模块就够了, 峰值不大（读数见 PROVEN §三十九）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V₄₉-bound: 轨道 49 上的张量至少 11 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（3530 行）, 不打算手读; 要读的话从 V₄₉-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy49GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₀; V₁₀-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₂; V₁₂-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₅; V₁₅-bound)

--------------------------------------------------------------------------------
-- §1 轨道 49: 000010000; 000002100; 002000010, 界 11
--------------------------------------------------------------------------------

B₄₉ : Fin 3 → Mat₃
B₄₉ fzero i j = (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))
B₄₉ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₄₉ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

T₄₉ : Fin 3 → Pos 3 → Out 3 → Trit
T₄₉ = ix B₄₉

-- 十三条候选限制到 V 上的泛函
ω₄₉ : Fin 13 → Fin 3 → Trit
ω₄₉ fzero = vec₃ T₀ T₀ T₂
ω₄₉ (fsuc fzero) = vec₃ T₁ T₀ T₀
ω₄₉ (fsuc (fsuc fzero)) = vec₃ T₁ T₀ T₂
ω₄₉ (fsuc (fsuc (fsuc fzero))) = vec₃ T₁ T₀ T₁
ω₄₉ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₀ T₂ T₀
ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₀ T₂ T₂
ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₀ T₂ T₁
ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₁ T₂ T₀
ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₁ T₂ T₂
ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₁ T₂ T₁
ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₂ T₂ T₀
ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₂ T₂ T₂
ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₂ T₂ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₄₉ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₄₉ i k))))
go₄₉ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₄₉ T₀ T₀ T₁ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₂ (ω₄₉ fzero) refl refl refl k))
go₄₉ T₀ T₀ T₂ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₁ (ω₄₉ fzero) refl refl refl k))
go₄₉ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₂ (ω₄₉ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₄₉ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₂ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₄₉ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₂ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₄₉ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₁ (ω₄₉ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₄₉ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₁ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₄₉ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₁ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₄₉ T₁ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₁ (ω₄₉ (fsuc fzero)) refl refl refl k))
go₄₉ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₁ (ω₄₉ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₄₉ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₁ (ω₄₉ (fsuc (fsuc fzero))) refl refl refl k))
go₄₉ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₂ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₄₉ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₂ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₄₉ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₂ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₄₉ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₁ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₄₉ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₁ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₄₉ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₁ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₄₉ T₂ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₂ (ω₄₉ (fsuc fzero)) refl refl refl k))
go₄₉ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₂ (ω₄₉ (fsuc (fsuc fzero))) refl refl refl k))
go₄₉ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₂ (ω₄₉ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₄₉ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₂ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₄₉ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₂ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₄₉ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₂ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₄₉ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₁ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₄₉ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₁ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₄₉ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₁ (ω₄₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))

cov₄₉ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₄₉ i k))))
cov₄₉ a (k , hk) = go₄₉ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100001010, q_t = 000000000, s_r = 002022200（无转置）
L₄₉ₚ0 : Mat₃
L₄₉ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₉ₚ0 : Mat₃
R₄₉ₚ0 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₄₉ₚ0 : Mat₃
L̂₄₉ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₉ₚ0 : Mat₃
R̂₄₉ₚ0 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₉ₚ0 : Fin 2 → Mat₃
C₄₉ₚ0 k = (mm₃ L₄₉ₚ0 (mm₃ (B₇ k) R₄₉ₚ0))
A₄₉ₚ0 : Fin 2 → Fin 3 → Trit
A₄₉ₚ0 fzero = vec₃ T₁ T₁ T₀
A₄₉ₚ0 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₉ₚ0 : ∀ k i j → sumFin (λ l → (A₄₉ₚ0 k l) ⊗ (B₄₉ l i j)) ≡ (C₄₉ₚ0 k i j)
eqA₄₉ₚ0 fzero fzero fzero = refl
eqA₄₉ₚ0 fzero fzero (fsuc fzero) = refl
eqA₄₉ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ0 fzero (fsuc fzero) fzero = refl
eqA₄₉ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ0 (fsuc fzero) fzero fzero = refl
eqA₄₉ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₉ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₉ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₄₉ₚ0 (C₄₉ₚ0 k)) R̂₄₉ₚ0) i j ≡ (B₇ k i j)
eqB₄₉ₚ0 fzero fzero fzero = refl
eqB₄₉ₚ0 fzero fzero (fsuc fzero) = refl
eqB₄₉ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ0 fzero (fsuc fzero) fzero = refl
eqB₄₉ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ0 (fsuc fzero) fzero fzero = refl
eqB₄₉ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₉ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₉ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₉ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₚ0 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₚ0 {r} ρ = V₇-bound r (transport-mat C₄₉ₚ0 L̂₄₉ₚ0 R̂₄₉ₚ0 B₇ eqB₄₉ₚ0 (to-basis C₄₉ₚ0 (leaf-coef B₄₉ A₄₉ₚ0 C₄₉ₚ0 eqA₄₉ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 100 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₉ₚ0 : Fin 1 → Fin 13
Sel₄₉ₚ0 fzero = fzero
o₄₉ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₉ₚ0 q ≡ i)) → sumFin (λ k → (A₄₉ₚ0 c k) ⊗ (ω₄₉ i k)) ≡ T₀
o₄₉ₚ0 fzero .(Sel₄₉ₚ0 fzero) (fzero , refl) = refl
o₄₉ₚ0 (fsuc fzero) .(Sel₄₉ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₉ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₉ₚ0 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₉ (Pos 3) (Out 3) T₄₉ (suc j) p b
lf₄₉ₚ0 pos pos-inj s pick h =
  leaf′ A₄₉ₚ0 pos pos-inj (λ q → Sel₄₉ₚ0 (s q)) pick (λ c q → o₄₉ₚ0 c (Sel₄₉ₚ0 (s q)) (s q , refl)) 9 hyp₄₉ₚ0 h

--   块 1: 目标轨道 10（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 020200002（无转置）
L₄₉ₚ1 : Mat₃
L₄₉ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₉ₚ1 : Mat₃
R₄₉ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₉ₚ1 : Mat₃
L̂₄₉ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₉ₚ1 : Mat₃
R̂₄₉ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₉ₚ1 : Fin 2 → Mat₃
C₄₉ₚ1 k = (mm₃ L₄₉ₚ1 (mm₃ (B₁₀ k) R₄₉ₚ1))
A₄₉ₚ1 : Fin 2 → Fin 3 → Trit
A₄₉ₚ1 fzero = vec₃ T₀ T₀ T₂
A₄₉ₚ1 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₄₉ₚ1 : ∀ k i j → sumFin (λ l → (A₄₉ₚ1 k l) ⊗ (B₄₉ l i j)) ≡ (C₄₉ₚ1 k i j)
eqA₄₉ₚ1 fzero fzero fzero = refl
eqA₄₉ₚ1 fzero fzero (fsuc fzero) = refl
eqA₄₉ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ1 fzero (fsuc fzero) fzero = refl
eqA₄₉ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ1 (fsuc fzero) fzero fzero = refl
eqA₄₉ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₉ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₉ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₄₉ₚ1 (C₄₉ₚ1 k)) R̂₄₉ₚ1) i j ≡ (B₁₀ k i j)
eqB₄₉ₚ1 fzero fzero fzero = refl
eqB₄₉ₚ1 fzero fzero (fsuc fzero) = refl
eqB₄₉ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ1 fzero (fsuc fzero) fzero = refl
eqB₄₉ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ1 (fsuc fzero) fzero fzero = refl
eqB₄₉ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₉ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₉ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₉ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₚ1 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₚ1 {r} ρ = V₁₀-bound r (transport-mat C₄₉ₚ1 L̂₄₉ₚ1 R̂₄₉ₚ1 B₁₀ eqB₄₉ₚ1 (to-basis C₄₉ₚ1 (leaf-coef B₄₉ A₄₉ₚ1 C₄₉ₚ1 eqA₄₉ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 50 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₉ₚ1 : Fin 1 → Fin 13
Sel₄₉ₚ1 fzero = (fsuc fzero)
o₄₉ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₉ₚ1 q ≡ i)) → sumFin (λ k → (A₄₉ₚ1 c k) ⊗ (ω₄₉ i k)) ≡ T₀
o₄₉ₚ1 fzero .(Sel₄₉ₚ1 fzero) (fzero , refl) = refl
o₄₉ₚ1 (fsuc fzero) .(Sel₄₉ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₉ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₉ₚ1 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₉ (Pos 3) (Out 3) T₄₉ (suc j) p b
lf₄₉ₚ1 pos pos-inj s pick h =
  leaf′ A₄₉ₚ1 pos pos-inj (λ q → Sel₄₉ₚ1 (s q)) pick (λ c q → o₄₉ₚ1 c (Sel₄₉ₚ1 (s q)) (s q , refl)) 9 hyp₄₉ₚ1 h

--   块 2: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100011001, q_t = 000000000, s_r = 200020102（无转置）
L₄₉ₚ2 : Mat₃
L₄₉ₚ2 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₉ₚ2 : Mat₃
R₄₉ₚ2 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₉ₚ2 : Mat₃
L̂₄₉ₚ2 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₉ₚ2 : Mat₃
R̂₄₉ₚ2 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₉ₚ2 : Fin 2 → Mat₃
C₄₉ₚ2 k = (mm₃ L₄₉ₚ2 (mm₃ (B₁₄ k) R₄₉ₚ2))
A₄₉ₚ2 : Fin 2 → Fin 3 → Trit
A₄₉ₚ2 fzero = vec₃ T₂ T₀ T₂
A₄₉ₚ2 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₄₉ₚ2 : ∀ k i j → sumFin (λ l → (A₄₉ₚ2 k l) ⊗ (B₄₉ l i j)) ≡ (C₄₉ₚ2 k i j)
eqA₄₉ₚ2 fzero fzero fzero = refl
eqA₄₉ₚ2 fzero fzero (fsuc fzero) = refl
eqA₄₉ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ2 fzero (fsuc fzero) fzero = refl
eqA₄₉ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ2 (fsuc fzero) fzero fzero = refl
eqA₄₉ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₉ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₉ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₄₉ₚ2 (C₄₉ₚ2 k)) R̂₄₉ₚ2) i j ≡ (B₁₄ k i j)
eqB₄₉ₚ2 fzero fzero fzero = refl
eqB₄₉ₚ2 fzero fzero (fsuc fzero) = refl
eqB₄₉ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ2 fzero (fsuc fzero) fzero = refl
eqB₄₉ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ2 (fsuc fzero) fzero fzero = refl
eqB₄₉ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₉ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₉ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₉ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₚ2 c k) ⊗ (T₄₉ k y z))) r → 10 ≤ r
hyp₄₉ₚ2 {r} ρ = V₁₄-bound r (transport-mat C₄₉ₚ2 L̂₄₉ₚ2 R̂₄₉ₚ2 B₁₄ eqB₄₉ₚ2 (to-basis C₄₉ₚ2 (leaf-coef B₄₉ A₄₉ₚ2 C₄₉ₚ2 eqA₄₉ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 50 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₉ₚ2 : Fin 1 → Fin 13
Sel₄₉ₚ2 fzero = (fsuc (fsuc fzero))
o₄₉ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₉ₚ2 q ≡ i)) → sumFin (λ k → (A₄₉ₚ2 c k) ⊗ (ω₄₉ i k)) ≡ T₀
o₄₉ₚ2 fzero .(Sel₄₉ₚ2 fzero) (fzero , refl) = refl
o₄₉ₚ2 (fsuc fzero) .(Sel₄₉ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₉ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₉ₚ2 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₄₉ (Pos 3) (Out 3) T₄₉ (suc j) p b
lf₄₉ₚ2 pos pos-inj s pick h =
  leaf′ A₄₉ₚ2 pos pos-inj (λ q → Sel₄₉ₚ2 (s q)) pick (λ c q → o₄₉ₚ2 c (Sel₄₉ₚ2 (s q)) (s q , refl)) 10 hyp₄₉ₚ2 h

--   块 3: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100021001, q_t = 000000000, s_r = 100020202（无转置）
L₄₉ₚ3 : Mat₃
L₄₉ₚ3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₉ₚ3 : Mat₃
R₄₉ₚ3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₉ₚ3 : Mat₃
L̂₄₉ₚ3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₉ₚ3 : Mat₃
R̂₄₉ₚ3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₉ₚ3 : Fin 2 → Mat₃
C₄₉ₚ3 k = (mm₃ L₄₉ₚ3 (mm₃ (B₁₄ k) R₄₉ₚ3))
A₄₉ₚ3 : Fin 2 → Fin 3 → Trit
A₄₉ₚ3 fzero = vec₃ T₁ T₀ T₂
A₄₉ₚ3 (fsuc fzero) = vec₃ T₀ T₁ T₀
eqA₄₉ₚ3 : ∀ k i j → sumFin (λ l → (A₄₉ₚ3 k l) ⊗ (B₄₉ l i j)) ≡ (C₄₉ₚ3 k i j)
eqA₄₉ₚ3 fzero fzero fzero = refl
eqA₄₉ₚ3 fzero fzero (fsuc fzero) = refl
eqA₄₉ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ3 fzero (fsuc fzero) fzero = refl
eqA₄₉ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ3 (fsuc fzero) fzero fzero = refl
eqA₄₉ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₉ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₉ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₄₉ₚ3 (C₄₉ₚ3 k)) R̂₄₉ₚ3) i j ≡ (B₁₄ k i j)
eqB₄₉ₚ3 fzero fzero fzero = refl
eqB₄₉ₚ3 fzero fzero (fsuc fzero) = refl
eqB₄₉ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ3 fzero (fsuc fzero) fzero = refl
eqB₄₉ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ3 (fsuc fzero) fzero fzero = refl
eqB₄₉ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₉ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₉ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₉ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₚ3 c k) ⊗ (T₄₉ k y z))) r → 10 ≤ r
hyp₄₉ₚ3 {r} ρ = V₁₄-bound r (transport-mat C₄₉ₚ3 L̂₄₉ₚ3 R̂₄₉ₚ3 B₁₄ eqB₄₉ₚ3 (to-basis C₄₉ₚ3 (leaf-coef B₄₉ A₄₉ₚ3 C₄₉ₚ3 eqA₄₉ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 50 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₉ₚ3 : Fin 1 → Fin 13
Sel₄₉ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₄₉ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₉ₚ3 q ≡ i)) → sumFin (λ k → (A₄₉ₚ3 c k) ⊗ (ω₄₉ i k)) ≡ T₀
o₄₉ₚ3 fzero .(Sel₄₉ₚ3 fzero) (fzero , refl) = refl
o₄₉ₚ3 (fsuc fzero) .(Sel₄₉ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₉ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₉ₚ3 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₄₉ (Pos 3) (Out 3) T₄₉ (suc j) p b
lf₄₉ₚ3 pos pos-inj s pick h =
  leaf′ A₄₉ₚ3 pos pos-inj (λ q → Sel₄₉ₚ3 (s q)) pick (λ c q → o₄₉ₚ3 c (Sel₄₉ₚ3 (s q)) (s q , refl)) 10 hyp₄₉ₚ3 h

--   块 4: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100001010, q_t = 100000000, s_r = 002022200（有转置）
L₄₉ₚ4 : Mat₃
L₄₉ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₉ₚ4 : Mat₃
R₄₉ₚ4 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₄₉ₚ4 : Mat₃
L̂₄₉ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₉ₚ4 : Mat₃
R̂₄₉ₚ4 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₉ₚ4 : Fin 2 → Mat₃
C₄₉ₚ4 k = (tr₃ (mm₃ L₄₉ₚ4 (mm₃ (B₇ k) R₄₉ₚ4)))
A₄₉ₚ4 : Fin 2 → Fin 3 → Trit
A₄₉ₚ4 fzero = vec₃ T₁ T₀ T₂
A₄₉ₚ4 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₉ₚ4 : ∀ k i j → sumFin (λ l → (A₄₉ₚ4 k l) ⊗ (B₄₉ l i j)) ≡ (C₄₉ₚ4 k i j)
eqA₄₉ₚ4 fzero fzero fzero = refl
eqA₄₉ₚ4 fzero fzero (fsuc fzero) = refl
eqA₄₉ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ4 fzero (fsuc fzero) fzero = refl
eqA₄₉ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ4 (fsuc fzero) fzero fzero = refl
eqA₄₉ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₉ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₉ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₄₉ₚ4 (tr₃ (C₄₉ₚ4 k))) R̂₄₉ₚ4) i j ≡ (B₇ k i j)
eqB₄₉ₚ4 fzero fzero fzero = refl
eqB₄₉ₚ4 fzero fzero (fsuc fzero) = refl
eqB₄₉ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ4 fzero (fsuc fzero) fzero = refl
eqB₄₉ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ4 (fsuc fzero) fzero fzero = refl
eqB₄₉ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₉ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₉ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₉ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₚ4 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₚ4 {r} ρ = V₇-bound r (transport-matᵀ C₄₉ₚ4 L̂₄₉ₚ4 R̂₄₉ₚ4 B₇ eqB₄₉ₚ4 (to-basis C₄₉ₚ4 (leaf-coef B₄₉ A₄₉ₚ4 C₄₉ₚ4 eqA₄₉ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 25 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₉ₚ4 : Fin 1 → Fin 13
Sel₄₉ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₄₉ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₉ₚ4 q ≡ i)) → sumFin (λ k → (A₄₉ₚ4 c k) ⊗ (ω₄₉ i k)) ≡ T₀
o₄₉ₚ4 fzero .(Sel₄₉ₚ4 fzero) (fzero , refl) = refl
o₄₉ₚ4 (fsuc fzero) .(Sel₄₉ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₉ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₉ₚ4 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₉ (Pos 3) (Out 3) T₄₉ (suc j) p b
lf₄₉ₚ4 pos pos-inj s pick h =
  leaf′ A₄₉ₚ4 pos pos-inj (λ q → Sel₄₉ₚ4 (s q)) pick (λ c q → o₄₉ₚ4 c (Sel₄₉ₚ4 (s q)) (s q , refl)) 9 hyp₄₉ₚ4 h

--   块 5: 目标轨道 12（flatten, 界 9）, 见证 q_l = 001210010, q_t = 000000000, s_r = 220002200（无转置）
L₄₉ₚ5 : Mat₃
L₄₉ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₄₉ₚ5 : Mat₃
R₄₉ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₉ₚ5 : Mat₃
L̂₄₉ₚ5 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₉ₚ5 : Mat₃
R̂₄₉ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₉ₚ5 : Fin 2 → Mat₃
C₄₉ₚ5 k = (mm₃ L₄₉ₚ5 (mm₃ (B₁₂ k) R₄₉ₚ5))
A₄₉ₚ5 : Fin 2 → Fin 3 → Trit
A₄₉ₚ5 fzero = vec₃ T₀ T₁ T₂
A₄₉ₚ5 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₉ₚ5 : ∀ k i j → sumFin (λ l → (A₄₉ₚ5 k l) ⊗ (B₄₉ l i j)) ≡ (C₄₉ₚ5 k i j)
eqA₄₉ₚ5 fzero fzero fzero = refl
eqA₄₉ₚ5 fzero fzero (fsuc fzero) = refl
eqA₄₉ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ5 fzero (fsuc fzero) fzero = refl
eqA₄₉ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ5 (fsuc fzero) fzero fzero = refl
eqA₄₉ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₉ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₉ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₄₉ₚ5 (C₄₉ₚ5 k)) R̂₄₉ₚ5) i j ≡ (B₁₂ k i j)
eqB₄₉ₚ5 fzero fzero fzero = refl
eqB₄₉ₚ5 fzero fzero (fsuc fzero) = refl
eqB₄₉ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ5 fzero (fsuc fzero) fzero = refl
eqB₄₉ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ5 (fsuc fzero) fzero fzero = refl
eqB₄₉ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₉ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₉ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₉ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₚ5 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₚ5 {r} ρ = V₁₂-bound r (transport-mat C₄₉ₚ5 L̂₄₉ₚ5 R̂₄₉ₚ5 B₁₂ eqB₄₉ₚ5 (to-basis C₄₉ₚ5 (leaf-coef B₄₉ A₄₉ₚ5 C₄₉ₚ5 eqA₄₉ₚ5 ρ)))


--   块 6: 目标轨道 12（flatten, 界 9）, 见证 q_l = 001110010, q_t = 000000000, s_r = 120002200（无转置）
L₄₉ₚ6 : Mat₃
L₄₉ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₄₉ₚ6 : Mat₃
R₄₉ₚ6 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₉ₚ6 : Mat₃
L̂₄₉ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₉ₚ6 : Mat₃
R̂₄₉ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₉ₚ6 : Fin 2 → Mat₃
C₄₉ₚ6 k = (mm₃ L₄₉ₚ6 (mm₃ (B₁₂ k) R₄₉ₚ6))
A₄₉ₚ6 : Fin 2 → Fin 3 → Trit
A₄₉ₚ6 fzero = vec₃ T₀ T₁ T₁
A₄₉ₚ6 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₉ₚ6 : ∀ k i j → sumFin (λ l → (A₄₉ₚ6 k l) ⊗ (B₄₉ l i j)) ≡ (C₄₉ₚ6 k i j)
eqA₄₉ₚ6 fzero fzero fzero = refl
eqA₄₉ₚ6 fzero fzero (fsuc fzero) = refl
eqA₄₉ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ6 fzero (fsuc fzero) fzero = refl
eqA₄₉ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ6 (fsuc fzero) fzero fzero = refl
eqA₄₉ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₉ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₉ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₄₉ₚ6 (C₄₉ₚ6 k)) R̂₄₉ₚ6) i j ≡ (B₁₂ k i j)
eqB₄₉ₚ6 fzero fzero fzero = refl
eqB₄₉ₚ6 fzero fzero (fsuc fzero) = refl
eqB₄₉ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ6 fzero (fsuc fzero) fzero = refl
eqB₄₉ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ6 (fsuc fzero) fzero fzero = refl
eqB₄₉ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₉ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₉ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₉ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₚ6 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₚ6 {r} ρ = V₁₂-bound r (transport-mat C₄₉ₚ6 L̂₄₉ₚ6 R̂₄₉ₚ6 B₁₂ eqB₄₉ₚ6 (to-basis C₄₉ₚ6 (leaf-coef B₄₉ A₄₉ₚ6 C₄₉ₚ6 eqA₄₉ₚ6 ρ)))


--   块 7: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010001201, q_t = 000000000, s_r = 011100020（无转置）
L₄₉ₚ7 : Mat₃
L₄₉ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₉ₚ7 : Mat₃
R₄₉ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₉ₚ7 : Mat₃
L̂₄₉ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₄₉ₚ7 : Mat₃
R̂₄₉ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₄₉ₚ7 : Fin 2 → Mat₃
C₄₉ₚ7 k = (mm₃ L₄₉ₚ7 (mm₃ (B₁₄ k) R₄₉ₚ7))
A₄₉ₚ7 : Fin 2 → Fin 3 → Trit
A₄₉ₚ7 fzero = vec₃ T₁ T₁ T₀
A₄₉ₚ7 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₄₉ₚ7 : ∀ k i j → sumFin (λ l → (A₄₉ₚ7 k l) ⊗ (B₄₉ l i j)) ≡ (C₄₉ₚ7 k i j)
eqA₄₉ₚ7 fzero fzero fzero = refl
eqA₄₉ₚ7 fzero fzero (fsuc fzero) = refl
eqA₄₉ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ7 fzero (fsuc fzero) fzero = refl
eqA₄₉ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ7 (fsuc fzero) fzero fzero = refl
eqA₄₉ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₉ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₉ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₄₉ₚ7 (C₄₉ₚ7 k)) R̂₄₉ₚ7) i j ≡ (B₁₄ k i j)
eqB₄₉ₚ7 fzero fzero fzero = refl
eqB₄₉ₚ7 fzero fzero (fsuc fzero) = refl
eqB₄₉ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ7 fzero (fsuc fzero) fzero = refl
eqB₄₉ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ7 (fsuc fzero) fzero fzero = refl
eqB₄₉ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₉ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₉ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₉ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₚ7 c k) ⊗ (T₄₉ k y z))) r → 10 ≤ r
hyp₄₉ₚ7 {r} ρ = V₁₄-bound r (transport-mat C₄₉ₚ7 L̂₄₉ₚ7 R̂₄₉ₚ7 B₁₄ eqB₄₉ₚ7 (to-basis C₄₉ₚ7 (leaf-coef B₄₉ A₄₉ₚ7 C₄₉ₚ7 eqA₄₉ₚ7 ρ)))

--   这一块的叶子用到的候选编号（升序）[7], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₉ₚ7 : Fin 1 → Fin 13
Sel₄₉ₚ7 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
o₄₉ₚ7 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₉ₚ7 q ≡ i)) → sumFin (λ k → (A₄₉ₚ7 c k) ⊗ (ω₄₉ i k)) ≡ T₀
o₄₉ₚ7 fzero .(Sel₄₉ₚ7 fzero) (fzero , refl) = refl
o₄₉ₚ7 (fsuc fzero) .(Sel₄₉ₚ7 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₉ₚ7 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₉ₚ7 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₄₉ (Pos 3) (Out 3) T₄₉ (suc j) p b
lf₄₉ₚ7 pos pos-inj s pick h =
  leaf′ A₄₉ₚ7 pos pos-inj (λ q → Sel₄₉ₚ7 (s q)) pick (λ c q → o₄₉ₚ7 c (Sel₄₉ₚ7 (s q)) (s q , refl)) 10 hyp₄₉ₚ7 h

--   块 8: 目标轨道 15（flatten, 界 9）, 见证 q_l = 211011001, q_t = 000000000, s_r = 200110022（无转置）
L₄₉ₚ8 : Mat₃
L₄₉ₚ8 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₉ₚ8 : Mat₃
R₄₉ₚ8 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₉ₚ8 : Mat₃
L̂₄₉ₚ8 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₉ₚ8 : Mat₃
R̂₄₉ₚ8 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₉ₚ8 : Fin 2 → Mat₃
C₄₉ₚ8 k = (mm₃ L₄₉ₚ8 (mm₃ (B₁₅ k) R₄₉ₚ8))
A₄₉ₚ8 : Fin 2 → Fin 3 → Trit
A₄₉ₚ8 fzero = vec₃ T₁ T₀ T₁
A₄₉ₚ8 (fsuc fzero) = vec₃ T₀ T₂ T₁
eqA₄₉ₚ8 : ∀ k i j → sumFin (λ l → (A₄₉ₚ8 k l) ⊗ (B₄₉ l i j)) ≡ (C₄₉ₚ8 k i j)
eqA₄₉ₚ8 fzero fzero fzero = refl
eqA₄₉ₚ8 fzero fzero (fsuc fzero) = refl
eqA₄₉ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ8 fzero (fsuc fzero) fzero = refl
eqA₄₉ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ8 (fsuc fzero) fzero fzero = refl
eqA₄₉ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₉ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₉ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₄₉ₚ8 (C₄₉ₚ8 k)) R̂₄₉ₚ8) i j ≡ (B₁₅ k i j)
eqB₄₉ₚ8 fzero fzero fzero = refl
eqB₄₉ₚ8 fzero fzero (fsuc fzero) = refl
eqB₄₉ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ8 fzero (fsuc fzero) fzero = refl
eqB₄₉ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ8 (fsuc fzero) fzero fzero = refl
eqB₄₉ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₉ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₉ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₉ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₚ8 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₚ8 {r} ρ = V₁₅-bound r (transport-mat C₄₉ₚ8 L̂₄₉ₚ8 R̂₄₉ₚ8 B₁₅ eqB₄₉ₚ8 (to-basis C₄₉ₚ8 (leaf-coef B₄₉ A₄₉ₚ8 C₄₉ₚ8 eqA₄₉ₚ8 ρ)))

--   这一块的叶子用到的候选编号（升序）[8], 叶子 8 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₉ₚ8 : Fin 1 → Fin 13
Sel₄₉ₚ8 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
o₄₉ₚ8 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₉ₚ8 q ≡ i)) → sumFin (λ k → (A₄₉ₚ8 c k) ⊗ (ω₄₉ i k)) ≡ T₀
o₄₉ₚ8 fzero .(Sel₄₉ₚ8 fzero) (fzero , refl) = refl
o₄₉ₚ8 (fsuc fzero) .(Sel₄₉ₚ8 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₉ₚ8 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₉ₚ8 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₉ (Pos 3) (Out 3) T₄₉ (suc j) p b
lf₄₉ₚ8 pos pos-inj s pick h =
  leaf′ A₄₉ₚ8 pos pos-inj (λ q → Sel₄₉ₚ8 (s q)) pick (λ c q → o₄₉ₚ8 c (Sel₄₉ₚ8 (s q)) (s q , refl)) 9 hyp₄₉ₚ8 h

--   块 9: 目标轨道 15（flatten, 界 9）, 见证 q_l = 221021001, q_t = 000000000, s_r = 100210022（无转置）
L₄₉ₚ9 : Mat₃
L₄₉ₚ9 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₉ₚ9 : Mat₃
R₄₉ₚ9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₉ₚ9 : Mat₃
L̂₄₉ₚ9 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₉ₚ9 : Mat₃
R̂₄₉ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₉ₚ9 : Fin 2 → Mat₃
C₄₉ₚ9 k = (mm₃ L₄₉ₚ9 (mm₃ (B₁₅ k) R₄₉ₚ9))
A₄₉ₚ9 : Fin 2 → Fin 3 → Trit
A₄₉ₚ9 fzero = vec₃ T₂ T₀ T₁
A₄₉ₚ9 (fsuc fzero) = vec₃ T₀ T₁ T₁
eqA₄₉ₚ9 : ∀ k i j → sumFin (λ l → (A₄₉ₚ9 k l) ⊗ (B₄₉ l i j)) ≡ (C₄₉ₚ9 k i j)
eqA₄₉ₚ9 fzero fzero fzero = refl
eqA₄₉ₚ9 fzero fzero (fsuc fzero) = refl
eqA₄₉ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ9 fzero (fsuc fzero) fzero = refl
eqA₄₉ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ9 (fsuc fzero) fzero fzero = refl
eqA₄₉ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₉ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₉ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₄₉ₚ9 (C₄₉ₚ9 k)) R̂₄₉ₚ9) i j ≡ (B₁₅ k i j)
eqB₄₉ₚ9 fzero fzero fzero = refl
eqB₄₉ₚ9 fzero fzero (fsuc fzero) = refl
eqB₄₉ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ9 fzero (fsuc fzero) fzero = refl
eqB₄₉ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ9 (fsuc fzero) fzero fzero = refl
eqB₄₉ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₉ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₉ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₉ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₚ9 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₚ9 {r} ρ = V₁₅-bound r (transport-mat C₄₉ₚ9 L̂₄₉ₚ9 R̂₄₉ₚ9 B₁₅ eqB₄₉ₚ9 (to-basis C₄₉ₚ9 (leaf-coef B₄₉ A₄₉ₚ9 C₄₉ₚ9 eqA₄₉ₚ9 ρ)))


--   块 10: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010001101, q_t = 000000000, s_r = 012200020（无转置）
L₄₉ₚ10 : Mat₃
L₄₉ₚ10 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₉ₚ10 : Mat₃
R₄₉ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₉ₚ10 : Mat₃
L̂₄₉ₚ10 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₄₉ₚ10 : Mat₃
R̂₄₉ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₄₉ₚ10 : Fin 2 → Mat₃
C₄₉ₚ10 k = (mm₃ L₄₉ₚ10 (mm₃ (B₁₄ k) R₄₉ₚ10))
A₄₉ₚ10 : Fin 2 → Fin 3 → Trit
A₄₉ₚ10 fzero = vec₃ T₁ T₂ T₀
A₄₉ₚ10 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₄₉ₚ10 : ∀ k i j → sumFin (λ l → (A₄₉ₚ10 k l) ⊗ (B₄₉ l i j)) ≡ (C₄₉ₚ10 k i j)
eqA₄₉ₚ10 fzero fzero fzero = refl
eqA₄₉ₚ10 fzero fzero (fsuc fzero) = refl
eqA₄₉ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ10 fzero (fsuc fzero) fzero = refl
eqA₄₉ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ10 (fsuc fzero) fzero fzero = refl
eqA₄₉ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₉ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₉ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₄₉ₚ10 (C₄₉ₚ10 k)) R̂₄₉ₚ10) i j ≡ (B₁₄ k i j)
eqB₄₉ₚ10 fzero fzero fzero = refl
eqB₄₉ₚ10 fzero fzero (fsuc fzero) = refl
eqB₄₉ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ10 fzero (fsuc fzero) fzero = refl
eqB₄₉ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ10 (fsuc fzero) fzero fzero = refl
eqB₄₉ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₉ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₉ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₉ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₚ10 c k) ⊗ (T₄₉ k y z))) r → 10 ≤ r
hyp₄₉ₚ10 {r} ρ = V₁₄-bound r (transport-mat C₄₉ₚ10 L̂₄₉ₚ10 R̂₄₉ₚ10 B₁₄ eqB₄₉ₚ10 (to-basis C₄₉ₚ10 (leaf-coef B₄₉ A₄₉ₚ10 C₄₉ₚ10 eqA₄₉ₚ10 ρ)))


--   块 11: 目标轨道 15（flatten, 界 9）, 见证 q_l = 121021001, q_t = 000000000, s_r = 100220012（无转置）
L₄₉ₚ11 : Mat₃
L₄₉ₚ11 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₉ₚ11 : Mat₃
R₄₉ₚ11 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₉ₚ11 : Mat₃
L̂₄₉ₚ11 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₉ₚ11 : Mat₃
R̂₄₉ₚ11 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₉ₚ11 : Fin 2 → Mat₃
C₄₉ₚ11 k = (mm₃ L₄₉ₚ11 (mm₃ (B₁₅ k) R₄₉ₚ11))
A₄₉ₚ11 : Fin 2 → Fin 3 → Trit
A₄₉ₚ11 fzero = vec₃ T₁ T₀ T₂
A₄₉ₚ11 (fsuc fzero) = vec₃ T₀ T₁ T₂
eqA₄₉ₚ11 : ∀ k i j → sumFin (λ l → (A₄₉ₚ11 k l) ⊗ (B₄₉ l i j)) ≡ (C₄₉ₚ11 k i j)
eqA₄₉ₚ11 fzero fzero fzero = refl
eqA₄₉ₚ11 fzero fzero (fsuc fzero) = refl
eqA₄₉ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ11 fzero (fsuc fzero) fzero = refl
eqA₄₉ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ11 (fsuc fzero) fzero fzero = refl
eqA₄₉ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₉ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₉ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₄₉ₚ11 (C₄₉ₚ11 k)) R̂₄₉ₚ11) i j ≡ (B₁₅ k i j)
eqB₄₉ₚ11 fzero fzero fzero = refl
eqB₄₉ₚ11 fzero fzero (fsuc fzero) = refl
eqB₄₉ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ11 fzero (fsuc fzero) fzero = refl
eqB₄₉ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ11 (fsuc fzero) fzero fzero = refl
eqB₄₉ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₉ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₉ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₉ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₚ11 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₚ11 {r} ρ = V₁₅-bound r (transport-mat C₄₉ₚ11 L̂₄₉ₚ11 R̂₄₉ₚ11 B₁₅ eqB₄₉ₚ11 (to-basis C₄₉ₚ11 (leaf-coef B₄₉ A₄₉ₚ11 C₄₉ₚ11 eqA₄₉ₚ11 ρ)))


--   块 12: 目标轨道 15（flatten, 界 9）, 见证 q_l = 111011001, q_t = 000000000, s_r = 200120012（无转置）
L₄₉ₚ12 : Mat₃
L₄₉ₚ12 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₉ₚ12 : Mat₃
R₄₉ₚ12 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₉ₚ12 : Mat₃
L̂₄₉ₚ12 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₉ₚ12 : Mat₃
R̂₄₉ₚ12 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₉ₚ12 : Fin 2 → Mat₃
C₄₉ₚ12 k = (mm₃ L₄₉ₚ12 (mm₃ (B₁₅ k) R₄₉ₚ12))
A₄₉ₚ12 : Fin 2 → Fin 3 → Trit
A₄₉ₚ12 fzero = vec₃ T₂ T₀ T₂
A₄₉ₚ12 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₄₉ₚ12 : ∀ k i j → sumFin (λ l → (A₄₉ₚ12 k l) ⊗ (B₄₉ l i j)) ≡ (C₄₉ₚ12 k i j)
eqA₄₉ₚ12 fzero fzero fzero = refl
eqA₄₉ₚ12 fzero fzero (fsuc fzero) = refl
eqA₄₉ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ12 fzero (fsuc fzero) fzero = refl
eqA₄₉ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ12 (fsuc fzero) fzero fzero = refl
eqA₄₉ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₉ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₉ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₉ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₄₉ₚ12 (C₄₉ₚ12 k)) R̂₄₉ₚ12) i j ≡ (B₁₅ k i j)
eqB₄₉ₚ12 fzero fzero fzero = refl
eqB₄₉ₚ12 fzero fzero (fsuc fzero) = refl
eqB₄₉ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ12 fzero (fsuc fzero) fzero = refl
eqB₄₉ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ12 (fsuc fzero) fzero fzero = refl
eqB₄₉ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₉ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₉ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₉ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₉ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₚ12 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₚ12 {r} ρ = V₁₅-bound r (transport-mat C₄₉ₚ12 L̂₄₉ₚ12 R̂₄₉ₚ12 B₁₅ eqB₄₉ₚ12 (to-basis C₄₉ₚ12 (leaf-coef B₄₉ A₄₉ₚ12 C₄₉ₚ12 eqA₄₉ₚ12 ρ)))


-- 叶子（346 片: 直线 27、平面 319）: 路径、mask 选中的格（证书从最早的一格数起; 内核的 path-nth 从最新数起, 所以格取 n−1−格）
--   叶 0: 路径 (0, 0), 选格 [0, 1], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ0 : Fin 2 → Fin 1
s₄₉ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1: 路径 (1, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ1 : Fin 2 → Fin 1
s₄₉ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2: 路径 (1, 1), 选格 [0, 1], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ2 : Fin 2 → Fin 1
s₄₉ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 3: 路径 (2), 选格 [0], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ3 : Fin 1 → Fin 1
s₄₉ₗ3 = (λ { fzero → fzero })

--   叶 4: 路径 (3), 选格 [0], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ4 : Fin 1 → Fin 1
s₄₉ₗ4 = (λ { fzero → fzero })

--   叶 5: 路径 (4, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ5 : Fin 2 → Fin 1
s₄₉ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 6: 路径 (4, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ6 : Fin 2 → Fin 1
s₄₉ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 7: 路径 (4, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ7 : Fin 2 → Fin 1
s₄₉ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 8: 路径 (4, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ8 : Fin 1 → Fin 1
s₄₉ₗ8 = (λ { fzero → fzero })

--   叶 9: 路径 (4, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ9 : Fin 1 → Fin 1
s₄₉ₗ9 = (λ { fzero → fzero })

--   叶 10: 路径 (4, 4), 选格 [0, 1], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ10 : Fin 2 → Fin 1
s₄₉ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 11: 路径 (5, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ11 : Fin 2 → Fin 1
s₄₉ₗ11 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 12: 路径 (5, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ12 : Fin 2 → Fin 1
s₄₉ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 13: 路径 (5, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ13 : Fin 2 → Fin 1
s₄₉ₗ13 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 14: 路径 (5, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ14 : Fin 1 → Fin 1
s₄₉ₗ14 = (λ { fzero → fzero })

--   叶 15: 路径 (5, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ15 : Fin 1 → Fin 1
s₄₉ₗ15 = (λ { fzero → fzero })

--   叶 16: 路径 (5, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ16 : Fin 2 → Fin 1
s₄₉ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 17: 路径 (5, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ17 : Fin 2 → Fin 1
s₄₉ₗ17 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 18: 路径 (5, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ18 : Fin 2 → Fin 1
s₄₉ₗ18 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 19: 路径 (5, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ19 : Fin 1 → Fin 1
s₄₉ₗ19 = (λ { fzero → fzero })

--   叶 20: 路径 (5, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ20 : Fin 1 → Fin 1
s₄₉ₗ20 = (λ { fzero → fzero })

--   叶 21: 路径 (5, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ21 : Fin 2 → Fin 1
s₄₉ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 22: 路径 (5, 5), 选格 [0, 1], 平面, 块 5; 证书: 轨道 12（flatten, 9）
orth₄₉ₗ22 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ5 c k) ⊗ (ω₄₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ22 fzero fzero = refl
orth₄₉ₗ22 fzero (fsuc fzero) = refl
orth₄₉ₗ22 (fsuc fzero) fzero = refl
orth₄₉ₗ22 (fsuc fzero) (fsuc fzero) = refl

--   叶 23: 路径 (6, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ23 : Fin 2 → Fin 1
s₄₉ₗ23 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 24: 路径 (6, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ24 : Fin 2 → Fin 1
s₄₉ₗ24 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 25: 路径 (6, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ25 : Fin 2 → Fin 1
s₄₉ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 26: 路径 (6, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ26 : Fin 1 → Fin 1
s₄₉ₗ26 = (λ { fzero → fzero })

--   叶 27: 路径 (6, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ27 : Fin 1 → Fin 1
s₄₉ₗ27 = (λ { fzero → fzero })

--   叶 28: 路径 (6, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ28 : Fin 2 → Fin 1
s₄₉ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 29: 路径 (6, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ29 : Fin 2 → Fin 1
s₄₉ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 30: 路径 (6, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ30 : Fin 2 → Fin 1
s₄₉ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 31: 路径 (6, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ31 : Fin 1 → Fin 1
s₄₉ₗ31 = (λ { fzero → fzero })

--   叶 32: 路径 (6, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ32 : Fin 1 → Fin 1
s₄₉ₗ32 = (λ { fzero → fzero })

--   叶 33: 路径 (6, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ33 : Fin 2 → Fin 1
s₄₉ₗ33 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 34: 路径 (6, 5, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ34 : Fin 2 → Fin 1
s₄₉ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 35: 路径 (6, 5, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ35 : Fin 2 → Fin 1
s₄₉ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 36: 路径 (6, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ36 : Fin 2 → Fin 1
s₄₉ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 37: 路径 (6, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ37 : Fin 1 → Fin 1
s₄₉ₗ37 = (λ { fzero → fzero })

--   叶 38: 路径 (6, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ38 : Fin 1 → Fin 1
s₄₉ₗ38 = (λ { fzero → fzero })

--   叶 39: 路径 (6, 5, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ39 : Fin 2 → Fin 1
s₄₉ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 40: 路径 (6, 5, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ40 : Fin 2 → Fin 1
s₄₉ₗ40 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 41: 路径 (6, 5, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ41 : Fin 2 → Fin 1
s₄₉ₗ41 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 42: 路径 (6, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ42 : Fin 1 → Fin 1
s₄₉ₗ42 = (λ { fzero → fzero })

--   叶 43: 路径 (6, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ43 : Fin 1 → Fin 1
s₄₉ₗ43 = (λ { fzero → fzero })

--   叶 44: 路径 (6, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ44 : Fin 2 → Fin 1
s₄₉ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 45: 路径 (6, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 12（flatten, 9）
orth₄₉ₗ45 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ5 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ45 fzero fzero = refl
orth₄₉ₗ45 fzero (fsuc fzero) = refl
orth₄₉ₗ45 (fsuc fzero) fzero = refl
orth₄₉ₗ45 (fsuc fzero) (fsuc fzero) = refl

--   叶 46: 路径 (6, 6), 选格 [0, 1], 平面, 块 6; 证书: 轨道 12（flatten, 9）
orth₄₉ₗ46 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ6 c k) ⊗ (ω₄₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ46 fzero fzero = refl
orth₄₉ₗ46 fzero (fsuc fzero) = refl
orth₄₉ₗ46 (fsuc fzero) fzero = refl
orth₄₉ₗ46 (fsuc fzero) (fsuc fzero) = refl

--   叶 47: 路径 (7), 选格 [0], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ47 : Fin 1 → Fin 1
s₄₉ₗ47 = (λ { fzero → fzero })

--   叶 48: 路径 (8, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ48 : Fin 2 → Fin 1
s₄₉ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 49: 路径 (8, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ49 : Fin 2 → Fin 1
s₄₉ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 50: 路径 (8, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ50 : Fin 2 → Fin 1
s₄₉ₗ50 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 51: 路径 (8, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ51 : Fin 1 → Fin 1
s₄₉ₗ51 = (λ { fzero → fzero })

--   叶 52: 路径 (8, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ52 : Fin 1 → Fin 1
s₄₉ₗ52 = (λ { fzero → fzero })

--   叶 53: 路径 (8, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ53 : Fin 2 → Fin 1
s₄₉ₗ53 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 54: 路径 (8, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ54 : Fin 2 → Fin 1
s₄₉ₗ54 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 55: 路径 (8, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ55 : Fin 2 → Fin 1
s₄₉ₗ55 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 56: 路径 (8, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ56 : Fin 1 → Fin 1
s₄₉ₗ56 = (λ { fzero → fzero })

--   叶 57: 路径 (8, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ57 : Fin 1 → Fin 1
s₄₉ₗ57 = (λ { fzero → fzero })

--   叶 58: 路径 (8, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ58 : Fin 2 → Fin 1
s₄₉ₗ58 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 59: 路径 (8, 5, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ59 : Fin 2 → Fin 1
s₄₉ₗ59 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 60: 路径 (8, 5, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ60 : Fin 2 → Fin 1
s₄₉ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 61: 路径 (8, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ61 : Fin 2 → Fin 1
s₄₉ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 62: 路径 (8, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ62 : Fin 1 → Fin 1
s₄₉ₗ62 = (λ { fzero → fzero })

--   叶 63: 路径 (8, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ63 : Fin 1 → Fin 1
s₄₉ₗ63 = (λ { fzero → fzero })

--   叶 64: 路径 (8, 5, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ64 : Fin 2 → Fin 1
s₄₉ₗ64 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 65: 路径 (8, 5, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ65 : Fin 2 → Fin 1
s₄₉ₗ65 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 66: 路径 (8, 5, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ66 : Fin 2 → Fin 1
s₄₉ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 67: 路径 (8, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ67 : Fin 1 → Fin 1
s₄₉ₗ67 = (λ { fzero → fzero })

--   叶 68: 路径 (8, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ68 : Fin 1 → Fin 1
s₄₉ₗ68 = (λ { fzero → fzero })

--   叶 69: 路径 (8, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ69 : Fin 2 → Fin 1
s₄₉ₗ69 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 70: 路径 (8, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 12（flatten, 9）
orth₄₉ₗ70 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ5 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ70 fzero fzero = refl
orth₄₉ₗ70 fzero (fsuc fzero) = refl
orth₄₉ₗ70 (fsuc fzero) fzero = refl
orth₄₉ₗ70 (fsuc fzero) (fsuc fzero) = refl

--   叶 71: 路径 (8, 6), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ71 : Fin 1 → Fin 3 → Trit
A₄₉ₗ71 fzero = vec₃ T₂ T₁ T₁
orth₄₉ₗ71 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ71 c k) ⊗ (ω₄₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ71 fzero fzero = refl
orth₄₉ₗ71 fzero (fsuc fzero) = refl
hyp₄₉ₗ71 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ71 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ71 = line-bound≡ B₄₉ A₄₉ₗ71 9 refl

--   叶 72: 路径 (8, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ72 : Fin 1 → Fin 1
s₄₉ₗ72 = (λ { fzero → fzero })

--   叶 73: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ73 : Fin 2 → Fin 1
s₄₉ₗ73 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 74: 路径 (9, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ74 : Fin 2 → Fin 1
s₄₉ₗ74 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 75: 路径 (9, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ75 : Fin 2 → Fin 1
s₄₉ₗ75 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 76: 路径 (9, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ76 : Fin 2 → Fin 1
s₄₉ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 77: 路径 (9, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ77 : Fin 1 → Fin 1
s₄₉ₗ77 = (λ { fzero → fzero })

--   叶 78: 路径 (9, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ78 : Fin 1 → Fin 1
s₄₉ₗ78 = (λ { fzero → fzero })

--   叶 79: 路径 (9, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ79 : Fin 2 → Fin 1
s₄₉ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 80: 路径 (9, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ80 : Fin 2 → Fin 1
s₄₉ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 81: 路径 (9, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ81 : Fin 2 → Fin 1
s₄₉ₗ81 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 82: 路径 (9, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ82 : Fin 1 → Fin 1
s₄₉ₗ82 = (λ { fzero → fzero })

--   叶 83: 路径 (9, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ83 : Fin 1 → Fin 1
s₄₉ₗ83 = (λ { fzero → fzero })

--   叶 84: 路径 (9, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ84 : Fin 2 → Fin 1
s₄₉ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 85: 路径 (9, 5), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ85 : Fin 1 → Fin 3 → Trit
A₄₉ₗ85 fzero = vec₃ T₁ T₂ T₁
orth₄₉ₗ85 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ85 c k) ⊗ (ω₄₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ85 fzero fzero = refl
orth₄₉ₗ85 fzero (fsuc fzero) = refl
hyp₄₉ₗ85 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ85 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ85 = line-bound≡ B₄₉ A₄₉ₗ85 9 refl

--   叶 86: 路径 (9, 6, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ86 : Fin 2 → Fin 1
s₄₉ₗ86 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 87: 路径 (9, 6, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ87 : Fin 2 → Fin 1
s₄₉ₗ87 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 88: 路径 (9, 6, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ88 : Fin 2 → Fin 1
s₄₉ₗ88 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 89: 路径 (9, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ89 : Fin 1 → Fin 1
s₄₉ₗ89 = (λ { fzero → fzero })

--   叶 90: 路径 (9, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ90 : Fin 1 → Fin 1
s₄₉ₗ90 = (λ { fzero → fzero })

--   叶 91: 路径 (9, 6, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ91 : Fin 2 → Fin 1
s₄₉ₗ91 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 92: 路径 (9, 6, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ92 : Fin 2 → Fin 1
s₄₉ₗ92 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 93: 路径 (9, 6, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ93 : Fin 2 → Fin 1
s₄₉ₗ93 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 94: 路径 (9, 6, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ94 : Fin 1 → Fin 1
s₄₉ₗ94 = (λ { fzero → fzero })

--   叶 95: 路径 (9, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ95 : Fin 1 → Fin 1
s₄₉ₗ95 = (λ { fzero → fzero })

--   叶 96: 路径 (9, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ96 : Fin 2 → Fin 1
s₄₉ₗ96 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 97: 路径 (9, 6, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ97 : Fin 1 → Fin 3 → Trit
A₄₉ₗ97 fzero = vec₃ T₁ T₂ T₁
orth₄₉ₗ97 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ97 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₉ₗ97 fzero fzero = refl
orth₄₉ₗ97 fzero (fsuc fzero) = refl
hyp₄₉ₗ97 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ97 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ97 = line-bound≡ B₄₉ A₄₉ₗ97 9 refl

--   叶 98: 路径 (9, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 12（flatten, 9）
orth₄₉ₗ98 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ6 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ98 fzero fzero = refl
orth₄₉ₗ98 fzero (fsuc fzero) = refl
orth₄₉ₗ98 (fsuc fzero) fzero = refl
orth₄₉ₗ98 (fsuc fzero) (fsuc fzero) = refl

--   叶 99: 路径 (9, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ99 : Fin 1 → Fin 1
s₄₉ₗ99 = (λ { fzero → fzero })

--   叶 100: 路径 (9, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ100 : Fin 2 → Fin 1
s₄₉ₗ100 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 101: 路径 (9, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ101 : Fin 2 → Fin 1
s₄₉ₗ101 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 102: 路径 (9, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ102 : Fin 2 → Fin 1
s₄₉ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 103: 路径 (9, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ103 : Fin 1 → Fin 1
s₄₉ₗ103 = (λ { fzero → fzero })

--   叶 104: 路径 (9, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ104 : Fin 1 → Fin 1
s₄₉ₗ104 = (λ { fzero → fzero })

--   叶 105: 路径 (9, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ105 : Fin 2 → Fin 1
s₄₉ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 106: 路径 (9, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ106 : Fin 2 → Fin 1
s₄₉ₗ106 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 107: 路径 (9, 8, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ107 : Fin 2 → Fin 1
s₄₉ₗ107 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 108: 路径 (9, 8, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ108 : Fin 1 → Fin 1
s₄₉ₗ108 = (λ { fzero → fzero })

--   叶 109: 路径 (9, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ109 : Fin 1 → Fin 1
s₄₉ₗ109 = (λ { fzero → fzero })

--   叶 110: 路径 (9, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ110 : Fin 2 → Fin 1
s₄₉ₗ110 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 111: 路径 (9, 8, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ111 : Fin 1 → Fin 3 → Trit
A₄₉ₗ111 fzero = vec₃ T₁ T₂ T₁
orth₄₉ₗ111 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ111 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₉ₗ111 fzero fzero = refl
orth₄₉ₗ111 fzero (fsuc fzero) = refl
hyp₄₉ₗ111 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ111 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ111 = line-bound≡ B₄₉ A₄₉ₗ111 9 refl

--   叶 112: 路径 (9, 8, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ112 : Fin 1 → Fin 3 → Trit
A₄₉ₗ112 fzero = vec₃ T₂ T₁ T₁
orth₄₉ₗ112 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ112 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ112 fzero fzero = refl
orth₄₉ₗ112 fzero (fsuc fzero) = refl
hyp₄₉ₗ112 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ112 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ112 = line-bound≡ B₄₉ A₄₉ₗ112 9 refl

--   叶 113: 路径 (9, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ113 : Fin 1 → Fin 1
s₄₉ₗ113 = (λ { fzero → fzero })

--   叶 114: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ114 : Fin 2 → Fin 1
s₄₉ₗ114 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 115: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₉ₗ115 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ9 c k) ⊗ (ω₄₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ115 fzero fzero = refl
orth₄₉ₗ115 fzero (fsuc fzero) = refl
orth₄₉ₗ115 (fsuc fzero) fzero = refl
orth₄₉ₗ115 (fsuc fzero) (fsuc fzero) = refl

--   叶 116: 路径 (10), 选格 [0], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₄₉ₗ116 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₄₉ₚ10 c k) ⊗ (ω₄₉ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₄₉ₗ116 fzero fzero = refl
orth₄₉ₗ116 (fsuc fzero) fzero = refl

--   叶 117: 路径 (11, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ117 : Fin 2 → Fin 1
s₄₉ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 118: 路径 (11, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ118 : Fin 2 → Fin 1
s₄₉ₗ118 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 119: 路径 (11, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ119 : Fin 2 → Fin 1
s₄₉ₗ119 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 120: 路径 (11, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ120 : Fin 1 → Fin 1
s₄₉ₗ120 = (λ { fzero → fzero })

--   叶 121: 路径 (11, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ121 : Fin 1 → Fin 1
s₄₉ₗ121 = (λ { fzero → fzero })

--   叶 122: 路径 (11, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ122 : Fin 2 → Fin 1
s₄₉ₗ122 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 123: 路径 (11, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ123 : Fin 2 → Fin 1
s₄₉ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 124: 路径 (11, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ124 : Fin 2 → Fin 1
s₄₉ₗ124 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 125: 路径 (11, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ125 : Fin 1 → Fin 1
s₄₉ₗ125 = (λ { fzero → fzero })

--   叶 126: 路径 (11, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ126 : Fin 1 → Fin 1
s₄₉ₗ126 = (λ { fzero → fzero })

--   叶 127: 路径 (11, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ127 : Fin 2 → Fin 1
s₄₉ₗ127 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 128: 路径 (11, 5, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ128 : Fin 2 → Fin 1
s₄₉ₗ128 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 129: 路径 (11, 5, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ129 : Fin 2 → Fin 1
s₄₉ₗ129 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 130: 路径 (11, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ130 : Fin 2 → Fin 1
s₄₉ₗ130 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 131: 路径 (11, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ131 : Fin 1 → Fin 1
s₄₉ₗ131 = (λ { fzero → fzero })

--   叶 132: 路径 (11, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ132 : Fin 1 → Fin 1
s₄₉ₗ132 = (λ { fzero → fzero })

--   叶 133: 路径 (11, 5, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ133 : Fin 2 → Fin 1
s₄₉ₗ133 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 134: 路径 (11, 5, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ134 : Fin 2 → Fin 1
s₄₉ₗ134 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 135: 路径 (11, 5, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ135 : Fin 2 → Fin 1
s₄₉ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 136: 路径 (11, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ136 : Fin 1 → Fin 1
s₄₉ₗ136 = (λ { fzero → fzero })

--   叶 137: 路径 (11, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ137 : Fin 1 → Fin 1
s₄₉ₗ137 = (λ { fzero → fzero })

--   叶 138: 路径 (11, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ138 : Fin 2 → Fin 1
s₄₉ₗ138 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 139: 路径 (11, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 12（flatten, 9）
orth₄₉ₗ139 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ5 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ139 fzero fzero = refl
orth₄₉ₗ139 fzero (fsuc fzero) = refl
orth₄₉ₗ139 (fsuc fzero) fzero = refl
orth₄₉ₗ139 (fsuc fzero) (fsuc fzero) = refl

--   叶 140: 路径 (11, 6), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ140 : Fin 1 → Fin 3 → Trit
A₄₉ₗ140 fzero = vec₃ T₁ T₁ T₁
orth₄₉ₗ140 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ140 c k) ⊗ (ω₄₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ140 fzero fzero = refl
orth₄₉ₗ140 fzero (fsuc fzero) = refl
hyp₄₉ₗ140 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ140 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ140 = line-bound≡ B₄₉ A₄₉ₗ140 9 refl

--   叶 141: 路径 (11, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ141 : Fin 1 → Fin 1
s₄₉ₗ141 = (λ { fzero → fzero })

--   叶 142: 路径 (11, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ142 : Fin 2 → Fin 1
s₄₉ₗ142 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 143: 路径 (11, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ143 : Fin 2 → Fin 1
s₄₉ₗ143 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 144: 路径 (11, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ144 : Fin 2 → Fin 1
s₄₉ₗ144 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 145: 路径 (11, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ145 : Fin 1 → Fin 1
s₄₉ₗ145 = (λ { fzero → fzero })

--   叶 146: 路径 (11, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ146 : Fin 1 → Fin 1
s₄₉ₗ146 = (λ { fzero → fzero })

--   叶 147: 路径 (11, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ147 : Fin 2 → Fin 1
s₄₉ₗ147 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 148: 路径 (11, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ148 : Fin 2 → Fin 1
s₄₉ₗ148 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 149: 路径 (11, 8, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ149 : Fin 2 → Fin 1
s₄₉ₗ149 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 150: 路径 (11, 8, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ150 : Fin 1 → Fin 1
s₄₉ₗ150 = (λ { fzero → fzero })

--   叶 151: 路径 (11, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ151 : Fin 1 → Fin 1
s₄₉ₗ151 = (λ { fzero → fzero })

--   叶 152: 路径 (11, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ152 : Fin 2 → Fin 1
s₄₉ₗ152 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 153: 路径 (11, 8, 5, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ153 : Fin 2 → Fin 1
s₄₉ₗ153 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 154: 路径 (11, 8, 5, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ154 : Fin 2 → Fin 1
s₄₉ₗ154 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 155: 路径 (11, 8, 5, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ155 : Fin 2 → Fin 1
s₄₉ₗ155 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 156: 路径 (11, 8, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ156 : Fin 1 → Fin 1
s₄₉ₗ156 = (λ { fzero → fzero })

--   叶 157: 路径 (11, 8, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ157 : Fin 1 → Fin 1
s₄₉ₗ157 = (λ { fzero → fzero })

--   叶 158: 路径 (11, 8, 5, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ158 : Fin 2 → Fin 1
s₄₉ₗ158 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 159: 路径 (11, 8, 5, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ159 : Fin 2 → Fin 1
s₄₉ₗ159 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 160: 路径 (11, 8, 5, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ160 : Fin 2 → Fin 1
s₄₉ₗ160 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 161: 路径 (11, 8, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ161 : Fin 1 → Fin 1
s₄₉ₗ161 = (λ { fzero → fzero })

--   叶 162: 路径 (11, 8, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ162 : Fin 1 → Fin 1
s₄₉ₗ162 = (λ { fzero → fzero })

--   叶 163: 路径 (11, 8, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ163 : Fin 2 → Fin 1
s₄₉ₗ163 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 164: 路径 (11, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 12（flatten, 9）
orth₄₉ₗ164 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ5 c k) ⊗ (ω₄₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ164 fzero fzero = refl
orth₄₉ₗ164 fzero (fsuc fzero) = refl
orth₄₉ₗ164 (fsuc fzero) fzero = refl
orth₄₉ₗ164 (fsuc fzero) (fsuc fzero) = refl

--   叶 165: 路径 (11, 8, 6), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ165 : Fin 1 → Fin 3 → Trit
A₄₉ₗ165 fzero = vec₃ T₁ T₁ T₁
orth₄₉ₗ165 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ165 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₉ₗ165 fzero fzero = refl
orth₄₉ₗ165 fzero (fsuc fzero) = refl
hyp₄₉ₗ165 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ165 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ165 = line-bound≡ B₄₉ A₄₉ₗ165 9 refl

--   叶 166: 路径 (11, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ166 : Fin 1 → Fin 1
s₄₉ₗ166 = (λ { fzero → fzero })

--   叶 167: 路径 (11, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ167 : Fin 2 → Fin 1
s₄₉ₗ167 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 168: 路径 (11, 9, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ168 : Fin 2 → Fin 1
s₄₉ₗ168 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 169: 路径 (11, 9, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ169 : Fin 2 → Fin 1
s₄₉ₗ169 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 170: 路径 (11, 9, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ170 : Fin 2 → Fin 1
s₄₉ₗ170 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 171: 路径 (11, 9, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ171 : Fin 1 → Fin 1
s₄₉ₗ171 = (λ { fzero → fzero })

--   叶 172: 路径 (11, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ172 : Fin 1 → Fin 1
s₄₉ₗ172 = (λ { fzero → fzero })

--   叶 173: 路径 (11, 9, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ173 : Fin 2 → Fin 1
s₄₉ₗ173 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 174: 路径 (11, 9, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ174 : Fin 2 → Fin 1
s₄₉ₗ174 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 175: 路径 (11, 9, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ175 : Fin 2 → Fin 1
s₄₉ₗ175 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 176: 路径 (11, 9, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ176 : Fin 1 → Fin 1
s₄₉ₗ176 = (λ { fzero → fzero })

--   叶 177: 路径 (11, 9, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ177 : Fin 1 → Fin 1
s₄₉ₗ177 = (λ { fzero → fzero })

--   叶 178: 路径 (11, 9, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ178 : Fin 2 → Fin 1
s₄₉ₗ178 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 179: 路径 (11, 9, 5), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ179 : Fin 1 → Fin 3 → Trit
A₄₉ₗ179 fzero = vec₃ T₁ T₂ T₁
orth₄₉ₗ179 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ179 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ179 fzero fzero = refl
orth₄₉ₗ179 fzero (fsuc fzero) = refl
hyp₄₉ₗ179 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ179 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ179 = line-bound≡ B₄₉ A₄₉ₗ179 9 refl

--   叶 180: 路径 (11, 9, 6), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ180 : Fin 1 → Fin 3 → Trit
A₄₉ₗ180 fzero = vec₃ T₁ T₁ T₁
orth₄₉ₗ180 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ180 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₉ₗ180 fzero fzero = refl
orth₄₉ₗ180 fzero (fsuc fzero) = refl
hyp₄₉ₗ180 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ180 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ180 = line-bound≡ B₄₉ A₄₉ₗ180 9 refl

--   叶 181: 路径 (11, 9, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ181 : Fin 1 → Fin 1
s₄₉ₗ181 = (λ { fzero → fzero })

--   叶 182: 路径 (11, 9, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ182 : Fin 2 → Fin 1
s₄₉ₗ182 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 183: 路径 (11, 9, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ183 : Fin 2 → Fin 1
s₄₉ₗ183 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 184: 路径 (11, 9, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ184 : Fin 2 → Fin 1
s₄₉ₗ184 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 185: 路径 (11, 9, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ185 : Fin 1 → Fin 1
s₄₉ₗ185 = (λ { fzero → fzero })

--   叶 186: 路径 (11, 9, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ186 : Fin 1 → Fin 1
s₄₉ₗ186 = (λ { fzero → fzero })

--   叶 187: 路径 (11, 9, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ187 : Fin 2 → Fin 1
s₄₉ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 188: 路径 (11, 9, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ188 : Fin 2 → Fin 1
s₄₉ₗ188 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 189: 路径 (11, 9, 8, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ189 : Fin 2 → Fin 1
s₄₉ₗ189 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 190: 路径 (11, 9, 8, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ190 : Fin 1 → Fin 1
s₄₉ₗ190 = (λ { fzero → fzero })

--   叶 191: 路径 (11, 9, 8, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ191 : Fin 1 → Fin 1
s₄₉ₗ191 = (λ { fzero → fzero })

--   叶 192: 路径 (11, 9, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ192 : Fin 2 → Fin 1
s₄₉ₗ192 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 193: 路径 (11, 9, 8, 5), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ193 : Fin 1 → Fin 3 → Trit
A₄₉ₗ193 fzero = vec₃ T₁ T₂ T₁
orth₄₉ₗ193 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ193 c k) ⊗ (ω₄₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₉ₗ193 fzero fzero = refl
orth₄₉ₗ193 fzero (fsuc fzero) = refl
hyp₄₉ₗ193 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ193 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ193 = line-bound≡ B₄₉ A₄₉ₗ193 9 refl

--   叶 194: 路径 (11, 9, 8, 6), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ194 : Fin 1 → Fin 3 → Trit
A₄₉ₗ194 fzero = vec₃ T₁ T₁ T₁
orth₄₉ₗ194 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ194 c k) ⊗ (ω₄₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₉ₗ194 fzero fzero = refl
orth₄₉ₗ194 fzero (fsuc fzero) = refl
hyp₄₉ₗ194 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ194 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ194 = line-bound≡ B₄₉ A₄₉ₗ194 9 refl

--   叶 195: 路径 (11, 9, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ195 : Fin 1 → Fin 1
s₄₉ₗ195 = (λ { fzero → fzero })

--   叶 196: 路径 (11, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ196 : Fin 2 → Fin 1
s₄₉ₗ196 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 197: 路径 (11, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₉ₗ197 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ9 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ197 fzero fzero = refl
orth₄₉ₗ197 fzero (fsuc fzero) = refl
orth₄₉ₗ197 (fsuc fzero) fzero = refl
orth₄₉ₗ197 (fsuc fzero) (fsuc fzero) = refl

--   叶 198: 路径 (11, 10), 选格 [1], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₄₉ₗ198 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₄₉ₚ10 c k) ⊗ (ω₄₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₄₉ₗ198 fzero fzero = refl
orth₄₉ₗ198 (fsuc fzero) fzero = refl

--   叶 199: 路径 (11, 11), 选格 [0, 1], 平面, 块 11; 证书: 轨道 15（flatten, 9）
orth₄₉ₗ199 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ11 c k) ⊗ (ω₄₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ199 fzero fzero = refl
orth₄₉ₗ199 fzero (fsuc fzero) = refl
orth₄₉ₗ199 (fsuc fzero) fzero = refl
orth₄₉ₗ199 (fsuc fzero) (fsuc fzero) = refl

--   叶 200: 路径 (12, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ200 : Fin 2 → Fin 1
s₄₉ₗ200 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 201: 路径 (12, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ201 : Fin 2 → Fin 1
s₄₉ₗ201 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 202: 路径 (12, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ202 : Fin 2 → Fin 1
s₄₉ₗ202 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 203: 路径 (12, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ203 : Fin 1 → Fin 1
s₄₉ₗ203 = (λ { fzero → fzero })

--   叶 204: 路径 (12, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ204 : Fin 1 → Fin 1
s₄₉ₗ204 = (λ { fzero → fzero })

--   叶 205: 路径 (12, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ205 : Fin 2 → Fin 1
s₄₉ₗ205 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 206: 路径 (12, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ206 : Fin 2 → Fin 1
s₄₉ₗ206 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 207: 路径 (12, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ207 : Fin 2 → Fin 1
s₄₉ₗ207 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 208: 路径 (12, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ208 : Fin 1 → Fin 1
s₄₉ₗ208 = (λ { fzero → fzero })

--   叶 209: 路径 (12, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ209 : Fin 1 → Fin 1
s₄₉ₗ209 = (λ { fzero → fzero })

--   叶 210: 路径 (12, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ210 : Fin 2 → Fin 1
s₄₉ₗ210 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 211: 路径 (12, 5), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ211 : Fin 1 → Fin 3 → Trit
A₄₉ₗ211 fzero = vec₃ T₂ T₂ T₁
orth₄₉ₗ211 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ211 c k) ⊗ (ω₄₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ211 fzero fzero = refl
orth₄₉ₗ211 fzero (fsuc fzero) = refl
hyp₄₉ₗ211 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ211 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ211 = line-bound≡ B₄₉ A₄₉ₗ211 9 refl

--   叶 212: 路径 (12, 6, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ212 : Fin 2 → Fin 1
s₄₉ₗ212 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 213: 路径 (12, 6, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ213 : Fin 2 → Fin 1
s₄₉ₗ213 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 214: 路径 (12, 6, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ214 : Fin 2 → Fin 1
s₄₉ₗ214 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 215: 路径 (12, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ215 : Fin 1 → Fin 1
s₄₉ₗ215 = (λ { fzero → fzero })

--   叶 216: 路径 (12, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ216 : Fin 1 → Fin 1
s₄₉ₗ216 = (λ { fzero → fzero })

--   叶 217: 路径 (12, 6, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ217 : Fin 2 → Fin 1
s₄₉ₗ217 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 218: 路径 (12, 6, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ218 : Fin 2 → Fin 1
s₄₉ₗ218 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 219: 路径 (12, 6, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ219 : Fin 2 → Fin 1
s₄₉ₗ219 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 220: 路径 (12, 6, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ220 : Fin 1 → Fin 1
s₄₉ₗ220 = (λ { fzero → fzero })

--   叶 221: 路径 (12, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ221 : Fin 1 → Fin 1
s₄₉ₗ221 = (λ { fzero → fzero })

--   叶 222: 路径 (12, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ222 : Fin 2 → Fin 1
s₄₉ₗ222 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 223: 路径 (12, 6, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ223 : Fin 1 → Fin 3 → Trit
A₄₉ₗ223 fzero = vec₃ T₂ T₂ T₁
orth₄₉ₗ223 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ223 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₉ₗ223 fzero fzero = refl
orth₄₉ₗ223 fzero (fsuc fzero) = refl
hyp₄₉ₗ223 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ223 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ223 = line-bound≡ B₄₉ A₄₉ₗ223 9 refl

--   叶 224: 路径 (12, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 12（flatten, 9）
orth₄₉ₗ224 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ6 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ224 fzero fzero = refl
orth₄₉ₗ224 fzero (fsuc fzero) = refl
orth₄₉ₗ224 (fsuc fzero) fzero = refl
orth₄₉ₗ224 (fsuc fzero) (fsuc fzero) = refl

--   叶 225: 路径 (12, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ225 : Fin 1 → Fin 1
s₄₉ₗ225 = (λ { fzero → fzero })

--   叶 226: 路径 (12, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ226 : Fin 2 → Fin 1
s₄₉ₗ226 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 227: 路径 (12, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ227 : Fin 2 → Fin 1
s₄₉ₗ227 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 228: 路径 (12, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ228 : Fin 2 → Fin 1
s₄₉ₗ228 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 229: 路径 (12, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ229 : Fin 1 → Fin 1
s₄₉ₗ229 = (λ { fzero → fzero })

--   叶 230: 路径 (12, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ230 : Fin 1 → Fin 1
s₄₉ₗ230 = (λ { fzero → fzero })

--   叶 231: 路径 (12, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ231 : Fin 2 → Fin 1
s₄₉ₗ231 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 232: 路径 (12, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ232 : Fin 2 → Fin 1
s₄₉ₗ232 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 233: 路径 (12, 8, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ233 : Fin 2 → Fin 1
s₄₉ₗ233 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 234: 路径 (12, 8, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ234 : Fin 1 → Fin 1
s₄₉ₗ234 = (λ { fzero → fzero })

--   叶 235: 路径 (12, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ235 : Fin 1 → Fin 1
s₄₉ₗ235 = (λ { fzero → fzero })

--   叶 236: 路径 (12, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ236 : Fin 2 → Fin 1
s₄₉ₗ236 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 237: 路径 (12, 8, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ237 : Fin 1 → Fin 3 → Trit
A₄₉ₗ237 fzero = vec₃ T₂ T₂ T₁
orth₄₉ₗ237 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ237 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₉ₗ237 fzero fzero = refl
orth₄₉ₗ237 fzero (fsuc fzero) = refl
hyp₄₉ₗ237 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ237 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ237 = line-bound≡ B₄₉ A₄₉ₗ237 9 refl

--   叶 238: 路径 (12, 8, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ238 : Fin 1 → Fin 3 → Trit
A₄₉ₗ238 fzero = vec₃ T₂ T₁ T₁
orth₄₉ₗ238 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ238 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ238 fzero fzero = refl
orth₄₉ₗ238 fzero (fsuc fzero) = refl
hyp₄₉ₗ238 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ238 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ238 = line-bound≡ B₄₉ A₄₉ₗ238 9 refl

--   叶 239: 路径 (12, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ239 : Fin 1 → Fin 1
s₄₉ₗ239 = (λ { fzero → fzero })

--   叶 240: 路径 (12, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ240 : Fin 2 → Fin 1
s₄₉ₗ240 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 241: 路径 (12, 9, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ241 : Fin 2 → Fin 1
s₄₉ₗ241 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 242: 路径 (12, 9, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ242 : Fin 2 → Fin 1
s₄₉ₗ242 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 243: 路径 (12, 9, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ243 : Fin 2 → Fin 1
s₄₉ₗ243 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 244: 路径 (12, 9, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ244 : Fin 1 → Fin 1
s₄₉ₗ244 = (λ { fzero → fzero })

--   叶 245: 路径 (12, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ245 : Fin 1 → Fin 1
s₄₉ₗ245 = (λ { fzero → fzero })

--   叶 246: 路径 (12, 9, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ246 : Fin 2 → Fin 1
s₄₉ₗ246 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 247: 路径 (12, 9, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ247 : Fin 2 → Fin 1
s₄₉ₗ247 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 248: 路径 (12, 9, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ248 : Fin 2 → Fin 1
s₄₉ₗ248 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 249: 路径 (12, 9, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ249 : Fin 1 → Fin 1
s₄₉ₗ249 = (λ { fzero → fzero })

--   叶 250: 路径 (12, 9, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ250 : Fin 1 → Fin 1
s₄₉ₗ250 = (λ { fzero → fzero })

--   叶 251: 路径 (12, 9, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ251 : Fin 2 → Fin 1
s₄₉ₗ251 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 252: 路径 (12, 9, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ252 : Fin 1 → Fin 3 → Trit
A₄₉ₗ252 fzero = vec₃ T₂ T₂ T₁
orth₄₉ₗ252 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ252 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₉ₗ252 fzero fzero = refl
orth₄₉ₗ252 fzero (fsuc fzero) = refl
hyp₄₉ₗ252 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ252 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ252 = line-bound≡ B₄₉ A₄₉ₗ252 9 refl

--   叶 253: 路径 (12, 9, 6, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ253 : Fin 2 → Fin 1
s₄₉ₗ253 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 254: 路径 (12, 9, 6, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ254 : Fin 2 → Fin 1
s₄₉ₗ254 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 255: 路径 (12, 9, 6, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ255 : Fin 2 → Fin 1
s₄₉ₗ255 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 256: 路径 (12, 9, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ256 : Fin 1 → Fin 1
s₄₉ₗ256 = (λ { fzero → fzero })

--   叶 257: 路径 (12, 9, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ257 : Fin 1 → Fin 1
s₄₉ₗ257 = (λ { fzero → fzero })

--   叶 258: 路径 (12, 9, 6, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ258 : Fin 2 → Fin 1
s₄₉ₗ258 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 259: 路径 (12, 9, 6, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ259 : Fin 2 → Fin 1
s₄₉ₗ259 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 260: 路径 (12, 9, 6, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ260 : Fin 2 → Fin 1
s₄₉ₗ260 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 261: 路径 (12, 9, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ261 : Fin 1 → Fin 1
s₄₉ₗ261 = (λ { fzero → fzero })

--   叶 262: 路径 (12, 9, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ262 : Fin 1 → Fin 1
s₄₉ₗ262 = (λ { fzero → fzero })

--   叶 263: 路径 (12, 9, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ263 : Fin 2 → Fin 1
s₄₉ₗ263 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 264: 路径 (12, 9, 6, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ264 : Fin 1 → Fin 3 → Trit
A₄₉ₗ264 fzero = vec₃ T₂ T₂ T₁
orth₄₉ₗ264 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ264 c k) ⊗ (ω₄₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₉ₗ264 fzero fzero = refl
orth₄₉ₗ264 fzero (fsuc fzero) = refl
hyp₄₉ₗ264 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ264 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ264 = line-bound≡ B₄₉ A₄₉ₗ264 9 refl

--   叶 265: 路径 (12, 9, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 12（flatten, 9）
orth₄₉ₗ265 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ6 c k) ⊗ (ω₄₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ265 fzero fzero = refl
orth₄₉ₗ265 fzero (fsuc fzero) = refl
orth₄₉ₗ265 (fsuc fzero) fzero = refl
orth₄₉ₗ265 (fsuc fzero) (fsuc fzero) = refl

--   叶 266: 路径 (12, 9, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ266 : Fin 1 → Fin 1
s₄₉ₗ266 = (λ { fzero → fzero })

--   叶 267: 路径 (12, 9, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ267 : Fin 2 → Fin 1
s₄₉ₗ267 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 268: 路径 (12, 9, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ268 : Fin 2 → Fin 1
s₄₉ₗ268 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 269: 路径 (12, 9, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ269 : Fin 2 → Fin 1
s₄₉ₗ269 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 270: 路径 (12, 9, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ270 : Fin 1 → Fin 1
s₄₉ₗ270 = (λ { fzero → fzero })

--   叶 271: 路径 (12, 9, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ271 : Fin 1 → Fin 1
s₄₉ₗ271 = (λ { fzero → fzero })

--   叶 272: 路径 (12, 9, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ272 : Fin 2 → Fin 1
s₄₉ₗ272 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 273: 路径 (12, 9, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ273 : Fin 2 → Fin 1
s₄₉ₗ273 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 274: 路径 (12, 9, 8, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ274 : Fin 2 → Fin 1
s₄₉ₗ274 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 275: 路径 (12, 9, 8, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ275 : Fin 1 → Fin 1
s₄₉ₗ275 = (λ { fzero → fzero })

--   叶 276: 路径 (12, 9, 8, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ276 : Fin 1 → Fin 1
s₄₉ₗ276 = (λ { fzero → fzero })

--   叶 277: 路径 (12, 9, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ277 : Fin 2 → Fin 1
s₄₉ₗ277 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 278: 路径 (12, 9, 8, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ278 : Fin 1 → Fin 3 → Trit
A₄₉ₗ278 fzero = vec₃ T₂ T₂ T₁
orth₄₉ₗ278 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ278 c k) ⊗ (ω₄₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₉ₗ278 fzero fzero = refl
orth₄₉ₗ278 fzero (fsuc fzero) = refl
hyp₄₉ₗ278 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ278 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ278 = line-bound≡ B₄₉ A₄₉ₗ278 9 refl

--   叶 279: 路径 (12, 9, 8, 6), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ279 : Fin 1 → Fin 3 → Trit
A₄₉ₗ279 fzero = vec₃ T₂ T₁ T₁
orth₄₉ₗ279 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ279 c k) ⊗ (ω₄₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ279 fzero fzero = refl
orth₄₉ₗ279 fzero (fsuc fzero) = refl
hyp₄₉ₗ279 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ279 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ279 = line-bound≡ B₄₉ A₄₉ₗ279 9 refl

--   叶 280: 路径 (12, 9, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ280 : Fin 1 → Fin 1
s₄₉ₗ280 = (λ { fzero → fzero })

--   叶 281: 路径 (12, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ281 : Fin 2 → Fin 1
s₄₉ₗ281 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 282: 路径 (12, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₉ₗ282 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ9 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ282 fzero fzero = refl
orth₄₉ₗ282 fzero (fsuc fzero) = refl
orth₄₉ₗ282 (fsuc fzero) fzero = refl
orth₄₉ₗ282 (fsuc fzero) (fsuc fzero) = refl

--   叶 283: 路径 (12, 10), 选格 [1], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₄₉ₗ283 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₄₉ₚ10 c k) ⊗ (ω₄₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₄₉ₗ283 fzero fzero = refl
orth₄₉ₗ283 (fsuc fzero) fzero = refl

--   叶 284: 路径 (12, 11, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ284 : Fin 2 → Fin 1
s₄₉ₗ284 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 285: 路径 (12, 11, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ285 : Fin 2 → Fin 1
s₄₉ₗ285 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 286: 路径 (12, 11, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ286 : Fin 2 → Fin 1
s₄₉ₗ286 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 287: 路径 (12, 11, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ287 : Fin 1 → Fin 1
s₄₉ₗ287 = (λ { fzero → fzero })

--   叶 288: 路径 (12, 11, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ288 : Fin 1 → Fin 1
s₄₉ₗ288 = (λ { fzero → fzero })

--   叶 289: 路径 (12, 11, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ289 : Fin 2 → Fin 1
s₄₉ₗ289 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 290: 路径 (12, 11, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ290 : Fin 2 → Fin 1
s₄₉ₗ290 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 291: 路径 (12, 11, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ291 : Fin 2 → Fin 1
s₄₉ₗ291 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 292: 路径 (12, 11, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ292 : Fin 1 → Fin 1
s₄₉ₗ292 = (λ { fzero → fzero })

--   叶 293: 路径 (12, 11, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ293 : Fin 1 → Fin 1
s₄₉ₗ293 = (λ { fzero → fzero })

--   叶 294: 路径 (12, 11, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ294 : Fin 2 → Fin 1
s₄₉ₗ294 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 295: 路径 (12, 11, 5), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ295 : Fin 1 → Fin 3 → Trit
A₄₉ₗ295 fzero = vec₃ T₂ T₂ T₁
orth₄₉ₗ295 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ295 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₉ₗ295 fzero fzero = refl
orth₄₉ₗ295 fzero (fsuc fzero) = refl
hyp₄₉ₗ295 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ295 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ295 = line-bound≡ B₄₉ A₄₉ₗ295 9 refl

--   叶 296: 路径 (12, 11, 6), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ296 : Fin 1 → Fin 3 → Trit
A₄₉ₗ296 fzero = vec₃ T₁ T₁ T₁
orth₄₉ₗ296 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ296 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ296 fzero fzero = refl
orth₄₉ₗ296 fzero (fsuc fzero) = refl
hyp₄₉ₗ296 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ296 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ296 = line-bound≡ B₄₉ A₄₉ₗ296 9 refl

--   叶 297: 路径 (12, 11, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ297 : Fin 1 → Fin 1
s₄₉ₗ297 = (λ { fzero → fzero })

--   叶 298: 路径 (12, 11, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ298 : Fin 2 → Fin 1
s₄₉ₗ298 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 299: 路径 (12, 11, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ299 : Fin 2 → Fin 1
s₄₉ₗ299 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 300: 路径 (12, 11, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ300 : Fin 2 → Fin 1
s₄₉ₗ300 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 301: 路径 (12, 11, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ301 : Fin 1 → Fin 1
s₄₉ₗ301 = (λ { fzero → fzero })

--   叶 302: 路径 (12, 11, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ302 : Fin 1 → Fin 1
s₄₉ₗ302 = (λ { fzero → fzero })

--   叶 303: 路径 (12, 11, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ303 : Fin 2 → Fin 1
s₄₉ₗ303 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 304: 路径 (12, 11, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ304 : Fin 2 → Fin 1
s₄₉ₗ304 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 305: 路径 (12, 11, 8, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ305 : Fin 2 → Fin 1
s₄₉ₗ305 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 306: 路径 (12, 11, 8, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ306 : Fin 1 → Fin 1
s₄₉ₗ306 = (λ { fzero → fzero })

--   叶 307: 路径 (12, 11, 8, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ307 : Fin 1 → Fin 1
s₄₉ₗ307 = (λ { fzero → fzero })

--   叶 308: 路径 (12, 11, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ308 : Fin 2 → Fin 1
s₄₉ₗ308 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 309: 路径 (12, 11, 8, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ309 : Fin 1 → Fin 3 → Trit
A₄₉ₗ309 fzero = vec₃ T₂ T₂ T₁
orth₄₉ₗ309 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ309 c k) ⊗ (ω₄₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₉ₗ309 fzero fzero = refl
orth₄₉ₗ309 fzero (fsuc fzero) = refl
hyp₄₉ₗ309 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ309 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ309 = line-bound≡ B₄₉ A₄₉ₗ309 9 refl

--   叶 310: 路径 (12, 11, 8, 6), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ310 : Fin 1 → Fin 3 → Trit
A₄₉ₗ310 fzero = vec₃ T₁ T₁ T₁
orth₄₉ₗ310 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ310 c k) ⊗ (ω₄₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₉ₗ310 fzero fzero = refl
orth₄₉ₗ310 fzero (fsuc fzero) = refl
hyp₄₉ₗ310 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ310 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ310 = line-bound≡ B₄₉ A₄₉ₗ310 9 refl

--   叶 311: 路径 (12, 11, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ311 : Fin 1 → Fin 1
s₄₉ₗ311 = (λ { fzero → fzero })

--   叶 312: 路径 (12, 11, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ312 : Fin 2 → Fin 1
s₄₉ₗ312 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 313: 路径 (12, 11, 9, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ313 : Fin 2 → Fin 1
s₄₉ₗ313 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 314: 路径 (12, 11, 9, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ314 : Fin 2 → Fin 1
s₄₉ₗ314 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 315: 路径 (12, 11, 9, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ315 : Fin 2 → Fin 1
s₄₉ₗ315 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 316: 路径 (12, 11, 9, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ316 : Fin 1 → Fin 1
s₄₉ₗ316 = (λ { fzero → fzero })

--   叶 317: 路径 (12, 11, 9, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ317 : Fin 1 → Fin 1
s₄₉ₗ317 = (λ { fzero → fzero })

--   叶 318: 路径 (12, 11, 9, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ318 : Fin 2 → Fin 1
s₄₉ₗ318 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 319: 路径 (12, 11, 9, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ319 : Fin 2 → Fin 1
s₄₉ₗ319 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 320: 路径 (12, 11, 9, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ320 : Fin 2 → Fin 1
s₄₉ₗ320 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 321: 路径 (12, 11, 9, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ321 : Fin 1 → Fin 1
s₄₉ₗ321 = (λ { fzero → fzero })

--   叶 322: 路径 (12, 11, 9, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ322 : Fin 1 → Fin 1
s₄₉ₗ322 = (λ { fzero → fzero })

--   叶 323: 路径 (12, 11, 9, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ323 : Fin 2 → Fin 1
s₄₉ₗ323 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 324: 路径 (12, 11, 9, 5), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ324 : Fin 1 → Fin 3 → Trit
A₄₉ₗ324 fzero = vec₃ T₂ T₂ T₁
orth₄₉ₗ324 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ324 c k) ⊗ (ω₄₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₉ₗ324 fzero fzero = refl
orth₄₉ₗ324 fzero (fsuc fzero) = refl
hyp₄₉ₗ324 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ324 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ324 = line-bound≡ B₄₉ A₄₉ₗ324 9 refl

--   叶 325: 路径 (12, 11, 9, 6), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ325 : Fin 1 → Fin 3 → Trit
A₄₉ₗ325 fzero = vec₃ T₁ T₁ T₁
orth₄₉ₗ325 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ325 c k) ⊗ (ω₄₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₉ₗ325 fzero fzero = refl
orth₄₉ₗ325 fzero (fsuc fzero) = refl
hyp₄₉ₗ325 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ325 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ325 = line-bound≡ B₄₉ A₄₉ₗ325 9 refl

--   叶 326: 路径 (12, 11, 9, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ326 : Fin 1 → Fin 1
s₄₉ₗ326 = (λ { fzero → fzero })

--   叶 327: 路径 (12, 11, 9, 8, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ327 : Fin 2 → Fin 1
s₄₉ₗ327 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 328: 路径 (12, 11, 9, 8, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ328 : Fin 2 → Fin 1
s₄₉ₗ328 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 329: 路径 (12, 11, 9, 8, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ329 : Fin 2 → Fin 1
s₄₉ₗ329 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 330: 路径 (12, 11, 9, 8, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ330 : Fin 1 → Fin 1
s₄₉ₗ330 = (λ { fzero → fzero })

--   叶 331: 路径 (12, 11, 9, 8, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ331 : Fin 1 → Fin 1
s₄₉ₗ331 = (λ { fzero → fzero })

--   叶 332: 路径 (12, 11, 9, 8, 4, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ332 : Fin 2 → Fin 1
s₄₉ₗ332 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 333: 路径 (12, 11, 9, 8, 4, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ333 : Fin 2 → Fin 1
s₄₉ₗ333 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 334: 路径 (12, 11, 9, 8, 4, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ334 : Fin 2 → Fin 1
s₄₉ₗ334 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 335: 路径 (12, 11, 9, 8, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ335 : Fin 1 → Fin 1
s₄₉ₗ335 = (λ { fzero → fzero })

--   叶 336: 路径 (12, 11, 9, 8, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ336 : Fin 1 → Fin 1
s₄₉ₗ336 = (λ { fzero → fzero })

--   叶 337: 路径 (12, 11, 9, 8, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ337 : Fin 2 → Fin 1
s₄₉ₗ337 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 338: 路径 (12, 11, 9, 8, 5), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ338 : Fin 1 → Fin 3 → Trit
A₄₉ₗ338 fzero = vec₃ T₂ T₂ T₁
orth₄₉ₗ338 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ338 c k) ⊗ (ω₄₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₉ₗ338 fzero fzero = refl
orth₄₉ₗ338 fzero (fsuc fzero) = refl
hyp₄₉ₗ338 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ338 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ338 = line-bound≡ B₄₉ A₄₉ₗ338 9 refl

--   叶 339: 路径 (12, 11, 9, 8, 6), 选格 [1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₉ₗ339 : Fin 1 → Fin 3 → Trit
A₄₉ₗ339 fzero = vec₃ T₁ T₁ T₁
orth₄₉ₗ339 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₉ₗ339 c k) ⊗ (ω₄₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₉ₗ339 fzero fzero = refl
orth₄₉ₗ339 fzero (fsuc fzero) = refl
hyp₄₉ₗ339 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₉ₗ339 c k) ⊗ (T₄₉ k y z))) r → 9 ≤ r
hyp₄₉ₗ339 = line-bound≡ B₄₉ A₄₉ₗ339 9 refl

--   叶 340: 路径 (12, 11, 9, 8, 7), 选格 [4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₉ₗ340 : Fin 1 → Fin 1
s₄₉ₗ340 = (λ { fzero → fzero })

--   叶 341: 路径 (12, 11, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₉ₗ341 : Fin 2 → Fin 1
s₄₉ₗ341 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 342: 路径 (12, 11, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₉ₗ342 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ9 c k) ⊗ (ω₄₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ342 fzero fzero = refl
orth₄₉ₗ342 fzero (fsuc fzero) = refl
orth₄₉ₗ342 (fsuc fzero) fzero = refl
orth₄₉ₗ342 (fsuc fzero) (fsuc fzero) = refl

--   叶 343: 路径 (12, 11, 10), 选格 [2], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₄₉ₗ343 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₄₉ₚ10 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₄₉ₗ343 fzero fzero = refl
orth₄₉ₗ343 (fsuc fzero) fzero = refl

--   叶 344: 路径 (12, 11, 11), 选格 [1, 2], 平面, 块 11; 证书: 轨道 15（flatten, 9）
orth₄₉ₗ344 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ11 c k) ⊗ (ω₄₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ344 fzero fzero = refl
orth₄₉ₗ344 fzero (fsuc fzero) = refl
orth₄₉ₗ344 (fsuc fzero) fzero = refl
orth₄₉ₗ344 (fsuc fzero) (fsuc fzero) = refl

--   叶 345: 路径 (12, 12), 选格 [0, 1], 平面, 块 12; 证书: 轨道 15（flatten, 9）
orth₄₉ₗ345 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₉ₚ12 c k) ⊗ (ω₄₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₉ₗ345 fzero fzero = refl
orth₄₉ₗ345 fzero (fsuc fzero) = refl
orth₄₉ₗ345 (fsuc fzero) fzero = refl
orth₄₉ₗ345 (fsuc fzero) (fsuc fzero) = refl

-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）
tree₄₉ : BT 13 11 3 ω₄₉ (Pos 3) (Out 3) T₄₉ zero ε 13
tree₄₉ = node (s≤s (s≤s z≤n))
  (λ {
    fzero h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
      )
  ; (fsuc fzero) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc fzero)) h → (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ3 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc fzero))) h → (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ4 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ9 (λ { fzero → refl }) ≤-refl)
       , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ8 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₉ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ22 9 hyp₄₉ₚ5 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ20 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ19 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ18 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ17 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ15 (λ { fzero → refl }) ≤-refl)
       , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ14 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ13 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ11 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₉ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ46 9 hyp₄₉ₚ6 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₉ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ45 9 hyp₄₉ₚ5 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ43 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ42 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ41 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ40 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ38 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ37 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ33 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ32 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ31 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ27 (λ { fzero → refl }) ≤-refl)
       , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ26 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ24 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ23 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) h → (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ47 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ73 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ72 (λ { fzero → refl }) ≤-refl)
       , leaf 1 2 A₄₉ₗ71 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ71 9 hyp₄₉ₗ71 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₉ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ70 9 hyp₄₉ₚ5 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ69 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ68 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ67 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ65 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ64 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ63 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ62 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ59 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ58 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ57 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ56 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ55 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ54 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ53 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ52 (λ { fzero → refl }) ≤-refl)
       , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ51 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ50 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ115 9 hyp₄₉ₚ9 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ114 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ113 (λ { fzero → refl }) ≤-refl)
          , leaf 1 2 A₄₉ₗ112 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ112 9 hyp₄₉ₗ112 ≤-refl
          , leaf 1 2 A₄₉ₗ111 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₉ₗ111 9 hyp₄₉ₗ111 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ110 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ109 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ108 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ107 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ106 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ104 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ103 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ101 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ100 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ99 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₉ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ98 9 hyp₄₉ₚ6 ≤-refl
          , leaf 1 2 A₄₉ₗ97 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₉ₗ97 9 hyp₄₉ₗ97 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ96 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ95 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ94 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ93 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ92 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ91 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ90 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ89 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ88 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ87 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ86 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₉ₗ85 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ85 9 hyp₄₉ₗ85 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ83 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ82 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ81 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ78 (λ { fzero → refl }) ≤-refl)
       , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ77 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ75 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ74 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) h → leaf 2 1 A₄₉ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₄₉ₗ116 10 hyp₄₉ₚ10 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₉ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ199 9 hyp₄₉ₚ11 ≤-refl
       , leaf 2 1 A₄₉ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₄₉ₗ198 10 hyp₄₉ₚ10 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ197 9 hyp₄₉ₚ9 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ196 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ195 (λ { fzero → refl }) ≤-refl)
             , leaf 1 2 A₄₉ₗ194 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₉ₗ194 9 hyp₄₉ₗ194 ≤-refl
             , leaf 1 2 A₄₉ₗ193 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₉ₗ193 9 hyp₄₉ₗ193 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ192 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ191 (λ { fzero → refl }) ≤-refl)
                , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ190 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ189 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ188 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ186 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ185 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ184 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ183 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ182 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ181 (λ { fzero → refl }) ≤-refl)
          , leaf 1 2 A₄₉ₗ180 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₉ₗ180 9 hyp₄₉ₗ180 ≤-refl
          , leaf 1 2 A₄₉ₗ179 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ179 9 hyp₄₉ₗ179 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ178 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ177 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ176 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ175 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ174 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ173 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ172 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ171 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ170 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ169 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ168 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ167 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ166 (λ { fzero → refl }) ≤-refl)
          , leaf 1 2 A₄₉ₗ165 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₉ₗ165 9 hyp₄₉ₗ165 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₄₉ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ164 9 hyp₄₉ₚ5 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ163 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ162 (λ { fzero → refl }) ≤-refl)
                , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ161 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ160 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ159 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ158 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ157 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ156 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ155 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ154 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ153 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ152 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ151 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ150 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ149 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ148 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ147 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ146 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ145 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ144 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ143 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ142 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ141 (λ { fzero → refl }) ≤-refl)
       , leaf 1 2 A₄₉ₗ140 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ140 9 hyp₄₉ₗ140 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₉ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ139 9 hyp₄₉ₚ5 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ138 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ137 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ136 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ134 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ133 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ132 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ131 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ130 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ129 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ128 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ127 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ126 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ125 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ124 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ122 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ121 (λ { fzero → refl }) ≤-refl)
       , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ120 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ119 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ118 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₉ₚ12 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ345 9 hyp₄₉ₚ12 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₉ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ344 9 hyp₄₉ₚ11 ≤-refl
          , leaf 2 1 A₄₉ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₄₉ₗ343 10 hyp₄₉ₚ10 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₄₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ342 9 hyp₄₉ₚ9 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ341 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ340 (λ { fzero → refl }) ≤-refl)
                , leaf 1 2 A₄₉ₗ339 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₉ₗ339 9 hyp₄₉ₗ339 ≤-refl
                , leaf 1 2 A₄₉ₗ338 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₉ₗ338 9 hyp₄₉ₗ338 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ337 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ336 (λ { fzero → refl }) ≤-refl)
                   , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ335 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ334 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ333 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ332 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ331 (λ { fzero → refl }) ≤-refl)
                , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ330 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ329 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ328 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ327 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ326 (λ { fzero → refl }) ≤-refl)
             , leaf 1 2 A₄₉ₗ325 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₉ₗ325 9 hyp₄₉ₗ325 ≤-refl
             , leaf 1 2 A₄₉ₗ324 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₉ₗ324 9 hyp₄₉ₗ324 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ323 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ322 (λ { fzero → refl }) ≤-refl)
                , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ321 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ320 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ319 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ318 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ317 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ316 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ315 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ314 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ313 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ312 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ311 (λ { fzero → refl }) ≤-refl)
             , leaf 1 2 A₄₉ₗ310 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₉ₗ310 9 hyp₄₉ₗ310 ≤-refl
             , leaf 1 2 A₄₉ₗ309 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₉ₗ309 9 hyp₄₉ₗ309 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ308 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ307 (λ { fzero → refl }) ≤-refl)
                , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ306 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ305 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ304 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ303 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ302 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ301 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ300 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ299 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ298 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ297 (λ { fzero → refl }) ≤-refl)
          , leaf 1 2 A₄₉ₗ296 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ296 9 hyp₄₉ₗ296 ≤-refl
          , leaf 1 2 A₄₉ₗ295 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₉ₗ295 9 hyp₄₉ₗ295 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ294 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ293 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ292 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ291 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ290 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ289 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ288 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ287 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ286 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ285 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ284 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 2 1 A₄₉ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₄₉ₗ283 10 hyp₄₉ₚ10 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ282 9 hyp₄₉ₚ9 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ281 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ280 (λ { fzero → refl }) ≤-refl)
             , leaf 1 2 A₄₉ₗ279 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ279 9 hyp₄₉ₗ279 ≤-refl
             , leaf 1 2 A₄₉ₗ278 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₉ₗ278 9 hyp₄₉ₗ278 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ277 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ276 (λ { fzero → refl }) ≤-refl)
                , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ275 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ274 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ273 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ272 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ271 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ270 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ269 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ268 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ267 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ266 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₄₉ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ265 9 hyp₄₉ₚ6 ≤-refl
             , leaf 1 2 A₄₉ₗ264 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₉ₗ264 9 hyp₄₉ₗ264 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ263 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ262 (λ { fzero → refl }) ≤-refl)
                , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ261 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ260 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ259 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ258 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ257 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ256 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ255 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ254 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ253 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₉ₗ252 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₉ₗ252 9 hyp₄₉ₗ252 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ251 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ250 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ249 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ248 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ247 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ246 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ245 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ244 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ243 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ242 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ241 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ240 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ239 (λ { fzero → refl }) ≤-refl)
          , leaf 1 2 A₄₉ₗ238 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ238 9 hyp₄₉ₗ238 ≤-refl
          , leaf 1 2 A₄₉ₗ237 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₉ₗ237 9 hyp₄₉ₗ237 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ236 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ235 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ234 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ233 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ232 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ231 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ230 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ229 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ228 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ227 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ226 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ225 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₉ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ224 9 hyp₄₉ₚ6 ≤-refl
          , leaf 1 2 A₄₉ₗ223 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₉ₗ223 9 hyp₄₉ₗ223 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ222 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ221 (λ { fzero → refl }) ≤-refl)
             , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ220 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ219 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ218 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ217 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ216 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ215 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ214 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ213 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ212 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₉ₗ211 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₉ₗ211 9 hyp₄₉ₗ211 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ210 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ209 (λ { fzero → refl }) ≤-refl)
          , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ208 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ207 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ206 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ205 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ204 (λ { fzero → refl }) ≤-refl)
       , (lf₄₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₉ₗ203 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ202 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ201 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₉ₗ200 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  })

-- ★★ 轨道 49 上的张量至少 11 项
V₄₉-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₉) r → 11 ≤ r
V₄₉-bound r ρ = bt-sound ω₄₉ (Pos 3) (Out 3) T₄₉ fzero cov₄₉ tree₄₉ r (rank-ix B₄₉ ρ)
