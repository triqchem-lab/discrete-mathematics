{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy44GF3
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 44, 界 11）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: 305 片叶子（直线 54、平面 251）、200 个内部节点、13 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 1 个）;
--   树里有叶子只选路径的一部分（一般 mask）; mask 的格数分布 {1: 52, 2: 253}; 9 个块用共用的正交性表, 其余逐片写。
--   目标平面: 轨道 7（flatten, 9）; 轨道 9（flatten, 9）; 轨道 12（flatten, 9）; 轨道 14（backtracking, 10）; 轨道 15（flatten, 9）。
--   模块的组织: 305 片叶子, 不超过 1000, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V₄₄-bound 都在这里。
--   理由是编译的峰值内存: 叶子少的条目一个模块就够了, 峰值不大（读数见 PROVEN §三十九）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V₄₄-bound: 轨道 44 上的张量至少 11 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（3398 行）, 不打算手读; 要读的话从 V₄₄-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy44GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₉; V₉-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₂; V₁₂-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₅; V₁₅-bound)

--------------------------------------------------------------------------------
-- §1 轨道 44: 000000100; 002000010; 000020001, 界 11
--------------------------------------------------------------------------------

B₄₄ : Fin 3 → Mat₃
B₄₄ fzero i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))
B₄₄ (fsuc fzero) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₄₄ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

T₄₄ : Fin 3 → Pos 3 → Out 3 → Trit
T₄₄ = ix B₄₄

-- 十三条候选限制到 V 上的泛函
ω₄₄ : Fin 13 → Fin 3 → Trit
ω₄₄ fzero = vec₃ T₀ T₂ T₀
ω₄₄ (fsuc fzero) = vec₃ T₀ T₀ T₂
ω₄₄ (fsuc (fsuc fzero)) = vec₃ T₀ T₂ T₂
ω₄₄ (fsuc (fsuc (fsuc fzero))) = vec₃ T₀ T₁ T₂
ω₄₄ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₁ T₀ T₀
ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₁ T₂ T₀
ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₁ T₁ T₀
ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₁ T₀ T₂
ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₁ T₂ T₂
ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₁ T₁ T₂
ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₁ T₀ T₁
ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₁ T₂ T₁
ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₁ T₁ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₄₄ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₄₄ i k))))
go₄₄ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₄₄ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₂ (ω₄₄ (fsuc fzero)) refl refl refl k))
go₄₄ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₁ (ω₄₄ (fsuc fzero)) refl refl refl k))
go₄₄ T₀ T₁ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₂ (ω₄₄ fzero) refl refl refl k))
go₄₄ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₂ (ω₄₄ (fsuc (fsuc fzero))) refl refl refl k))
go₄₄ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₁ (ω₄₄ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₄₄ T₀ T₂ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₁ (ω₄₄ fzero) refl refl refl k))
go₄₄ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₂ (ω₄₄ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₄₄ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₁ (ω₄₄ (fsuc (fsuc fzero))) refl refl refl k))
go₄₄ T₁ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₁ (ω₄₄ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₄₄ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₁ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₄₄ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₁ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₄₄ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₁ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₄₄ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₁ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₄₄ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₁ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₄₄ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₁ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₄₄ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₁ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₄₄ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₁ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₄₄ T₂ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₂ (ω₄₄ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₄₄ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₂ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₄₄ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₂ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₄₄ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₂ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₄₄ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₂ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₄₄ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₂ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₄₄ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₂ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₄₄ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₂ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₄₄ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₂ (ω₄₄ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))

cov₄₄ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₄₄ i k))))
cov₄₄ a (k , hk) = go₄₄ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 7（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 002202020（无转置）
L₄₄ₚ0 : Mat₃
L₄₄ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₄ₚ0 : Mat₃
R₄₄ₚ0 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₄ₚ0 : Mat₃
L̂₄₄ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₄ₚ0 : Mat₃
R̂₄₄ₚ0 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₄ₚ0 : Fin 2 → Mat₃
C₄₄ₚ0 k = (mm₃ L₄₄ₚ0 (mm₃ (B₇ k) R₄₄ₚ0))
A₄₄ₚ0 : Fin 2 → Fin 3 → Trit
A₄₄ₚ0 fzero = vec₃ T₁ T₀ T₂
A₄₄ₚ0 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₄ₚ0 : ∀ k i j → sumFin (λ l → (A₄₄ₚ0 k l) ⊗ (B₄₄ l i j)) ≡ (C₄₄ₚ0 k i j)
eqA₄₄ₚ0 fzero fzero fzero = refl
eqA₄₄ₚ0 fzero fzero (fsuc fzero) = refl
eqA₄₄ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ0 fzero (fsuc fzero) fzero = refl
eqA₄₄ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ0 (fsuc fzero) fzero fzero = refl
eqA₄₄ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₄ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₄ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₄₄ₚ0 (C₄₄ₚ0 k)) R̂₄₄ₚ0) i j ≡ (B₇ k i j)
eqB₄₄ₚ0 fzero fzero fzero = refl
eqB₄₄ₚ0 fzero fzero (fsuc fzero) = refl
eqB₄₄ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ0 fzero (fsuc fzero) fzero = refl
eqB₄₄ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ0 (fsuc fzero) fzero fzero = refl
eqB₄₄ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₄ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₄ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₄ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₚ0 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₚ0 {r} ρ = V₇-bound r (transport-mat C₄₄ₚ0 L̂₄₄ₚ0 R̂₄₄ₚ0 B₇ eqB₄₄ₚ0 (to-basis C₄₄ₚ0 (leaf-coef B₄₄ A₄₄ₚ0 C₄₄ₚ0 eqA₄₄ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 100 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₄ₚ0 : Fin 1 → Fin 13
Sel₄₄ₚ0 fzero = fzero
o₄₄ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₄ₚ0 q ≡ i)) → sumFin (λ k → (A₄₄ₚ0 c k) ⊗ (ω₄₄ i k)) ≡ T₀
o₄₄ₚ0 fzero .(Sel₄₄ₚ0 fzero) (fzero , refl) = refl
o₄₄ₚ0 (fsuc fzero) .(Sel₄₄ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₄ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₄ₚ0 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₄ (Pos 3) (Out 3) T₄₄ (suc j) p b
lf₄₄ₚ0 pos pos-inj s pick h =
  leaf′ A₄₄ₚ0 pos pos-inj (λ q → Sel₄₄ₚ0 (s q)) pick (λ c q → o₄₄ₚ0 c (Sel₄₄ₚ0 (s q)) (s q , refl)) 9 hyp₄₄ₚ0 h

--   块 1: 目标轨道 7（flatten, 界 9）, 见证 q_l = 010100001, q_t = 000000000, s_r = 020220002（无转置）
L₄₄ₚ1 : Mat₃
L₄₄ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₄ₚ1 : Mat₃
R₄₄ₚ1 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₄ₚ1 : Mat₃
L̂₄₄ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₄ₚ1 : Mat₃
R̂₄₄ₚ1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₄ₚ1 : Fin 2 → Mat₃
C₄₄ₚ1 k = (mm₃ L₄₄ₚ1 (mm₃ (B₇ k) R₄₄ₚ1))
A₄₄ₚ1 : Fin 2 → Fin 3 → Trit
A₄₄ₚ1 fzero = vec₃ T₁ T₂ T₀
A₄₄ₚ1 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₄ₚ1 : ∀ k i j → sumFin (λ l → (A₄₄ₚ1 k l) ⊗ (B₄₄ l i j)) ≡ (C₄₄ₚ1 k i j)
eqA₄₄ₚ1 fzero fzero fzero = refl
eqA₄₄ₚ1 fzero fzero (fsuc fzero) = refl
eqA₄₄ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ1 fzero (fsuc fzero) fzero = refl
eqA₄₄ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ1 (fsuc fzero) fzero fzero = refl
eqA₄₄ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₄ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₄ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₄₄ₚ1 (C₄₄ₚ1 k)) R̂₄₄ₚ1) i j ≡ (B₇ k i j)
eqB₄₄ₚ1 fzero fzero fzero = refl
eqB₄₄ₚ1 fzero fzero (fsuc fzero) = refl
eqB₄₄ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ1 fzero (fsuc fzero) fzero = refl
eqB₄₄ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ1 (fsuc fzero) fzero fzero = refl
eqB₄₄ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₄ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₄ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₄ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₚ1 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₚ1 {r} ρ = V₇-bound r (transport-mat C₄₄ₚ1 L̂₄₄ₚ1 R̂₄₄ₚ1 B₇ eqB₄₄ₚ1 (to-basis C₄₄ₚ1 (leaf-coef B₄₄ A₄₄ₚ1 C₄₄ₚ1 eqA₄₄ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 50 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₄ₚ1 : Fin 1 → Fin 13
Sel₄₄ₚ1 fzero = (fsuc fzero)
o₄₄ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₄ₚ1 q ≡ i)) → sumFin (λ k → (A₄₄ₚ1 c k) ⊗ (ω₄₄ i k)) ≡ T₀
o₄₄ₚ1 fzero .(Sel₄₄ₚ1 fzero) (fzero , refl) = refl
o₄₄ₚ1 (fsuc fzero) .(Sel₄₄ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₄ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₄ₚ1 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₄ (Pos 3) (Out 3) T₄₄ (suc j) p b
lf₄₄ₚ1 pos pos-inj s pick h =
  leaf′ A₄₄ₚ1 pos pos-inj (λ q → Sel₄₄ₚ1 (s q)) pick (λ c q → o₄₄ₚ1 c (Sel₄₄ₚ1 (s q)) (s q , refl)) 9 hyp₄₄ₚ1 h

--   块 2: 目标轨道 12（flatten, 界 9）, 见证 q_l = 101210001, q_t = 000000000, s_r = 200022002（无转置）
L₄₄ₚ2 : Mat₃
L₄₄ₚ2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₄ₚ2 : Mat₃
R₄₄ₚ2 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₄ₚ2 : Mat₃
L̂₄₄ₚ2 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₄ₚ2 : Mat₃
R̂₄₄ₚ2 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₄ₚ2 : Fin 2 → Mat₃
C₄₄ₚ2 k = (mm₃ L₄₄ₚ2 (mm₃ (B₁₂ k) R₄₄ₚ2))
A₄₄ₚ2 : Fin 2 → Fin 3 → Trit
A₄₄ₚ2 fzero = vec₃ T₀ T₂ T₁
A₄₄ₚ2 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₄ₚ2 : ∀ k i j → sumFin (λ l → (A₄₄ₚ2 k l) ⊗ (B₄₄ l i j)) ≡ (C₄₄ₚ2 k i j)
eqA₄₄ₚ2 fzero fzero fzero = refl
eqA₄₄ₚ2 fzero fzero (fsuc fzero) = refl
eqA₄₄ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ2 fzero (fsuc fzero) fzero = refl
eqA₄₄ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ2 (fsuc fzero) fzero fzero = refl
eqA₄₄ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₄ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₄ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₄₄ₚ2 (C₄₄ₚ2 k)) R̂₄₄ₚ2) i j ≡ (B₁₂ k i j)
eqB₄₄ₚ2 fzero fzero fzero = refl
eqB₄₄ₚ2 fzero fzero (fsuc fzero) = refl
eqB₄₄ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ2 fzero (fsuc fzero) fzero = refl
eqB₄₄ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ2 (fsuc fzero) fzero fzero = refl
eqB₄₄ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₄ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₄ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₄ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₚ2 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₚ2 {r} ρ = V₁₂-bound r (transport-mat C₄₄ₚ2 L̂₄₄ₚ2 R̂₄₄ₚ2 B₁₂ eqB₄₄ₚ2 (to-basis C₄₄ₚ2 (leaf-coef B₄₄ A₄₄ₚ2 C₄₄ₚ2 eqA₄₄ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 10 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₄ₚ2 : Fin 1 → Fin 13
Sel₄₄ₚ2 fzero = (fsuc (fsuc fzero))
o₄₄ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₄ₚ2 q ≡ i)) → sumFin (λ k → (A₄₄ₚ2 c k) ⊗ (ω₄₄ i k)) ≡ T₀
o₄₄ₚ2 fzero .(Sel₄₄ₚ2 fzero) (fzero , refl) = refl
o₄₄ₚ2 (fsuc fzero) .(Sel₄₄ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₄ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₄ₚ2 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₄ (Pos 3) (Out 3) T₄₄ (suc j) p b
lf₄₄ₚ2 pos pos-inj s pick h =
  leaf′ A₄₄ₚ2 pos pos-inj (λ q → Sel₄₄ₚ2 (s q)) pick (λ c q → o₄₄ₚ2 c (Sel₄₄ₚ2 (s q)) (s q , refl)) 9 hyp₄₄ₚ2 h

--   块 3: 目标轨道 12（flatten, 界 9）, 见证 q_l = 201210001, q_t = 000000000, s_r = 200021002（无转置）
L₄₄ₚ3 : Mat₃
L₄₄ₚ3 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₄ₚ3 : Mat₃
R₄₄ₚ3 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₄ₚ3 : Mat₃
L̂₄₄ₚ3 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₄ₚ3 : Mat₃
R̂₄₄ₚ3 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₄ₚ3 : Fin 2 → Mat₃
C₄₄ₚ3 k = (mm₃ L₄₄ₚ3 (mm₃ (B₁₂ k) R₄₄ₚ3))
A₄₄ₚ3 : Fin 2 → Fin 3 → Trit
A₄₄ₚ3 fzero = vec₃ T₀ T₁ T₁
A₄₄ₚ3 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₄₄ₚ3 : ∀ k i j → sumFin (λ l → (A₄₄ₚ3 k l) ⊗ (B₄₄ l i j)) ≡ (C₄₄ₚ3 k i j)
eqA₄₄ₚ3 fzero fzero fzero = refl
eqA₄₄ₚ3 fzero fzero (fsuc fzero) = refl
eqA₄₄ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ3 fzero (fsuc fzero) fzero = refl
eqA₄₄ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ3 (fsuc fzero) fzero fzero = refl
eqA₄₄ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₄ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₄ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₄₄ₚ3 (C₄₄ₚ3 k)) R̂₄₄ₚ3) i j ≡ (B₁₂ k i j)
eqB₄₄ₚ3 fzero fzero fzero = refl
eqB₄₄ₚ3 fzero fzero (fsuc fzero) = refl
eqB₄₄ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ3 fzero (fsuc fzero) fzero = refl
eqB₄₄ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ3 (fsuc fzero) fzero fzero = refl
eqB₄₄ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₄ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₄ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₄ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₚ3 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₚ3 {r} ρ = V₁₂-bound r (transport-mat C₄₄ₚ3 L̂₄₄ₚ3 R̂₄₄ₚ3 B₁₂ eqB₄₄ₚ3 (to-basis C₄₄ₚ3 (leaf-coef B₄₄ A₄₄ₚ3 C₄₄ₚ3 eqA₄₄ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 8 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₄ₚ3 : Fin 1 → Fin 13
Sel₄₄ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₄₄ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₄ₚ3 q ≡ i)) → sumFin (λ k → (A₄₄ₚ3 c k) ⊗ (ω₄₄ i k)) ≡ T₀
o₄₄ₚ3 fzero .(Sel₄₄ₚ3 fzero) (fzero , refl) = refl
o₄₄ₚ3 (fsuc fzero) .(Sel₄₄ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₄ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₄ₚ3 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₄ (Pos 3) (Out 3) T₄₄ (suc j) p b
lf₄₄ₚ3 pos pos-inj s pick h =
  leaf′ A₄₄ₚ3 pos pos-inj (λ q → Sel₄₄ₚ3 (s q)) pick (λ c q → o₄₄ₚ3 c (Sel₄₄ₚ3 (s q)) (s q , refl)) 9 hyp₄₄ₚ3 h

--   块 4: 目标轨道 9（flatten, 界 9）, 见证 q_l = 100010001, q_t = 100000000, s_r = 200002020（有转置）
L₄₄ₚ4 : Mat₃
L₄₄ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₄ₚ4 : Mat₃
R₄₄ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₄ₚ4 : Mat₃
L̂₄₄ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₄ₚ4 : Mat₃
R̂₄₄ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₄ₚ4 : Fin 2 → Mat₃
C₄₄ₚ4 k = (tr₃ (mm₃ L₄₄ₚ4 (mm₃ (B₉ k) R₄₄ₚ4)))
A₄₄ₚ4 : Fin 2 → Fin 3 → Trit
A₄₄ₚ4 fzero = vec₃ T₀ T₁ T₀
A₄₄ₚ4 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₄₄ₚ4 : ∀ k i j → sumFin (λ l → (A₄₄ₚ4 k l) ⊗ (B₄₄ l i j)) ≡ (C₄₄ₚ4 k i j)
eqA₄₄ₚ4 fzero fzero fzero = refl
eqA₄₄ₚ4 fzero fzero (fsuc fzero) = refl
eqA₄₄ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ4 fzero (fsuc fzero) fzero = refl
eqA₄₄ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ4 (fsuc fzero) fzero fzero = refl
eqA₄₄ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₄ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₄ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₄₄ₚ4 (tr₃ (C₄₄ₚ4 k))) R̂₄₄ₚ4) i j ≡ (B₉ k i j)
eqB₄₄ₚ4 fzero fzero fzero = refl
eqB₄₄ₚ4 fzero fzero (fsuc fzero) = refl
eqB₄₄ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ4 fzero (fsuc fzero) fzero = refl
eqB₄₄ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ4 (fsuc fzero) fzero fzero = refl
eqB₄₄ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₄ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₄ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₄ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₚ4 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₚ4 {r} ρ = V₉-bound r (transport-matᵀ C₄₄ₚ4 L̂₄₄ₚ4 R̂₄₄ₚ4 B₉ eqB₄₄ₚ4 (to-basis C₄₄ₚ4 (leaf-coef B₄₄ A₄₄ₚ4 C₄₄ₚ4 eqA₄₄ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₄ₚ4 : Fin 1 → Fin 13
Sel₄₄ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₄₄ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₄ₚ4 q ≡ i)) → sumFin (λ k → (A₄₄ₚ4 c k) ⊗ (ω₄₄ i k)) ≡ T₀
o₄₄ₚ4 fzero .(Sel₄₄ₚ4 fzero) (fzero , refl) = refl
o₄₄ₚ4 (fsuc fzero) .(Sel₄₄ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₄ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₄ₚ4 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₄ (Pos 3) (Out 3) T₄₄ (suc j) p b
lf₄₄ₚ4 pos pos-inj s pick h =
  leaf′ A₄₄ₚ4 pos pos-inj (λ q → Sel₄₄ₚ4 (s q)) pick (λ c q → o₄₄ₚ4 c (Sel₄₄ₚ4 (s q)) (s q , refl)) 9 hyp₄₄ₚ4 h

--   块 5: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100001010, q_t = 000000000, s_r = 120200002（无转置）
L₄₄ₚ5 : Mat₃
L₄₄ₚ5 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₄ₚ5 : Mat₃
R₄₄ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₄ₚ5 : Mat₃
L̂₄₄ₚ5 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₄ₚ5 : Mat₃
R̂₄₄ₚ5 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₄ₚ5 : Fin 2 → Mat₃
C₄₄ₚ5 k = (mm₃ L₄₄ₚ5 (mm₃ (B₁₄ k) R₄₄ₚ5))
A₄₄ₚ5 : Fin 2 → Fin 3 → Trit
A₄₄ₚ5 fzero = vec₃ T₂ T₂ T₀
A₄₄ₚ5 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₄₄ₚ5 : ∀ k i j → sumFin (λ l → (A₄₄ₚ5 k l) ⊗ (B₄₄ l i j)) ≡ (C₄₄ₚ5 k i j)
eqA₄₄ₚ5 fzero fzero fzero = refl
eqA₄₄ₚ5 fzero fzero (fsuc fzero) = refl
eqA₄₄ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ5 fzero (fsuc fzero) fzero = refl
eqA₄₄ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ5 (fsuc fzero) fzero fzero = refl
eqA₄₄ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₄ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₄ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₄₄ₚ5 (C₄₄ₚ5 k)) R̂₄₄ₚ5) i j ≡ (B₁₄ k i j)
eqB₄₄ₚ5 fzero fzero fzero = refl
eqB₄₄ₚ5 fzero fzero (fsuc fzero) = refl
eqB₄₄ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ5 fzero (fsuc fzero) fzero = refl
eqB₄₄ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ5 (fsuc fzero) fzero fzero = refl
eqB₄₄ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₄ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₄ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₄ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₚ5 c k) ⊗ (T₄₄ k y z))) r → 10 ≤ r
hyp₄₄ₚ5 {r} ρ = V₁₄-bound r (transport-mat C₄₄ₚ5 L̂₄₄ₚ5 R̂₄₄ₚ5 B₁₄ eqB₄₄ₚ5 (to-basis C₄₄ₚ5 (leaf-coef B₄₄ A₄₄ₚ5 C₄₄ₚ5 eqA₄₄ₚ5 ρ)))

--   这一块的叶子用到的候选编号（升序）[5], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₄ₚ5 : Fin 1 → Fin 13
Sel₄₄ₚ5 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
o₄₄ₚ5 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₄ₚ5 q ≡ i)) → sumFin (λ k → (A₄₄ₚ5 c k) ⊗ (ω₄₄ i k)) ≡ T₀
o₄₄ₚ5 fzero .(Sel₄₄ₚ5 fzero) (fzero , refl) = refl
o₄₄ₚ5 (fsuc fzero) .(Sel₄₄ₚ5 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₄ₚ5 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₄ₚ5 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₄₄ (Pos 3) (Out 3) T₄₄ (suc j) p b
lf₄₄ₚ5 pos pos-inj s pick h =
  leaf′ A₄₄ₚ5 pos pos-inj (λ q → Sel₄₄ₚ5 (s q)) pick (λ c q → o₄₄ₚ5 c (Sel₄₄ₚ5 (s q)) (s q , refl)) 10 hyp₄₄ₚ5 h

--   块 6: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100001010, q_t = 000000000, s_r = 220100002（无转置）
L₄₄ₚ6 : Mat₃
L₄₄ₚ6 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₄ₚ6 : Mat₃
R₄₄ₚ6 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₄ₚ6 : Mat₃
L̂₄₄ₚ6 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₄₄ₚ6 : Mat₃
R̂₄₄ₚ6 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₄ₚ6 : Fin 2 → Mat₃
C₄₄ₚ6 k = (mm₃ L₄₄ₚ6 (mm₃ (B₁₄ k) R₄₄ₚ6))
A₄₄ₚ6 : Fin 2 → Fin 3 → Trit
A₄₄ₚ6 fzero = vec₃ T₁ T₂ T₀
A₄₄ₚ6 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₄₄ₚ6 : ∀ k i j → sumFin (λ l → (A₄₄ₚ6 k l) ⊗ (B₄₄ l i j)) ≡ (C₄₄ₚ6 k i j)
eqA₄₄ₚ6 fzero fzero fzero = refl
eqA₄₄ₚ6 fzero fzero (fsuc fzero) = refl
eqA₄₄ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ6 fzero (fsuc fzero) fzero = refl
eqA₄₄ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ6 (fsuc fzero) fzero fzero = refl
eqA₄₄ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₄ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₄ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₄₄ₚ6 (C₄₄ₚ6 k)) R̂₄₄ₚ6) i j ≡ (B₁₄ k i j)
eqB₄₄ₚ6 fzero fzero fzero = refl
eqB₄₄ₚ6 fzero fzero (fsuc fzero) = refl
eqB₄₄ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ6 fzero (fsuc fzero) fzero = refl
eqB₄₄ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ6 (fsuc fzero) fzero fzero = refl
eqB₄₄ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₄ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₄ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₄ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₚ6 c k) ⊗ (T₄₄ k y z))) r → 10 ≤ r
hyp₄₄ₚ6 {r} ρ = V₁₄-bound r (transport-mat C₄₄ₚ6 L̂₄₄ₚ6 R̂₄₄ₚ6 B₁₄ eqB₄₄ₚ6 (to-basis C₄₄ₚ6 (leaf-coef B₄₄ A₄₄ₚ6 C₄₄ₚ6 eqA₄₄ₚ6 ρ)))

--   这一块的叶子用到的候选编号（升序）[6], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₄ₚ6 : Fin 1 → Fin 13
Sel₄₄ₚ6 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
o₄₄ₚ6 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₄ₚ6 q ≡ i)) → sumFin (λ k → (A₄₄ₚ6 c k) ⊗ (ω₄₄ i k)) ≡ T₀
o₄₄ₚ6 fzero .(Sel₄₄ₚ6 fzero) (fzero , refl) = refl
o₄₄ₚ6 (fsuc fzero) .(Sel₄₄ₚ6 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₄ₚ6 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₄ₚ6 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₄₄ (Pos 3) (Out 3) T₄₄ (suc j) p b
lf₄₄ₚ6 pos pos-inj s pick h =
  leaf′ A₄₄ₚ6 pos pos-inj (λ q → Sel₄₄ₚ6 (s q)) pick (λ c q → o₄₄ₚ6 c (Sel₄₄ₚ6 (s q)) (s q , refl)) 10 hyp₄₄ₚ6 h

--   块 7: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010001100, q_t = 000000000, s_r = 102200020（无转置）
L₄₄ₚ7 : Mat₃
L₄₄ₚ7 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₄ₚ7 : Mat₃
R₄₄ₚ7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₄ₚ7 : Mat₃
L̂₄₄ₚ7 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₄₄ₚ7 : Mat₃
R̂₄₄ₚ7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₄₄ₚ7 : Fin 2 → Mat₃
C₄₄ₚ7 k = (mm₃ L₄₄ₚ7 (mm₃ (B₁₄ k) R₄₄ₚ7))
A₄₄ₚ7 : Fin 2 → Fin 3 → Trit
A₄₄ₚ7 fzero = vec₃ T₂ T₀ T₂
A₄₄ₚ7 (fsuc fzero) = vec₃ T₀ T₁ T₀
eqA₄₄ₚ7 : ∀ k i j → sumFin (λ l → (A₄₄ₚ7 k l) ⊗ (B₄₄ l i j)) ≡ (C₄₄ₚ7 k i j)
eqA₄₄ₚ7 fzero fzero fzero = refl
eqA₄₄ₚ7 fzero fzero (fsuc fzero) = refl
eqA₄₄ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ7 fzero (fsuc fzero) fzero = refl
eqA₄₄ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ7 (fsuc fzero) fzero fzero = refl
eqA₄₄ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₄ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₄ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₄₄ₚ7 (C₄₄ₚ7 k)) R̂₄₄ₚ7) i j ≡ (B₁₄ k i j)
eqB₄₄ₚ7 fzero fzero fzero = refl
eqB₄₄ₚ7 fzero fzero (fsuc fzero) = refl
eqB₄₄ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ7 fzero (fsuc fzero) fzero = refl
eqB₄₄ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ7 (fsuc fzero) fzero fzero = refl
eqB₄₄ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₄ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₄ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₄ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₚ7 c k) ⊗ (T₄₄ k y z))) r → 10 ≤ r
hyp₄₄ₚ7 {r} ρ = V₁₄-bound r (transport-mat C₄₄ₚ7 L̂₄₄ₚ7 R̂₄₄ₚ7 B₁₄ eqB₄₄ₚ7 (to-basis C₄₄ₚ7 (leaf-coef B₄₄ A₄₄ₚ7 C₄₄ₚ7 eqA₄₄ₚ7 ρ)))

--   这一块的叶子用到的候选编号（升序）[7], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₄ₚ7 : Fin 1 → Fin 13
Sel₄₄ₚ7 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
o₄₄ₚ7 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₄ₚ7 q ≡ i)) → sumFin (λ k → (A₄₄ₚ7 c k) ⊗ (ω₄₄ i k)) ≡ T₀
o₄₄ₚ7 fzero .(Sel₄₄ₚ7 fzero) (fzero , refl) = refl
o₄₄ₚ7 (fsuc fzero) .(Sel₄₄ₚ7 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₄ₚ7 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₄ₚ7 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₄₄ (Pos 3) (Out 3) T₄₄ (suc j) p b
lf₄₄ₚ7 pos pos-inj s pick h =
  leaf′ A₄₄ₚ7 pos pos-inj (λ q → Sel₄₄ₚ7 (s q)) pick (λ c q → o₄₄ₚ7 c (Sel₄₄ₚ7 (s q)) (s q , refl)) 10 hyp₄₄ₚ7 h

--   块 8: 目标轨道 15（flatten, 界 9）, 见证 q_l = 011101001, q_t = 000000000, s_r = 200102120（无转置）
L₄₄ₚ8 : Mat₃
L₄₄ₚ8 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₄ₚ8 : Mat₃
R₄₄ₚ8 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₄ₚ8 : Mat₃
L̂₄₄ₚ8 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₄ₚ8 : Mat₃
R̂₄₄ₚ8 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₄ₚ8 : Fin 2 → Mat₃
C₄₄ₚ8 k = (mm₃ L₄₄ₚ8 (mm₃ (B₁₅ k) R₄₄ₚ8))
A₄₄ₚ8 : Fin 2 → Fin 3 → Trit
A₄₄ₚ8 fzero = vec₃ T₀ T₁ T₂
A₄₄ₚ8 (fsuc fzero) = vec₃ T₂ T₀ T₂
eqA₄₄ₚ8 : ∀ k i j → sumFin (λ l → (A₄₄ₚ8 k l) ⊗ (B₄₄ l i j)) ≡ (C₄₄ₚ8 k i j)
eqA₄₄ₚ8 fzero fzero fzero = refl
eqA₄₄ₚ8 fzero fzero (fsuc fzero) = refl
eqA₄₄ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ8 fzero (fsuc fzero) fzero = refl
eqA₄₄ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ8 (fsuc fzero) fzero fzero = refl
eqA₄₄ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₄ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₄ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₄₄ₚ8 (C₄₄ₚ8 k)) R̂₄₄ₚ8) i j ≡ (B₁₅ k i j)
eqB₄₄ₚ8 fzero fzero fzero = refl
eqB₄₄ₚ8 fzero fzero (fsuc fzero) = refl
eqB₄₄ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ8 fzero (fsuc fzero) fzero = refl
eqB₄₄ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ8 (fsuc fzero) fzero fzero = refl
eqB₄₄ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₄ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₄ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₄ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₚ8 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₚ8 {r} ρ = V₁₅-bound r (transport-mat C₄₄ₚ8 L̂₄₄ₚ8 R̂₄₄ₚ8 B₁₅ eqB₄₄ₚ8 (to-basis C₄₄ₚ8 (leaf-coef B₄₄ A₄₄ₚ8 C₄₄ₚ8 eqA₄₄ₚ8 ρ)))

--   这一块的叶子用到的候选编号（升序）[8], 叶子 8 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₄₄ₚ8 : Fin 1 → Fin 13
Sel₄₄ₚ8 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
o₄₄ₚ8 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₄₄ₚ8 q ≡ i)) → sumFin (λ k → (A₄₄ₚ8 c k) ⊗ (ω₄₄ i k)) ≡ T₀
o₄₄ₚ8 fzero .(Sel₄₄ₚ8 fzero) (fzero , refl) = refl
o₄₄ₚ8 (fsuc fzero) .(Sel₄₄ₚ8 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₄₄ₚ8 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₄₄ₚ8 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₄₄ (Pos 3) (Out 3) T₄₄ (suc j) p b
lf₄₄ₚ8 pos pos-inj s pick h =
  leaf′ A₄₄ₚ8 pos pos-inj (λ q → Sel₄₄ₚ8 (s q)) pick (λ c q → o₄₄ₚ8 c (Sel₄₄ₚ8 (s q)) (s q , refl)) 9 hyp₄₄ₚ8 h

--   块 9: 目标轨道 15（flatten, 界 9）, 见证 q_l = 021201001, q_t = 000000000, s_r = 100201220（无转置）
L₄₄ₚ9 : Mat₃
L₄₄ₚ9 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₄ₚ9 : Mat₃
R₄₄ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₄ₚ9 : Mat₃
L̂₄₄ₚ9 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₄ₚ9 : Mat₃
R̂₄₄ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₄ₚ9 : Fin 2 → Mat₃
C₄₄ₚ9 k = (mm₃ L₄₄ₚ9 (mm₃ (B₁₅ k) R₄₄ₚ9))
A₄₄ₚ9 : Fin 2 → Fin 3 → Trit
A₄₄ₚ9 fzero = vec₃ T₀ T₁ T₁
A₄₄ₚ9 (fsuc fzero) = vec₃ T₁ T₀ T₁
eqA₄₄ₚ9 : ∀ k i j → sumFin (λ l → (A₄₄ₚ9 k l) ⊗ (B₄₄ l i j)) ≡ (C₄₄ₚ9 k i j)
eqA₄₄ₚ9 fzero fzero fzero = refl
eqA₄₄ₚ9 fzero fzero (fsuc fzero) = refl
eqA₄₄ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ9 fzero (fsuc fzero) fzero = refl
eqA₄₄ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ9 (fsuc fzero) fzero fzero = refl
eqA₄₄ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₄ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₄ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₄₄ₚ9 (C₄₄ₚ9 k)) R̂₄₄ₚ9) i j ≡ (B₁₅ k i j)
eqB₄₄ₚ9 fzero fzero fzero = refl
eqB₄₄ₚ9 fzero fzero (fsuc fzero) = refl
eqB₄₄ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ9 fzero (fsuc fzero) fzero = refl
eqB₄₄ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ9 (fsuc fzero) fzero fzero = refl
eqB₄₄ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₄ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₄ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₄ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₚ9 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₚ9 {r} ρ = V₁₅-bound r (transport-mat C₄₄ₚ9 L̂₄₄ₚ9 R̂₄₄ₚ9 B₁₅ eqB₄₄ₚ9 (to-basis C₄₄ₚ9 (leaf-coef B₄₄ A₄₄ₚ9 C₄₄ₚ9 eqA₄₄ₚ9 ρ)))


--   块 10: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010001100, q_t = 000000000, s_r = 202100020（无转置）
L₄₄ₚ10 : Mat₃
L₄₄ₚ10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₄₄ₚ10 : Mat₃
R₄₄ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₄ₚ10 : Mat₃
L̂₄₄ₚ10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₄₄ₚ10 : Mat₃
R̂₄₄ₚ10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₄₄ₚ10 : Fin 2 → Mat₃
C₄₄ₚ10 k = (mm₃ L₄₄ₚ10 (mm₃ (B₁₄ k) R₄₄ₚ10))
A₄₄ₚ10 : Fin 2 → Fin 3 → Trit
A₄₄ₚ10 fzero = vec₃ T₁ T₀ T₂
A₄₄ₚ10 (fsuc fzero) = vec₃ T₀ T₁ T₀
eqA₄₄ₚ10 : ∀ k i j → sumFin (λ l → (A₄₄ₚ10 k l) ⊗ (B₄₄ l i j)) ≡ (C₄₄ₚ10 k i j)
eqA₄₄ₚ10 fzero fzero fzero = refl
eqA₄₄ₚ10 fzero fzero (fsuc fzero) = refl
eqA₄₄ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ10 fzero (fsuc fzero) fzero = refl
eqA₄₄ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ10 (fsuc fzero) fzero fzero = refl
eqA₄₄ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₄ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₄ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₄₄ₚ10 (C₄₄ₚ10 k)) R̂₄₄ₚ10) i j ≡ (B₁₄ k i j)
eqB₄₄ₚ10 fzero fzero fzero = refl
eqB₄₄ₚ10 fzero fzero (fsuc fzero) = refl
eqB₄₄ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ10 fzero (fsuc fzero) fzero = refl
eqB₄₄ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ10 (fsuc fzero) fzero fzero = refl
eqB₄₄ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₄ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₄ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₄ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₚ10 c k) ⊗ (T₄₄ k y z))) r → 10 ≤ r
hyp₄₄ₚ10 {r} ρ = V₁₄-bound r (transport-mat C₄₄ₚ10 L̂₄₄ₚ10 R̂₄₄ₚ10 B₁₄ eqB₄₄ₚ10 (to-basis C₄₄ₚ10 (leaf-coef B₄₄ A₄₄ₚ10 C₄₄ₚ10 eqA₄₄ₚ10 ρ)))


--   块 11: 目标轨道 15（flatten, 界 9）, 见证 q_l = 021201001, q_t = 000000000, s_r = 200101120（无转置）
L₄₄ₚ11 : Mat₃
L₄₄ₚ11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₄ₚ11 : Mat₃
R₄₄ₚ11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₄ₚ11 : Mat₃
L̂₄₄ₚ11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₄ₚ11 : Mat₃
R̂₄₄ₚ11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₄ₚ11 : Fin 2 → Mat₃
C₄₄ₚ11 k = (mm₃ L₄₄ₚ11 (mm₃ (B₁₅ k) R₄₄ₚ11))
A₄₄ₚ11 : Fin 2 → Fin 3 → Trit
A₄₄ₚ11 fzero = vec₃ T₀ T₁ T₁
A₄₄ₚ11 (fsuc fzero) = vec₃ T₂ T₀ T₁
eqA₄₄ₚ11 : ∀ k i j → sumFin (λ l → (A₄₄ₚ11 k l) ⊗ (B₄₄ l i j)) ≡ (C₄₄ₚ11 k i j)
eqA₄₄ₚ11 fzero fzero fzero = refl
eqA₄₄ₚ11 fzero fzero (fsuc fzero) = refl
eqA₄₄ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ11 fzero (fsuc fzero) fzero = refl
eqA₄₄ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ11 (fsuc fzero) fzero fzero = refl
eqA₄₄ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₄ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₄ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₄₄ₚ11 (C₄₄ₚ11 k)) R̂₄₄ₚ11) i j ≡ (B₁₅ k i j)
eqB₄₄ₚ11 fzero fzero fzero = refl
eqB₄₄ₚ11 fzero fzero (fsuc fzero) = refl
eqB₄₄ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ11 fzero (fsuc fzero) fzero = refl
eqB₄₄ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ11 (fsuc fzero) fzero fzero = refl
eqB₄₄ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₄ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₄ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₄ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₚ11 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₚ11 {r} ρ = V₁₅-bound r (transport-mat C₄₄ₚ11 L̂₄₄ₚ11 R̂₄₄ₚ11 B₁₅ eqB₄₄ₚ11 (to-basis C₄₄ₚ11 (leaf-coef B₄₄ A₄₄ₚ11 C₄₄ₚ11 eqA₄₄ₚ11 ρ)))


--   块 12: 目标轨道 15（flatten, 界 9）, 见证 q_l = 011101001, q_t = 000000000, s_r = 100202220（无转置）
L₄₄ₚ12 : Mat₃
L₄₄ₚ12 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₄ₚ12 : Mat₃
R₄₄ₚ12 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₄₄ₚ12 : Mat₃
L̂₄₄ₚ12 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₄ₚ12 : Mat₃
R̂₄₄ₚ12 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₄₄ₚ12 : Fin 2 → Mat₃
C₄₄ₚ12 k = (mm₃ L₄₄ₚ12 (mm₃ (B₁₅ k) R₄₄ₚ12))
A₄₄ₚ12 : Fin 2 → Fin 3 → Trit
A₄₄ₚ12 fzero = vec₃ T₀ T₁ T₂
A₄₄ₚ12 (fsuc fzero) = vec₃ T₁ T₀ T₂
eqA₄₄ₚ12 : ∀ k i j → sumFin (λ l → (A₄₄ₚ12 k l) ⊗ (B₄₄ l i j)) ≡ (C₄₄ₚ12 k i j)
eqA₄₄ₚ12 fzero fzero fzero = refl
eqA₄₄ₚ12 fzero fzero (fsuc fzero) = refl
eqA₄₄ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ12 fzero (fsuc fzero) fzero = refl
eqA₄₄ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ12 (fsuc fzero) fzero fzero = refl
eqA₄₄ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₄ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₄ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₄ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₄ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₄ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₄ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₄₄ₚ12 (C₄₄ₚ12 k)) R̂₄₄ₚ12) i j ≡ (B₁₅ k i j)
eqB₄₄ₚ12 fzero fzero fzero = refl
eqB₄₄ₚ12 fzero fzero (fsuc fzero) = refl
eqB₄₄ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ12 fzero (fsuc fzero) fzero = refl
eqB₄₄ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ12 (fsuc fzero) fzero fzero = refl
eqB₄₄ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₄ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₄ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₄ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₄ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₄ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₄ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₄₄ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₚ12 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₚ12 {r} ρ = V₁₅-bound r (transport-mat C₄₄ₚ12 L̂₄₄ₚ12 R̂₄₄ₚ12 B₁₅ eqB₄₄ₚ12 (to-basis C₄₄ₚ12 (leaf-coef B₄₄ A₄₄ₚ12 C₄₄ₚ12 eqA₄₄ₚ12 ρ)))


-- 叶子（305 片: 直线 54、平面 251）: 路径、mask 选中的格（证书从最早的一格数起; 内核的 path-nth 从最新数起, 所以格取 n−1−格）
--   叶 0: 路径 (0, 0), 选格 [0, 1], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ0 : Fin 2 → Fin 1
s₄₄ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1: 路径 (1, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ1 : Fin 2 → Fin 1
s₄₄ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2: 路径 (1, 1), 选格 [0, 1], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ2 : Fin 2 → Fin 1
s₄₄ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 3: 路径 (2, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ3 : Fin 2 → Fin 1
s₄₄ₗ3 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 4: 路径 (2, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ4 : Fin 2 → Fin 1
s₄₄ₗ4 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 5: 路径 (2, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ5 : Fin 2 → Fin 1
s₄₄ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 6: 路径 (2, 2), 选格 [0, 1], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ6 : Fin 2 → Fin 1
s₄₄ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 7: 路径 (3, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ7 : Fin 2 → Fin 1
s₄₄ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 8: 路径 (3, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ8 : Fin 2 → Fin 1
s₄₄ₗ8 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 9: 路径 (3, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ9 : Fin 2 → Fin 1
s₄₄ₗ9 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 10: 路径 (3, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ10 : Fin 2 → Fin 1
s₄₄ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 11: 路径 (3, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ11 : Fin 2 → Fin 1
s₄₄ₗ11 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 12: 路径 (3, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ12 : Fin 2 → Fin 1
s₄₄ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 13: 路径 (3, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ13 : Fin 2 → Fin 1
s₄₄ₗ13 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 14: 路径 (3, 3), 选格 [0, 1], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ14 : Fin 2 → Fin 1
s₄₄ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 15: 路径 (4, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ15 : Fin 2 → Fin 1
s₄₄ₗ15 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 16: 路径 (4, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ16 : Fin 2 → Fin 1
s₄₄ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 17: 路径 (4, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ17 : Fin 2 → Fin 1
s₄₄ₗ17 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 18: 路径 (4, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ18 : Fin 2 → Fin 1
s₄₄ₗ18 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 19: 路径 (4, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ19 : Fin 2 → Fin 1
s₄₄ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 20: 路径 (4, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ20 : Fin 2 → Fin 1
s₄₄ₗ20 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 21: 路径 (4, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ21 : Fin 2 → Fin 1
s₄₄ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 22: 路径 (4, 3, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ22 : Fin 2 → Fin 1
s₄₄ₗ22 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 23: 路径 (4, 3, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ23 : Fin 2 → Fin 1
s₄₄ₗ23 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 24: 路径 (4, 3, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ24 : Fin 2 → Fin 1
s₄₄ₗ24 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 25: 路径 (4, 3, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ25 : Fin 2 → Fin 1
s₄₄ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 26: 路径 (4, 3, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ26 : Fin 2 → Fin 1
s₄₄ₗ26 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 27: 路径 (4, 3, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ27 : Fin 2 → Fin 1
s₄₄ₗ27 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 28: 路径 (4, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ28 : Fin 2 → Fin 1
s₄₄ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 29: 路径 (4, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ29 : Fin 2 → Fin 1
s₄₄ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 30: 路径 (4, 4), 选格 [0, 1], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ30 : Fin 2 → Fin 1
s₄₄ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 31: 路径 (5), 选格 [0], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ31 : Fin 1 → Fin 1
s₄₄ₗ31 = (λ { fzero → fzero })

--   叶 32: 路径 (6), 选格 [0], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ32 : Fin 1 → Fin 1
s₄₄ₗ32 = (λ { fzero → fzero })

--   叶 33: 路径 (7), 选格 [0], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ33 : Fin 1 → Fin 1
s₄₄ₗ33 = (λ { fzero → fzero })

--   叶 34: 路径 (8, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ34 : Fin 2 → Fin 1
s₄₄ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 35: 路径 (8, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ35 : Fin 2 → Fin 1
s₄₄ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 36: 路径 (8, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ36 : Fin 2 → Fin 1
s₄₄ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 37: 路径 (8, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ37 : Fin 2 → Fin 1
s₄₄ₗ37 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 38: 路径 (8, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ38 : Fin 2 → Fin 1
s₄₄ₗ38 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 39: 路径 (8, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ39 : Fin 2 → Fin 1
s₄₄ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 40: 路径 (8, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ40 : Fin 2 → Fin 1
s₄₄ₗ40 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 41: 路径 (8, 3), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ41 : Fin 1 → Fin 3 → Trit
A₄₄ₗ41 fzero = vec₃ T₂ T₁ T₁
orth₄₄ₗ41 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ41 c k) ⊗ (ω₄₄ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ41 fzero fzero = refl
orth₄₄ₗ41 fzero (fsuc fzero) = refl
hyp₄₄ₗ41 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ41 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ41 = line-bound≡ B₄₄ A₄₄ₗ41 9 refl

--   叶 42: 路径 (8, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ42 : Fin 2 → Fin 1
s₄₄ₗ42 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 43: 路径 (8, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ43 : Fin 2 → Fin 1
s₄₄ₗ43 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 44: 路径 (8, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ44 : Fin 2 → Fin 1
s₄₄ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 45: 路径 (8, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ45 : Fin 2 → Fin 1
s₄₄ₗ45 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 46: 路径 (8, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ46 : Fin 2 → Fin 1
s₄₄ₗ46 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 47: 路径 (8, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ47 : Fin 2 → Fin 1
s₄₄ₗ47 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 48: 路径 (8, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ48 : Fin 2 → Fin 1
s₄₄ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 49: 路径 (8, 4, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ49 : Fin 1 → Fin 3 → Trit
A₄₄ₗ49 fzero = vec₃ T₂ T₁ T₁
orth₄₄ₗ49 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ49 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ49 fzero fzero = refl
orth₄₄ₗ49 fzero (fsuc fzero) = refl
hyp₄₄ₗ49 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ49 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ49 = line-bound≡ B₄₄ A₄₄ₗ49 9 refl

--   叶 50: 路径 (8, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ50 : Fin 2 → Fin 1
s₄₄ₗ50 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 51: 路径 (8, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ51 : Fin 1 → Fin 1
s₄₄ₗ51 = (λ { fzero → fzero })

--   叶 52: 路径 (8, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ52 : Fin 1 → Fin 1
s₄₄ₗ52 = (λ { fzero → fzero })

--   叶 53: 路径 (8, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ53 : Fin 1 → Fin 1
s₄₄ₗ53 = (λ { fzero → fzero })

--   叶 54: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ54 : Fin 2 → Fin 1
s₄₄ₗ54 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 55: 路径 (9, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ55 : Fin 2 → Fin 1
s₄₄ₗ55 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 56: 路径 (9, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ56 : Fin 2 → Fin 1
s₄₄ₗ56 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 57: 路径 (9, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ57 : Fin 2 → Fin 1
s₄₄ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 58: 路径 (9, 2), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ58 : Fin 1 → Fin 3 → Trit
A₄₄ₗ58 fzero = vec₃ T₂ T₂ T₁
orth₄₄ₗ58 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ58 c k) ⊗ (ω₄₄ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ58 fzero fzero = refl
orth₄₄ₗ58 fzero (fsuc fzero) = refl
hyp₄₄ₗ58 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ58 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ58 = line-bound≡ B₄₄ A₄₄ₗ58 9 refl

--   叶 59: 路径 (9, 3, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ59 : Fin 2 → Fin 1
s₄₄ₗ59 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 60: 路径 (9, 3, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ60 : Fin 2 → Fin 1
s₄₄ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 61: 路径 (9, 3, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ61 : Fin 2 → Fin 1
s₄₄ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 62: 路径 (9, 3, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ62 : Fin 1 → Fin 3 → Trit
A₄₄ₗ62 fzero = vec₃ T₂ T₂ T₁
orth₄₄ₗ62 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ62 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ62 fzero fzero = refl
orth₄₄ₗ62 fzero (fsuc fzero) = refl
hyp₄₄ₗ62 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ62 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ62 = line-bound≡ B₄₄ A₄₄ₗ62 9 refl

--   叶 63: 路径 (9, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ63 : Fin 2 → Fin 1
s₄₄ₗ63 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 64: 路径 (9, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ64 : Fin 2 → Fin 1
s₄₄ₗ64 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 65: 路径 (9, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ65 : Fin 2 → Fin 1
s₄₄ₗ65 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 66: 路径 (9, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ66 : Fin 2 → Fin 1
s₄₄ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 67: 路径 (9, 4, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ67 : Fin 1 → Fin 3 → Trit
A₄₄ₗ67 fzero = vec₃ T₂ T₂ T₁
orth₄₄ₗ67 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ67 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ67 fzero fzero = refl
orth₄₄ₗ67 fzero (fsuc fzero) = refl
hyp₄₄ₗ67 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ67 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ67 = line-bound≡ B₄₄ A₄₄ₗ67 9 refl

--   叶 68: 路径 (9, 4, 3, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ68 : Fin 2 → Fin 1
s₄₄ₗ68 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 69: 路径 (9, 4, 3, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ69 : Fin 2 → Fin 1
s₄₄ₗ69 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 70: 路径 (9, 4, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ70 : Fin 2 → Fin 1
s₄₄ₗ70 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 71: 路径 (9, 4, 3, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ71 : Fin 1 → Fin 3 → Trit
A₄₄ₗ71 fzero = vec₃ T₂ T₂ T₁
orth₄₄ₗ71 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ71 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ71 fzero fzero = refl
orth₄₄ₗ71 fzero (fsuc fzero) = refl
hyp₄₄ₗ71 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ71 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ71 = line-bound≡ B₄₄ A₄₄ₗ71 9 refl

--   叶 72: 路径 (9, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ72 : Fin 2 → Fin 1
s₄₄ₗ72 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 73: 路径 (9, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ73 : Fin 2 → Fin 1
s₄₄ₗ73 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 74: 路径 (9, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ74 : Fin 1 → Fin 1
s₄₄ₗ74 = (λ { fzero → fzero })

--   叶 75: 路径 (9, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ75 : Fin 1 → Fin 1
s₄₄ₗ75 = (λ { fzero → fzero })

--   叶 76: 路径 (9, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ76 : Fin 1 → Fin 1
s₄₄ₗ76 = (λ { fzero → fzero })

--   叶 77: 路径 (9, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ77 : Fin 2 → Fin 1
s₄₄ₗ77 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 78: 路径 (9, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ78 : Fin 2 → Fin 1
s₄₄ₗ78 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 79: 路径 (9, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ79 : Fin 2 → Fin 1
s₄₄ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 80: 路径 (9, 8, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ80 : Fin 1 → Fin 3 → Trit
A₄₄ₗ80 fzero = vec₃ T₂ T₂ T₁
orth₄₄ₗ80 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ80 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ80 fzero fzero = refl
orth₄₄ₗ80 fzero (fsuc fzero) = refl
hyp₄₄ₗ80 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ80 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ80 = line-bound≡ B₄₄ A₄₄ₗ80 9 refl

--   叶 81: 路径 (9, 8, 3), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ81 : Fin 1 → Fin 3 → Trit
A₄₄ₗ81 fzero = vec₃ T₂ T₁ T₁
orth₄₄ₗ81 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ81 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ81 fzero fzero = refl
orth₄₄ₗ81 fzero (fsuc fzero) = refl
hyp₄₄ₗ81 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ81 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ81 = line-bound≡ B₄₄ A₄₄ₗ81 9 refl

--   叶 82: 路径 (9, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ82 : Fin 2 → Fin 1
s₄₄ₗ82 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 83: 路径 (9, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ83 : Fin 2 → Fin 1
s₄₄ₗ83 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 84: 路径 (9, 8, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ84 : Fin 2 → Fin 1
s₄₄ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 85: 路径 (9, 8, 4, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ85 : Fin 1 → Fin 3 → Trit
A₄₄ₗ85 fzero = vec₃ T₂ T₂ T₁
orth₄₄ₗ85 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ85 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ85 fzero fzero = refl
orth₄₄ₗ85 fzero (fsuc fzero) = refl
hyp₄₄ₗ85 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ85 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ85 = line-bound≡ B₄₄ A₄₄ₗ85 9 refl

--   叶 86: 路径 (9, 8, 4, 3), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ86 : Fin 1 → Fin 3 → Trit
A₄₄ₗ86 fzero = vec₃ T₂ T₁ T₁
orth₄₄ₗ86 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ86 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ86 fzero fzero = refl
orth₄₄ₗ86 fzero (fsuc fzero) = refl
hyp₄₄ₗ86 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ86 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ86 = line-bound≡ B₄₄ A₄₄ₗ86 9 refl

--   叶 87: 路径 (9, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ87 : Fin 2 → Fin 1
s₄₄ₗ87 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 88: 路径 (9, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ88 : Fin 1 → Fin 1
s₄₄ₗ88 = (λ { fzero → fzero })

--   叶 89: 路径 (9, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ89 : Fin 1 → Fin 1
s₄₄ₗ89 = (λ { fzero → fzero })

--   叶 90: 路径 (9, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ90 : Fin 1 → Fin 1
s₄₄ₗ90 = (λ { fzero → fzero })

--   叶 91: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ91 : Fin 2 → Fin 1
s₄₄ₗ91 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 92: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₄ₗ92 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₄ₚ9 c k) ⊗ (ω₄₄ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ92 fzero fzero = refl
orth₄₄ₗ92 fzero (fsuc fzero) = refl
orth₄₄ₗ92 (fsuc fzero) fzero = refl
orth₄₄ₗ92 (fsuc fzero) (fsuc fzero) = refl

--   叶 93: 路径 (10), 选格 [0], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₄₄ₗ93 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₄₄ₚ10 c k) ⊗ (ω₄₄ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₄₄ₗ93 fzero fzero = refl
orth₄₄ₗ93 (fsuc fzero) fzero = refl

--   叶 94: 路径 (11, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ94 : Fin 2 → Fin 1
s₄₄ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 95: 路径 (11, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ95 : Fin 2 → Fin 1
s₄₄ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 96: 路径 (11, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ96 : Fin 2 → Fin 1
s₄₄ₗ96 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 97: 路径 (11, 2), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ97 : Fin 1 → Fin 3 → Trit
A₄₄ₗ97 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ97 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ97 c k) ⊗ (ω₄₄ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ97 fzero fzero = refl
orth₄₄ₗ97 fzero (fsuc fzero) = refl
hyp₄₄ₗ97 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ97 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ97 = line-bound≡ B₄₄ A₄₄ₗ97 9 refl

--   叶 98: 路径 (11, 3, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ98 : Fin 2 → Fin 1
s₄₄ₗ98 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 99: 路径 (11, 3, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ99 : Fin 2 → Fin 1
s₄₄ₗ99 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 100: 路径 (11, 3, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ100 : Fin 2 → Fin 1
s₄₄ₗ100 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 101: 路径 (11, 3, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ101 : Fin 1 → Fin 3 → Trit
A₄₄ₗ101 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ101 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ101 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ101 fzero fzero = refl
orth₄₄ₗ101 fzero (fsuc fzero) = refl
hyp₄₄ₗ101 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ101 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ101 = line-bound≡ B₄₄ A₄₄ₗ101 9 refl

--   叶 102: 路径 (11, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ102 : Fin 2 → Fin 1
s₄₄ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 103: 路径 (11, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ103 : Fin 2 → Fin 1
s₄₄ₗ103 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 104: 路径 (11, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ104 : Fin 2 → Fin 1
s₄₄ₗ104 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 105: 路径 (11, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ105 : Fin 2 → Fin 1
s₄₄ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 106: 路径 (11, 4, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ106 : Fin 1 → Fin 3 → Trit
A₄₄ₗ106 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ106 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ106 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ106 fzero fzero = refl
orth₄₄ₗ106 fzero (fsuc fzero) = refl
hyp₄₄ₗ106 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ106 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ106 = line-bound≡ B₄₄ A₄₄ₗ106 9 refl

--   叶 107: 路径 (11, 4, 3, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ107 : Fin 2 → Fin 1
s₄₄ₗ107 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 108: 路径 (11, 4, 3, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ108 : Fin 2 → Fin 1
s₄₄ₗ108 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 109: 路径 (11, 4, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ109 : Fin 2 → Fin 1
s₄₄ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 110: 路径 (11, 4, 3, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ110 : Fin 1 → Fin 3 → Trit
A₄₄ₗ110 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ110 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ110 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ110 fzero fzero = refl
orth₄₄ₗ110 fzero (fsuc fzero) = refl
hyp₄₄ₗ110 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ110 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ110 = line-bound≡ B₄₄ A₄₄ₗ110 9 refl

--   叶 111: 路径 (11, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ111 : Fin 2 → Fin 1
s₄₄ₗ111 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 112: 路径 (11, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ112 : Fin 2 → Fin 1
s₄₄ₗ112 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 113: 路径 (11, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ113 : Fin 1 → Fin 1
s₄₄ₗ113 = (λ { fzero → fzero })

--   叶 114: 路径 (11, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ114 : Fin 1 → Fin 1
s₄₄ₗ114 = (λ { fzero → fzero })

--   叶 115: 路径 (11, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ115 : Fin 1 → Fin 1
s₄₄ₗ115 = (λ { fzero → fzero })

--   叶 116: 路径 (11, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ116 : Fin 2 → Fin 1
s₄₄ₗ116 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 117: 路径 (11, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ117 : Fin 2 → Fin 1
s₄₄ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 118: 路径 (11, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ118 : Fin 2 → Fin 1
s₄₄ₗ118 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 119: 路径 (11, 8, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ119 : Fin 1 → Fin 3 → Trit
A₄₄ₗ119 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ119 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ119 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ119 fzero fzero = refl
orth₄₄ₗ119 fzero (fsuc fzero) = refl
hyp₄₄ₗ119 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ119 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ119 = line-bound≡ B₄₄ A₄₄ₗ119 9 refl

--   叶 120: 路径 (11, 8, 3), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ120 : Fin 1 → Fin 3 → Trit
A₄₄ₗ120 fzero = vec₃ T₂ T₁ T₁
orth₄₄ₗ120 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ120 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ120 fzero fzero = refl
orth₄₄ₗ120 fzero (fsuc fzero) = refl
hyp₄₄ₗ120 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ120 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ120 = line-bound≡ B₄₄ A₄₄ₗ120 9 refl

--   叶 121: 路径 (11, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ121 : Fin 2 → Fin 1
s₄₄ₗ121 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 122: 路径 (11, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ122 : Fin 2 → Fin 1
s₄₄ₗ122 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 123: 路径 (11, 8, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ123 : Fin 2 → Fin 1
s₄₄ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 124: 路径 (11, 8, 4, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ124 : Fin 1 → Fin 3 → Trit
A₄₄ₗ124 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ124 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ124 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ124 fzero fzero = refl
orth₄₄ₗ124 fzero (fsuc fzero) = refl
hyp₄₄ₗ124 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ124 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ124 = line-bound≡ B₄₄ A₄₄ₗ124 9 refl

--   叶 125: 路径 (11, 8, 4, 3), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ125 : Fin 1 → Fin 3 → Trit
A₄₄ₗ125 fzero = vec₃ T₂ T₁ T₁
orth₄₄ₗ125 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ125 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ125 fzero fzero = refl
orth₄₄ₗ125 fzero (fsuc fzero) = refl
hyp₄₄ₗ125 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ125 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ125 = line-bound≡ B₄₄ A₄₄ₗ125 9 refl

--   叶 126: 路径 (11, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ126 : Fin 2 → Fin 1
s₄₄ₗ126 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 127: 路径 (11, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ127 : Fin 1 → Fin 1
s₄₄ₗ127 = (λ { fzero → fzero })

--   叶 128: 路径 (11, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ128 : Fin 1 → Fin 1
s₄₄ₗ128 = (λ { fzero → fzero })

--   叶 129: 路径 (11, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ129 : Fin 1 → Fin 1
s₄₄ₗ129 = (λ { fzero → fzero })

--   叶 130: 路径 (11, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ130 : Fin 2 → Fin 1
s₄₄ₗ130 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 131: 路径 (11, 9, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ131 : Fin 2 → Fin 1
s₄₄ₗ131 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 132: 路径 (11, 9, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ132 : Fin 2 → Fin 1
s₄₄ₗ132 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 133: 路径 (11, 9, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ133 : Fin 2 → Fin 1
s₄₄ₗ133 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 134: 路径 (11, 9, 2), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ134 : Fin 1 → Fin 3 → Trit
A₄₄ₗ134 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ134 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ134 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ134 fzero fzero = refl
orth₄₄ₗ134 fzero (fsuc fzero) = refl
hyp₄₄ₗ134 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ134 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ134 = line-bound≡ B₄₄ A₄₄ₗ134 9 refl

--   叶 135: 路径 (11, 9, 3, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ135 : Fin 2 → Fin 1
s₄₄ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 136: 路径 (11, 9, 3, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ136 : Fin 2 → Fin 1
s₄₄ₗ136 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 137: 路径 (11, 9, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ137 : Fin 2 → Fin 1
s₄₄ₗ137 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 138: 路径 (11, 9, 3, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ138 : Fin 1 → Fin 3 → Trit
A₄₄ₗ138 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ138 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ138 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ138 fzero fzero = refl
orth₄₄ₗ138 fzero (fsuc fzero) = refl
hyp₄₄ₗ138 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ138 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ138 = line-bound≡ B₄₄ A₄₄ₗ138 9 refl

--   叶 139: 路径 (11, 9, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ139 : Fin 2 → Fin 1
s₄₄ₗ139 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 140: 路径 (11, 9, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ140 : Fin 2 → Fin 1
s₄₄ₗ140 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 141: 路径 (11, 9, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ141 : Fin 2 → Fin 1
s₄₄ₗ141 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 142: 路径 (11, 9, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ142 : Fin 2 → Fin 1
s₄₄ₗ142 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 143: 路径 (11, 9, 4, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ143 : Fin 1 → Fin 3 → Trit
A₄₄ₗ143 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ143 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ143 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ143 fzero fzero = refl
orth₄₄ₗ143 fzero (fsuc fzero) = refl
hyp₄₄ₗ143 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ143 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ143 = line-bound≡ B₄₄ A₄₄ₗ143 9 refl

--   叶 144: 路径 (11, 9, 4, 3, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ144 : Fin 2 → Fin 1
s₄₄ₗ144 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 145: 路径 (11, 9, 4, 3, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ145 : Fin 2 → Fin 1
s₄₄ₗ145 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 146: 路径 (11, 9, 4, 3, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ146 : Fin 2 → Fin 1
s₄₄ₗ146 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 147: 路径 (11, 9, 4, 3, 2), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ147 : Fin 1 → Fin 3 → Trit
A₄₄ₗ147 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ147 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ147 c k) ⊗ (ω₄₄ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₄ₗ147 fzero fzero = refl
orth₄₄ₗ147 fzero (fsuc fzero) = refl
hyp₄₄ₗ147 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ147 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ147 = line-bound≡ B₄₄ A₄₄ₗ147 9 refl

--   叶 148: 路径 (11, 9, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ148 : Fin 2 → Fin 1
s₄₄ₗ148 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 149: 路径 (11, 9, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ149 : Fin 2 → Fin 1
s₄₄ₗ149 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 150: 路径 (11, 9, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ150 : Fin 1 → Fin 1
s₄₄ₗ150 = (λ { fzero → fzero })

--   叶 151: 路径 (11, 9, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ151 : Fin 1 → Fin 1
s₄₄ₗ151 = (λ { fzero → fzero })

--   叶 152: 路径 (11, 9, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ152 : Fin 1 → Fin 1
s₄₄ₗ152 = (λ { fzero → fzero })

--   叶 153: 路径 (11, 9, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ153 : Fin 2 → Fin 1
s₄₄ₗ153 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 154: 路径 (11, 9, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ154 : Fin 2 → Fin 1
s₄₄ₗ154 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 155: 路径 (11, 9, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ155 : Fin 2 → Fin 1
s₄₄ₗ155 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 156: 路径 (11, 9, 8, 2), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ156 : Fin 1 → Fin 3 → Trit
A₄₄ₗ156 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ156 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ156 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ156 fzero fzero = refl
orth₄₄ₗ156 fzero (fsuc fzero) = refl
hyp₄₄ₗ156 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ156 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ156 = line-bound≡ B₄₄ A₄₄ₗ156 9 refl

--   叶 157: 路径 (11, 9, 8, 3), 选格 [2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ157 : Fin 1 → Fin 3 → Trit
A₄₄ₗ157 fzero = vec₃ T₂ T₁ T₁
orth₄₄ₗ157 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ157 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ157 fzero fzero = refl
orth₄₄ₗ157 fzero (fsuc fzero) = refl
hyp₄₄ₗ157 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ157 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ157 = line-bound≡ B₄₄ A₄₄ₗ157 9 refl

--   叶 158: 路径 (11, 9, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ158 : Fin 2 → Fin 1
s₄₄ₗ158 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 159: 路径 (11, 9, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ159 : Fin 2 → Fin 1
s₄₄ₗ159 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 160: 路径 (11, 9, 8, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ160 : Fin 2 → Fin 1
s₄₄ₗ160 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 161: 路径 (11, 9, 8, 4, 2), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ161 : Fin 1 → Fin 3 → Trit
A₄₄ₗ161 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ161 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ161 c k) ⊗ (ω₄₄ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₄ₗ161 fzero fzero = refl
orth₄₄ₗ161 fzero (fsuc fzero) = refl
hyp₄₄ₗ161 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ161 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ161 = line-bound≡ B₄₄ A₄₄ₗ161 9 refl

--   叶 162: 路径 (11, 9, 8, 4, 3), 选格 [2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ162 : Fin 1 → Fin 3 → Trit
A₄₄ₗ162 fzero = vec₃ T₂ T₁ T₁
orth₄₄ₗ162 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ162 c k) ⊗ (ω₄₄ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ162 fzero fzero = refl
orth₄₄ₗ162 fzero (fsuc fzero) = refl
hyp₄₄ₗ162 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ162 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ162 = line-bound≡ B₄₄ A₄₄ₗ162 9 refl

--   叶 163: 路径 (11, 9, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ163 : Fin 2 → Fin 1
s₄₄ₗ163 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 164: 路径 (11, 9, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ164 : Fin 1 → Fin 1
s₄₄ₗ164 = (λ { fzero → fzero })

--   叶 165: 路径 (11, 9, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ165 : Fin 1 → Fin 1
s₄₄ₗ165 = (λ { fzero → fzero })

--   叶 166: 路径 (11, 9, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ166 : Fin 1 → Fin 1
s₄₄ₗ166 = (λ { fzero → fzero })

--   叶 167: 路径 (11, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ167 : Fin 2 → Fin 1
s₄₄ₗ167 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 168: 路径 (11, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₄ₗ168 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₄ₚ9 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ168 fzero fzero = refl
orth₄₄ₗ168 fzero (fsuc fzero) = refl
orth₄₄ₗ168 (fsuc fzero) fzero = refl
orth₄₄ₗ168 (fsuc fzero) (fsuc fzero) = refl

--   叶 169: 路径 (11, 10), 选格 [1], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₄₄ₗ169 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₄₄ₚ10 c k) ⊗ (ω₄₄ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₄₄ₗ169 fzero fzero = refl
orth₄₄ₗ169 (fsuc fzero) fzero = refl

--   叶 170: 路径 (11, 11), 选格 [0, 1], 平面, 块 11; 证书: 轨道 15（flatten, 9）
orth₄₄ₗ170 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₄ₚ11 c k) ⊗ (ω₄₄ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ170 fzero fzero = refl
orth₄₄ₗ170 fzero (fsuc fzero) = refl
orth₄₄ₗ170 (fsuc fzero) fzero = refl
orth₄₄ₗ170 (fsuc fzero) (fsuc fzero) = refl

--   叶 171: 路径 (12, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ171 : Fin 2 → Fin 1
s₄₄ₗ171 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 172: 路径 (12, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ172 : Fin 2 → Fin 1
s₄₄ₗ172 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 173: 路径 (12, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ173 : Fin 2 → Fin 1
s₄₄ₗ173 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 174: 路径 (12, 2, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ174 : Fin 2 → Fin 1
s₄₄ₗ174 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 175: 路径 (12, 2, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ175 : Fin 2 → Fin 1
s₄₄ₗ175 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 176: 路径 (12, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ176 : Fin 2 → Fin 1
s₄₄ₗ176 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 177: 路径 (12, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ177 : Fin 2 → Fin 1
s₄₄ₗ177 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 178: 路径 (12, 3), 选格 [0, 1], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ178 : Fin 1 → Fin 3 → Trit
A₄₄ₗ178 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ178 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ178 c k) ⊗ (ω₄₄ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ178 fzero fzero = refl
orth₄₄ₗ178 fzero (fsuc fzero) = refl
hyp₄₄ₗ178 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ178 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ178 = line-bound≡ B₄₄ A₄₄ₗ178 9 refl

--   叶 179: 路径 (12, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ179 : Fin 2 → Fin 1
s₄₄ₗ179 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 180: 路径 (12, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ180 : Fin 2 → Fin 1
s₄₄ₗ180 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 181: 路径 (12, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ181 : Fin 2 → Fin 1
s₄₄ₗ181 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 182: 路径 (12, 4, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ182 : Fin 2 → Fin 1
s₄₄ₗ182 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 183: 路径 (12, 4, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ183 : Fin 2 → Fin 1
s₄₄ₗ183 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 184: 路径 (12, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ184 : Fin 2 → Fin 1
s₄₄ₗ184 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 185: 路径 (12, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ185 : Fin 2 → Fin 1
s₄₄ₗ185 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 186: 路径 (12, 4, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ186 : Fin 1 → Fin 3 → Trit
A₄₄ₗ186 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ186 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ186 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ186 fzero fzero = refl
orth₄₄ₗ186 fzero (fsuc fzero) = refl
hyp₄₄ₗ186 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ186 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ186 = line-bound≡ B₄₄ A₄₄ₗ186 9 refl

--   叶 187: 路径 (12, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ187 : Fin 2 → Fin 1
s₄₄ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 188: 路径 (12, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ188 : Fin 1 → Fin 1
s₄₄ₗ188 = (λ { fzero → fzero })

--   叶 189: 路径 (12, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ189 : Fin 1 → Fin 1
s₄₄ₗ189 = (λ { fzero → fzero })

--   叶 190: 路径 (12, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ190 : Fin 1 → Fin 1
s₄₄ₗ190 = (λ { fzero → fzero })

--   叶 191: 路径 (12, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ191 : Fin 2 → Fin 1
s₄₄ₗ191 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 192: 路径 (12, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ192 : Fin 2 → Fin 1
s₄₄ₗ192 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 193: 路径 (12, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ193 : Fin 2 → Fin 1
s₄₄ₗ193 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 194: 路径 (12, 8, 2, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ194 : Fin 2 → Fin 1
s₄₄ₗ194 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 195: 路径 (12, 8, 2, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ195 : Fin 2 → Fin 1
s₄₄ₗ195 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 196: 路径 (12, 8, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ196 : Fin 2 → Fin 1
s₄₄ₗ196 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 197: 路径 (12, 8, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ197 : Fin 2 → Fin 1
s₄₄ₗ197 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 198: 路径 (12, 8, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ198 : Fin 1 → Fin 3 → Trit
A₄₄ₗ198 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ198 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ198 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ198 fzero fzero = refl
orth₄₄ₗ198 fzero (fsuc fzero) = refl
hyp₄₄ₗ198 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ198 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ198 = line-bound≡ B₄₄ A₄₄ₗ198 9 refl

--   叶 199: 路径 (12, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ199 : Fin 2 → Fin 1
s₄₄ₗ199 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 200: 路径 (12, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ200 : Fin 2 → Fin 1
s₄₄ₗ200 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 201: 路径 (12, 8, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ201 : Fin 2 → Fin 1
s₄₄ₗ201 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 202: 路径 (12, 8, 4, 2, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ202 : Fin 2 → Fin 1
s₄₄ₗ202 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 203: 路径 (12, 8, 4, 2, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ203 : Fin 2 → Fin 1
s₄₄ₗ203 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 204: 路径 (12, 8, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ204 : Fin 2 → Fin 1
s₄₄ₗ204 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 205: 路径 (12, 8, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ205 : Fin 2 → Fin 1
s₄₄ₗ205 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 206: 路径 (12, 8, 4, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ206 : Fin 1 → Fin 3 → Trit
A₄₄ₗ206 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ206 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ206 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ206 fzero fzero = refl
orth₄₄ₗ206 fzero (fsuc fzero) = refl
hyp₄₄ₗ206 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ206 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ206 = line-bound≡ B₄₄ A₄₄ₗ206 9 refl

--   叶 207: 路径 (12, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ207 : Fin 2 → Fin 1
s₄₄ₗ207 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 208: 路径 (12, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ208 : Fin 1 → Fin 1
s₄₄ₗ208 = (λ { fzero → fzero })

--   叶 209: 路径 (12, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ209 : Fin 1 → Fin 1
s₄₄ₗ209 = (λ { fzero → fzero })

--   叶 210: 路径 (12, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ210 : Fin 1 → Fin 1
s₄₄ₗ210 = (λ { fzero → fzero })

--   叶 211: 路径 (12, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ211 : Fin 2 → Fin 1
s₄₄ₗ211 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 212: 路径 (12, 9, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ212 : Fin 2 → Fin 1
s₄₄ₗ212 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 213: 路径 (12, 9, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ213 : Fin 2 → Fin 1
s₄₄ₗ213 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 214: 路径 (12, 9, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ214 : Fin 2 → Fin 1
s₄₄ₗ214 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 215: 路径 (12, 9, 2), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ215 : Fin 1 → Fin 3 → Trit
A₄₄ₗ215 fzero = vec₃ T₂ T₂ T₁
orth₄₄ₗ215 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ215 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ215 fzero fzero = refl
orth₄₄ₗ215 fzero (fsuc fzero) = refl
hyp₄₄ₗ215 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ215 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ215 = line-bound≡ B₄₄ A₄₄ₗ215 9 refl

--   叶 216: 路径 (12, 9, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ216 : Fin 1 → Fin 3 → Trit
A₄₄ₗ216 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ216 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ216 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ216 fzero fzero = refl
orth₄₄ₗ216 fzero (fsuc fzero) = refl
hyp₄₄ₗ216 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ216 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ216 = line-bound≡ B₄₄ A₄₄ₗ216 9 refl

--   叶 217: 路径 (12, 9, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ217 : Fin 2 → Fin 1
s₄₄ₗ217 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 218: 路径 (12, 9, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ218 : Fin 2 → Fin 1
s₄₄ₗ218 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 219: 路径 (12, 9, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ219 : Fin 2 → Fin 1
s₄₄ₗ219 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 220: 路径 (12, 9, 4, 2), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ220 : Fin 1 → Fin 3 → Trit
A₄₄ₗ220 fzero = vec₃ T₂ T₂ T₁
orth₄₄ₗ220 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ220 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ220 fzero fzero = refl
orth₄₄ₗ220 fzero (fsuc fzero) = refl
hyp₄₄ₗ220 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ220 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ220 = line-bound≡ B₄₄ A₄₄ₗ220 9 refl

--   叶 221: 路径 (12, 9, 4, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ221 : Fin 1 → Fin 3 → Trit
A₄₄ₗ221 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ221 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ221 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ221 fzero fzero = refl
orth₄₄ₗ221 fzero (fsuc fzero) = refl
hyp₄₄ₗ221 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ221 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ221 = line-bound≡ B₄₄ A₄₄ₗ221 9 refl

--   叶 222: 路径 (12, 9, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ222 : Fin 2 → Fin 1
s₄₄ₗ222 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 223: 路径 (12, 9, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ223 : Fin 1 → Fin 1
s₄₄ₗ223 = (λ { fzero → fzero })

--   叶 224: 路径 (12, 9, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ224 : Fin 1 → Fin 1
s₄₄ₗ224 = (λ { fzero → fzero })

--   叶 225: 路径 (12, 9, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ225 : Fin 1 → Fin 1
s₄₄ₗ225 = (λ { fzero → fzero })

--   叶 226: 路径 (12, 9, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ226 : Fin 2 → Fin 1
s₄₄ₗ226 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 227: 路径 (12, 9, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ227 : Fin 2 → Fin 1
s₄₄ₗ227 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 228: 路径 (12, 9, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ228 : Fin 2 → Fin 1
s₄₄ₗ228 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 229: 路径 (12, 9, 8, 2), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ229 : Fin 1 → Fin 3 → Trit
A₄₄ₗ229 fzero = vec₃ T₂ T₂ T₁
orth₄₄ₗ229 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ229 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ229 fzero fzero = refl
orth₄₄ₗ229 fzero (fsuc fzero) = refl
hyp₄₄ₗ229 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ229 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ229 = line-bound≡ B₄₄ A₄₄ₗ229 9 refl

--   叶 230: 路径 (12, 9, 8, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ230 : Fin 1 → Fin 3 → Trit
A₄₄ₗ230 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ230 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ230 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ230 fzero fzero = refl
orth₄₄ₗ230 fzero (fsuc fzero) = refl
hyp₄₄ₗ230 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ230 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ230 = line-bound≡ B₄₄ A₄₄ₗ230 9 refl

--   叶 231: 路径 (12, 9, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ231 : Fin 2 → Fin 1
s₄₄ₗ231 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 232: 路径 (12, 9, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ232 : Fin 2 → Fin 1
s₄₄ₗ232 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 233: 路径 (12, 9, 8, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ233 : Fin 2 → Fin 1
s₄₄ₗ233 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 234: 路径 (12, 9, 8, 4, 2), 选格 [1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ234 : Fin 1 → Fin 3 → Trit
A₄₄ₗ234 fzero = vec₃ T₂ T₂ T₁
orth₄₄ₗ234 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ234 c k) ⊗ (ω₄₄ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ234 fzero fzero = refl
orth₄₄ₗ234 fzero (fsuc fzero) = refl
hyp₄₄ₗ234 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ234 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ234 = line-bound≡ B₄₄ A₄₄ₗ234 9 refl

--   叶 235: 路径 (12, 9, 8, 4, 3), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ235 : Fin 1 → Fin 3 → Trit
A₄₄ₗ235 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ235 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ235 c k) ⊗ (ω₄₄ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₄ₗ235 fzero fzero = refl
orth₄₄ₗ235 fzero (fsuc fzero) = refl
hyp₄₄ₗ235 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ235 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ235 = line-bound≡ B₄₄ A₄₄ₗ235 9 refl

--   叶 236: 路径 (12, 9, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ236 : Fin 2 → Fin 1
s₄₄ₗ236 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 237: 路径 (12, 9, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ237 : Fin 1 → Fin 1
s₄₄ₗ237 = (λ { fzero → fzero })

--   叶 238: 路径 (12, 9, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ238 : Fin 1 → Fin 1
s₄₄ₗ238 = (λ { fzero → fzero })

--   叶 239: 路径 (12, 9, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ239 : Fin 1 → Fin 1
s₄₄ₗ239 = (λ { fzero → fzero })

--   叶 240: 路径 (12, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ240 : Fin 2 → Fin 1
s₄₄ₗ240 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 241: 路径 (12, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₄ₗ241 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₄ₚ9 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ241 fzero fzero = refl
orth₄₄ₗ241 fzero (fsuc fzero) = refl
orth₄₄ₗ241 (fsuc fzero) fzero = refl
orth₄₄ₗ241 (fsuc fzero) (fsuc fzero) = refl

--   叶 242: 路径 (12, 10), 选格 [1], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₄₄ₗ242 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₄₄ₚ10 c k) ⊗ (ω₄₄ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₄₄ₗ242 fzero fzero = refl
orth₄₄ₗ242 (fsuc fzero) fzero = refl

--   叶 243: 路径 (12, 11, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ243 : Fin 2 → Fin 1
s₄₄ₗ243 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 244: 路径 (12, 11, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ244 : Fin 2 → Fin 1
s₄₄ₗ244 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 245: 路径 (12, 11, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ245 : Fin 2 → Fin 1
s₄₄ₗ245 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 246: 路径 (12, 11, 2), 选格 [1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ246 : Fin 1 → Fin 3 → Trit
A₄₄ₗ246 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ246 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ246 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ246 fzero fzero = refl
orth₄₄ₗ246 fzero (fsuc fzero) = refl
hyp₄₄ₗ246 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ246 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ246 = line-bound≡ B₄₄ A₄₄ₗ246 9 refl

--   叶 247: 路径 (12, 11, 3), 选格 [0, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ247 : Fin 1 → Fin 3 → Trit
A₄₄ₗ247 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ247 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ247 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ247 fzero fzero = refl
orth₄₄ₗ247 fzero (fsuc fzero) = refl
hyp₄₄ₗ247 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ247 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ247 = line-bound≡ B₄₄ A₄₄ₗ247 9 refl

--   叶 248: 路径 (12, 11, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ248 : Fin 2 → Fin 1
s₄₄ₗ248 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 249: 路径 (12, 11, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ249 : Fin 2 → Fin 1
s₄₄ₗ249 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 250: 路径 (12, 11, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ250 : Fin 2 → Fin 1
s₄₄ₗ250 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 251: 路径 (12, 11, 4, 2), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ251 : Fin 1 → Fin 3 → Trit
A₄₄ₗ251 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ251 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ251 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ251 fzero fzero = refl
orth₄₄ₗ251 fzero (fsuc fzero) = refl
hyp₄₄ₗ251 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ251 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ251 = line-bound≡ B₄₄ A₄₄ₗ251 9 refl

--   叶 252: 路径 (12, 11, 4, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ252 : Fin 1 → Fin 3 → Trit
A₄₄ₗ252 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ252 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ252 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ252 fzero fzero = refl
orth₄₄ₗ252 fzero (fsuc fzero) = refl
hyp₄₄ₗ252 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ252 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ252 = line-bound≡ B₄₄ A₄₄ₗ252 9 refl

--   叶 253: 路径 (12, 11, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ253 : Fin 2 → Fin 1
s₄₄ₗ253 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 254: 路径 (12, 11, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ254 : Fin 1 → Fin 1
s₄₄ₗ254 = (λ { fzero → fzero })

--   叶 255: 路径 (12, 11, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ255 : Fin 1 → Fin 1
s₄₄ₗ255 = (λ { fzero → fzero })

--   叶 256: 路径 (12, 11, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ256 : Fin 1 → Fin 1
s₄₄ₗ256 = (λ { fzero → fzero })

--   叶 257: 路径 (12, 11, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ257 : Fin 2 → Fin 1
s₄₄ₗ257 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 258: 路径 (12, 11, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ258 : Fin 2 → Fin 1
s₄₄ₗ258 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 259: 路径 (12, 11, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ259 : Fin 2 → Fin 1
s₄₄ₗ259 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 260: 路径 (12, 11, 8, 2), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ260 : Fin 1 → Fin 3 → Trit
A₄₄ₗ260 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ260 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ260 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ260 fzero fzero = refl
orth₄₄ₗ260 fzero (fsuc fzero) = refl
hyp₄₄ₗ260 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ260 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ260 = line-bound≡ B₄₄ A₄₄ₗ260 9 refl

--   叶 261: 路径 (12, 11, 8, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ261 : Fin 1 → Fin 3 → Trit
A₄₄ₗ261 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ261 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ261 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ261 fzero fzero = refl
orth₄₄ₗ261 fzero (fsuc fzero) = refl
hyp₄₄ₗ261 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ261 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ261 = line-bound≡ B₄₄ A₄₄ₗ261 9 refl

--   叶 262: 路径 (12, 11, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ262 : Fin 2 → Fin 1
s₄₄ₗ262 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 263: 路径 (12, 11, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ263 : Fin 2 → Fin 1
s₄₄ₗ263 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 264: 路径 (12, 11, 8, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ264 : Fin 2 → Fin 1
s₄₄ₗ264 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 265: 路径 (12, 11, 8, 4, 2), 选格 [1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ265 : Fin 1 → Fin 3 → Trit
A₄₄ₗ265 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ265 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ265 c k) ⊗ (ω₄₄ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ265 fzero fzero = refl
orth₄₄ₗ265 fzero (fsuc fzero) = refl
hyp₄₄ₗ265 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ265 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ265 = line-bound≡ B₄₄ A₄₄ₗ265 9 refl

--   叶 266: 路径 (12, 11, 8, 4, 3), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ266 : Fin 1 → Fin 3 → Trit
A₄₄ₗ266 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ266 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ266 c k) ⊗ (ω₄₄ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₄ₗ266 fzero fzero = refl
orth₄₄ₗ266 fzero (fsuc fzero) = refl
hyp₄₄ₗ266 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ266 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ266 = line-bound≡ B₄₄ A₄₄ₗ266 9 refl

--   叶 267: 路径 (12, 11, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ267 : Fin 2 → Fin 1
s₄₄ₗ267 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 268: 路径 (12, 11, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ268 : Fin 1 → Fin 1
s₄₄ₗ268 = (λ { fzero → fzero })

--   叶 269: 路径 (12, 11, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ269 : Fin 1 → Fin 1
s₄₄ₗ269 = (λ { fzero → fzero })

--   叶 270: 路径 (12, 11, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ270 : Fin 1 → Fin 1
s₄₄ₗ270 = (λ { fzero → fzero })

--   叶 271: 路径 (12, 11, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ271 : Fin 2 → Fin 1
s₄₄ₗ271 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 272: 路径 (12, 11, 9, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ272 : Fin 2 → Fin 1
s₄₄ₗ272 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 273: 路径 (12, 11, 9, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ273 : Fin 2 → Fin 1
s₄₄ₗ273 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 274: 路径 (12, 11, 9, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ274 : Fin 2 → Fin 1
s₄₄ₗ274 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 275: 路径 (12, 11, 9, 2), 选格 [1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ275 : Fin 1 → Fin 3 → Trit
A₄₄ₗ275 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ275 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ275 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ275 fzero fzero = refl
orth₄₄ₗ275 fzero (fsuc fzero) = refl
hyp₄₄ₗ275 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ275 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ275 = line-bound≡ B₄₄ A₄₄ₗ275 9 refl

--   叶 276: 路径 (12, 11, 9, 3), 选格 [0, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ276 : Fin 1 → Fin 3 → Trit
A₄₄ₗ276 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ276 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ276 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ276 fzero fzero = refl
orth₄₄ₗ276 fzero (fsuc fzero) = refl
hyp₄₄ₗ276 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ276 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ276 = line-bound≡ B₄₄ A₄₄ₗ276 9 refl

--   叶 277: 路径 (12, 11, 9, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ277 : Fin 2 → Fin 1
s₄₄ₗ277 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 278: 路径 (12, 11, 9, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ278 : Fin 2 → Fin 1
s₄₄ₗ278 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 279: 路径 (12, 11, 9, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ279 : Fin 2 → Fin 1
s₄₄ₗ279 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 280: 路径 (12, 11, 9, 4, 2), 选格 [1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ280 : Fin 1 → Fin 3 → Trit
A₄₄ₗ280 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ280 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ280 c k) ⊗ (ω₄₄ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ280 fzero fzero = refl
orth₄₄ₗ280 fzero (fsuc fzero) = refl
hyp₄₄ₗ280 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ280 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ280 = line-bound≡ B₄₄ A₄₄ₗ280 9 refl

--   叶 281: 路径 (12, 11, 9, 4, 3), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ281 : Fin 1 → Fin 3 → Trit
A₄₄ₗ281 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ281 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ281 c k) ⊗ (ω₄₄ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₄ₗ281 fzero fzero = refl
orth₄₄ₗ281 fzero (fsuc fzero) = refl
hyp₄₄ₗ281 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ281 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ281 = line-bound≡ B₄₄ A₄₄ₗ281 9 refl

--   叶 282: 路径 (12, 11, 9, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ282 : Fin 2 → Fin 1
s₄₄ₗ282 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 283: 路径 (12, 11, 9, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ283 : Fin 1 → Fin 1
s₄₄ₗ283 = (λ { fzero → fzero })

--   叶 284: 路径 (12, 11, 9, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ284 : Fin 1 → Fin 1
s₄₄ₗ284 = (λ { fzero → fzero })

--   叶 285: 路径 (12, 11, 9, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ285 : Fin 1 → Fin 1
s₄₄ₗ285 = (λ { fzero → fzero })

--   叶 286: 路径 (12, 11, 9, 8, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ286 : Fin 2 → Fin 1
s₄₄ₗ286 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 287: 路径 (12, 11, 9, 8, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ287 : Fin 2 → Fin 1
s₄₄ₗ287 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 288: 路径 (12, 11, 9, 8, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ288 : Fin 2 → Fin 1
s₄₄ₗ288 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 289: 路径 (12, 11, 9, 8, 2), 选格 [1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ289 : Fin 1 → Fin 3 → Trit
A₄₄ₗ289 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ289 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ289 c k) ⊗ (ω₄₄ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₄ₗ289 fzero fzero = refl
orth₄₄ₗ289 fzero (fsuc fzero) = refl
hyp₄₄ₗ289 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ289 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ289 = line-bound≡ B₄₄ A₄₄ₗ289 9 refl

--   叶 290: 路径 (12, 11, 9, 8, 3), 选格 [0, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ290 : Fin 1 → Fin 3 → Trit
A₄₄ₗ290 fzero = vec₃ T₁ T₁ T₁
orth₄₄ₗ290 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ290 c k) ⊗ (ω₄₄ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₄ₗ290 fzero fzero = refl
orth₄₄ₗ290 fzero (fsuc fzero) = refl
hyp₄₄ₗ290 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ290 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ290 = line-bound≡ B₄₄ A₄₄ₗ290 9 refl

--   叶 291: 路径 (12, 11, 9, 8, 4, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ291 : Fin 2 → Fin 1
s₄₄ₗ291 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 292: 路径 (12, 11, 9, 8, 4, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ292 : Fin 2 → Fin 1
s₄₄ₗ292 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 293: 路径 (12, 11, 9, 8, 4, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ293 : Fin 2 → Fin 1
s₄₄ₗ293 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 294: 路径 (12, 11, 9, 8, 4, 2), 选格 [1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ294 : Fin 1 → Fin 3 → Trit
A₄₄ₗ294 fzero = vec₃ T₁ T₂ T₁
orth₄₄ₗ294 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ294 c k) ⊗ (ω₄₄ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₄ₗ294 fzero fzero = refl
orth₄₄ₗ294 fzero (fsuc fzero) = refl
hyp₄₄ₗ294 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ294 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ294 = line-bound≡ B₄₄ A₄₄ₗ294 9 refl

--   叶 295: 路径 (12, 11, 9, 8, 4, 3), 选格 [3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₄ₗ295 : Fin 1 → Fin 3 → Trit
A₄₄ₗ295 fzero = vec₃ T₂ T₁ T₁
orth₄₄ₗ295 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₄₄ₗ295 c k) ⊗ (ω₄₄ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₂ (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₄ₗ295 fzero fzero = refl
orth₄₄ₗ295 fzero (fsuc fzero) = refl
hyp₄₄ₗ295 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₄ₗ295 c k) ⊗ (T₄₄ k y z))) r → 9 ≤ r
hyp₄₄ₗ295 = line-bound≡ B₄₄ A₄₄ₗ295 9 refl

--   叶 296: 路径 (12, 11, 9, 8, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ296 : Fin 2 → Fin 1
s₄₄ₗ296 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 297: 路径 (12, 11, 9, 8, 5), 选格 [4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ297 : Fin 1 → Fin 1
s₄₄ₗ297 = (λ { fzero → fzero })

--   叶 298: 路径 (12, 11, 9, 8, 6), 选格 [4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ298 : Fin 1 → Fin 1
s₄₄ₗ298 = (λ { fzero → fzero })

--   叶 299: 路径 (12, 11, 9, 8, 7), 选格 [4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₄₄ₗ299 : Fin 1 → Fin 1
s₄₄ₗ299 = (λ { fzero → fzero })

--   叶 300: 路径 (12, 11, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₄₄ₗ300 : Fin 2 → Fin 1
s₄₄ₗ300 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 301: 路径 (12, 11, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₄₄ₗ301 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₄ₚ9 c k) ⊗ (ω₄₄ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ301 fzero fzero = refl
orth₄₄ₗ301 fzero (fsuc fzero) = refl
orth₄₄ₗ301 (fsuc fzero) fzero = refl
orth₄₄ₗ301 (fsuc fzero) (fsuc fzero) = refl

--   叶 302: 路径 (12, 11, 10), 选格 [2], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₄₄ₗ302 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₄₄ₚ10 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₄₄ₗ302 fzero fzero = refl
orth₄₄ₗ302 (fsuc fzero) fzero = refl

--   叶 303: 路径 (12, 11, 11), 选格 [1, 2], 平面, 块 11; 证书: 轨道 15（flatten, 9）
orth₄₄ₗ303 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₄ₚ11 c k) ⊗ (ω₄₄ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ303 fzero fzero = refl
orth₄₄ₗ303 fzero (fsuc fzero) = refl
orth₄₄ₗ303 (fsuc fzero) fzero = refl
orth₄₄ₗ303 (fsuc fzero) (fsuc fzero) = refl

--   叶 304: 路径 (12, 12), 选格 [0, 1], 平面, 块 12; 证书: 轨道 15（flatten, 9）
orth₄₄ₗ304 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₄ₚ12 c k) ⊗ (ω₄₄ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₄ₗ304 fzero fzero = refl
orth₄₄ₗ304 fzero (fsuc fzero) = refl
orth₄₄ₗ304 (fsuc fzero) fzero = refl
orth₄₄ₗ304 (fsuc fzero) (fsuc fzero) = refl

-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）
tree₄₄ : BT 13 11 3 ω₄₄ (Pos 3) (Out 3) T₄₄ zero ε 13
tree₄₄ = node (s≤s (s≤s z≤n))
  (λ {
    fzero h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
      )
  ; (fsuc fzero) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc fzero)) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₄ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ4 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ3 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc fzero))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₄ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ13 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ11 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ9 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ8 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ27 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ26 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ24 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ23 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ22 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ20 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ18 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ17 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ15 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) h → (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ31 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) h → (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ32 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) h → (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ33 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₄₄ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ54 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ53 (λ { fzero → refl }) ≤-refl)
       , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ52 (λ { fzero → refl }) ≤-refl)
       , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ51 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ50 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₄ₗ49 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ49 9 hyp₄₄ₗ49 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ47 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ46 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ45 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ43 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ42 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₄ₗ41 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ41 9 hyp₄₄ₗ41 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ40 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ38 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ37 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₄ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ92 9 hyp₄₄ₚ9 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ91 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ90 (λ { fzero → refl }) ≤-refl)
          , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ89 (λ { fzero → refl }) ≤-refl)
          , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ88 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ87 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₄ₗ86 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ86 9 hyp₄₄ₗ86 ≤-refl
             , leaf 1 2 A₄₄ₗ85 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ85 9 hyp₄₄ₗ85 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ83 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ82 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₄ₗ81 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ81 9 hyp₄₄ₗ81 ≤-refl
          , leaf 1 2 A₄₄ₗ80 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ80 9 hyp₄₄ₗ80 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ78 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ77 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ76 (λ { fzero → refl }) ≤-refl)
       , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ75 (λ { fzero → refl }) ≤-refl)
       , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ74 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ73 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ72 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₄ₗ71 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ71 9 hyp₄₄ₗ71 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ70 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ69 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ68 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₄ₗ67 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ67 9 hyp₄₄ₗ67 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ65 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ64 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ63 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₄ₗ62 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ62 9 hyp₄₄ₗ62 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ59 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₄ₗ58 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ58 9 hyp₄₄ₗ58 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ56 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ55 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) h → leaf 2 1 A₄₄ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₄₄ₗ93 10 hyp₄₄ₚ10 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₄ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ170 9 hyp₄₄ₚ11 ≤-refl
       , leaf 2 1 A₄₄ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₄₄ₗ169 10 hyp₄₄ₚ10 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₄ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ168 9 hyp₄₄ₚ9 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ167 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ166 (λ { fzero → refl }) ≤-refl)
             , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ165 (λ { fzero → refl }) ≤-refl)
             , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ164 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ163 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 1 2 A₄₄ₗ162 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ162 9 hyp₄₄ₗ162 ≤-refl
                , leaf 1 2 A₄₄ₗ161 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₄ₗ161 9 hyp₄₄ₗ161 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ160 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ159 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ158 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , leaf 1 2 A₄₄ₗ157 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ157 9 hyp₄₄ₗ157 ≤-refl
             , leaf 1 2 A₄₄ₗ156 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ156 9 hyp₄₄ₗ156 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ155 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ154 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ153 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ152 (λ { fzero → refl }) ≤-refl)
          , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ151 (λ { fzero → refl }) ≤-refl)
          , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ150 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ149 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ148 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 1 2 A₄₄ₗ147 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₄ₗ147 9 hyp₄₄ₗ147 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ146 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ145 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ144 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , leaf 1 2 A₄₄ₗ143 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ143 9 hyp₄₄ₗ143 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ142 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ141 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ140 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ139 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₄ₗ138 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ138 9 hyp₄₄ₗ138 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ137 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ136 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₄ₗ134 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ134 9 hyp₄₄ₗ134 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ133 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ132 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ131 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ130 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ129 (λ { fzero → refl }) ≤-refl)
          , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ128 (λ { fzero → refl }) ≤-refl)
          , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ127 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ126 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₄ₗ125 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ125 9 hyp₄₄ₗ125 ≤-refl
             , leaf 1 2 A₄₄ₗ124 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ124 9 hyp₄₄ₗ124 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ122 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ121 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₄ₗ120 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ120 9 hyp₄₄ₗ120 ≤-refl
          , leaf 1 2 A₄₄ₗ119 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ119 9 hyp₄₄ₗ119 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ118 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ116 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ115 (λ { fzero → refl }) ≤-refl)
       , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ114 (λ { fzero → refl }) ≤-refl)
       , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ113 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ112 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ111 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₄ₗ110 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ110 9 hyp₄₄ₗ110 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ108 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ107 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₄ₗ106 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ106 9 hyp₄₄ₗ106 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ104 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ103 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₄ₗ101 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ101 9 hyp₄₄ₗ101 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ100 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ99 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ98 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₄ₗ97 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ97 9 hyp₄₄ₗ97 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ96 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₄₄ₚ12 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ304 9 hyp₄₄ₚ12 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₄ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ303 9 hyp₄₄ₚ11 ≤-refl
          , leaf 2 1 A₄₄ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₄₄ₗ302 10 hyp₄₄ₚ10 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₄₄ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ301 9 hyp₄₄ₚ9 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ300 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ299 (λ { fzero → refl }) ≤-refl)
                , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ298 (λ { fzero → refl }) ≤-refl)
                , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ297 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ296 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , leaf 1 2 A₄₄ₗ295 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ295 9 hyp₄₄ₗ295 ≤-refl
                   , leaf 1 2 A₄₄ₗ294 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₄ₗ294 9 hyp₄₄ₗ294 ≤-refl
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ293 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ292 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ291 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , leaf 1 2 A₄₄ₗ290 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₄ₗ290 9 hyp₄₄ₗ290 ≤-refl
                , leaf 1 2 A₄₄ₗ289 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ289 9 hyp₄₄ₗ289 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ288 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ287 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ286 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ285 (λ { fzero → refl }) ≤-refl)
             , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ284 (λ { fzero → refl }) ≤-refl)
             , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ283 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ282 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 1 2 A₄₄ₗ281 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₄ₗ281 9 hyp₄₄ₗ281 ≤-refl
                , leaf 1 2 A₄₄ₗ280 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ280 9 hyp₄₄ₗ280 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ279 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ278 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ277 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , leaf 1 2 A₄₄ₗ276 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ276 9 hyp₄₄ₗ276 ≤-refl
             , leaf 1 2 A₄₄ₗ275 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ275 9 hyp₄₄ₗ275 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ274 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ273 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ272 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ271 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ270 (λ { fzero → refl }) ≤-refl)
             , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ269 (λ { fzero → refl }) ≤-refl)
             , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ268 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ267 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 1 2 A₄₄ₗ266 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₄ₗ266 9 hyp₄₄ₗ266 ≤-refl
                , leaf 1 2 A₄₄ₗ265 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ265 9 hyp₄₄ₗ265 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ264 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ263 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ262 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , leaf 1 2 A₄₄ₗ261 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ261 9 hyp₄₄ₗ261 ≤-refl
             , leaf 1 2 A₄₄ₗ260 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ260 9 hyp₄₄ₗ260 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ259 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ258 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ257 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ256 (λ { fzero → refl }) ≤-refl)
          , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ255 (λ { fzero → refl }) ≤-refl)
          , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ254 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ253 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₄ₗ252 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ252 9 hyp₄₄ₗ252 ≤-refl
             , leaf 1 2 A₄₄ₗ251 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ251 9 hyp₄₄ₗ251 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ250 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ249 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ248 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₄ₗ247 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ247 9 hyp₄₄ₗ247 ≤-refl
          , leaf 1 2 A₄₄ₗ246 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ246 9 hyp₄₄ₗ246 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ245 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ244 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ243 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 2 1 A₄₄ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₄₄ₗ242 10 hyp₄₄ₚ10 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₄₄ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ241 9 hyp₄₄ₚ9 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ240 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ239 (λ { fzero → refl }) ≤-refl)
             , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ238 (λ { fzero → refl }) ≤-refl)
             , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ237 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ236 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , leaf 1 2 A₄₄ₗ235 (tab₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₂-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ())) orth₄₄ₗ235 9 hyp₄₄ₗ235 ≤-refl
                , leaf 1 2 A₄₄ₗ234 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ234 9 hyp₄₄ₗ234 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ233 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ232 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ231 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , leaf 1 2 A₄₄ₗ230 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ230 9 hyp₄₄ₗ230 ≤-refl
             , leaf 1 2 A₄₄ₗ229 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ229 9 hyp₄₄ₗ229 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ228 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ227 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ226 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ225 (λ { fzero → refl }) ≤-refl)
          , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ224 (λ { fzero → refl }) ≤-refl)
          , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ223 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ222 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₄ₗ221 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ221 9 hyp₄₄ₗ221 ≤-refl
             , leaf 1 2 A₄₄ₗ220 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ220 9 hyp₄₄ₗ220 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ219 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ218 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ217 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₄ₗ216 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ216 9 hyp₄₄ₗ216 ≤-refl
          , leaf 1 2 A₄₄ₗ215 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ215 9 hyp₄₄ₗ215 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ214 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ213 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ212 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ211 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ210 (λ { fzero → refl }) ≤-refl)
          , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ209 (λ { fzero → refl }) ≤-refl)
          , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ208 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ207 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , leaf 1 2 A₄₄ₗ206 (tab₂ (fsuc (fsuc (fsuc fzero))) fzero) (tab₂-inj (fsuc (fsuc (fsuc fzero))) fzero (λ ())) orth₄₄ₗ206 9 hyp₄₄ₗ206 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ205 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ204 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ203 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ202 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ201 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ200 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ199 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , leaf 1 2 A₄₄ₗ198 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ198 9 hyp₄₄ₗ198 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ197 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ196 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ195 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ194 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ193 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ192 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ191 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₄₄ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ190 (λ { fzero → refl }) ≤-refl)
       , (lf₄₄ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ189 (λ { fzero → refl }) ≤-refl)
       , (lf₄₄ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₄₄ₗ188 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , leaf 1 2 A₄₄ₗ186 (tab₂ (fsuc (fsuc fzero)) fzero) (tab₂-inj (fsuc (fsuc fzero)) fzero (λ ())) orth₄₄ₗ186 9 hyp₄₄ₗ186 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ185 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ184 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ183 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ182 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ181 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ180 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ179 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 1 2 A₄₄ₗ178 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₄ₗ178 9 hyp₄₄ₗ178 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ177 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ176 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ175 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ174 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ173 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ172 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₄₄ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₄ₗ171 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  })

-- ★★ 轨道 44 上的张量至少 11 项
V₄₄-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₄) r → 11 ≤ r
V₄₄-bound r ρ = bt-sound ω₄₄ (Pos 3) (Out 3) T₄₄ fzero cov₄₄ tree₄₄ r (rank-ix B₄₄ ρ)
