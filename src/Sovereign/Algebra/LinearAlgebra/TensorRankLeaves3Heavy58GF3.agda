{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy58GF3
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 58, 界 12）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: 631 片叶子（直线 0、平面 631）、576 个内部节点、13 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 0 个）;
--   树里有叶子只选路径的一部分（一般 mask）; mask 的格数分布 {1: 252, 2: 183, 3: 196}; 8 个块用共用的正交性表, 其余逐片写。
--   目标平面: 轨道 9（flatten, 9）; 轨道 13（backtracking, 11）; 轨道 14（backtracking, 10）; 轨道 15（flatten, 9）; 轨道 16（backtracking, 11）。
--   模块的组织: 631 片叶子, 不超过 1000, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V₅₈-bound 都在这里。
--   理由是编译的峰值内存: 叶子少的条目一个模块就够了, 峰值不大（读数见 PROVEN §三十九）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V₅₈-bound: 轨道 58 上的张量至少 12 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（5870 行）, 不打算手读; 要读的话从 V₅₈-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy58GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₃; V₁₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₅; V₁₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₆; V₁₆-bound)

--------------------------------------------------------------------------------
-- §1 轨道 58: 000002100; 002100010; 000020001, 界 12
--------------------------------------------------------------------------------

B₅₈ : Fin 3 → Mat₃
B₅₈ fzero i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₅₈ (fsuc fzero) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₅₈ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

T₅₈ : Fin 3 → Pos 3 → Out 3 → Trit
T₅₈ = ix B₅₈

-- 十三条候选限制到 V 上的泛函
ω₅₈ : Fin 13 → Fin 3 → Trit
ω₅₈ fzero = vec₃ T₀ T₂ T₀
ω₅₈ (fsuc fzero) = vec₃ T₀ T₀ T₂
ω₅₈ (fsuc (fsuc fzero)) = vec₃ T₀ T₂ T₂
ω₅₈ (fsuc (fsuc (fsuc fzero))) = vec₃ T₀ T₁ T₂
ω₅₈ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₂ T₀ T₀
ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₂ T₂ T₀
ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₂ T₁ T₀
ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₂ T₀ T₂
ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₂ T₂ T₂
ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₂ T₁ T₂
ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₂ T₀ T₁
ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₂ T₂ T₁
ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₂ T₁ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₅₈ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₅₈ i k))))
go₅₈ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₅₈ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₂ (ω₅₈ (fsuc fzero)) refl refl refl k))
go₅₈ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₁ (ω₅₈ (fsuc fzero)) refl refl refl k))
go₅₈ T₀ T₁ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₂ (ω₅₈ fzero) refl refl refl k))
go₅₈ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₂ (ω₅₈ (fsuc (fsuc fzero))) refl refl refl k))
go₅₈ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₁ (ω₅₈ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₅₈ T₀ T₂ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₁ (ω₅₈ fzero) refl refl refl k))
go₅₈ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₂ (ω₅₈ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₅₈ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₁ (ω₅₈ (fsuc (fsuc fzero))) refl refl refl k))
go₅₈ T₁ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₂ (ω₅₈ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₅₈ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₂ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₅₈ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₂ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₅₈ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₂ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₅₈ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₂ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₅₈ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₂ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₅₈ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₂ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₅₈ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₂ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₅₈ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₂ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₅₈ T₂ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₁ (ω₅₈ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₅₈ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₁ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₅₈ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₁ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₅₈ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₁ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₅₈ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₁ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₅₈ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₁ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₅₈ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₁ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₅₈ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₁ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₅₈ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₁ (ω₅₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))

cov₅₈ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₅₈ i k))))
cov₅₈ a (k , hk) = go₅₈ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 9（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200002020（无转置）
L₅₈ₚ0 : Mat₃
L₅₈ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₈ₚ0 : Mat₃
R₅₈ₚ0 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₅₈ₚ0 : Mat₃
L̂₅₈ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₈ₚ0 : Mat₃
R̂₅₈ₚ0 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₅₈ₚ0 : Fin 2 → Mat₃
C₅₈ₚ0 k = (mm₃ L₅₈ₚ0 (mm₃ (B₉ k) R₅₈ₚ0))
A₅₈ₚ0 : Fin 2 → Fin 3 → Trit
A₅₈ₚ0 fzero = vec₃ T₂ T₀ T₀
A₅₈ₚ0 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₅₈ₚ0 : ∀ k i j → sumFin (λ l → (A₅₈ₚ0 k l) ⊗ (B₅₈ l i j)) ≡ (C₅₈ₚ0 k i j)
eqA₅₈ₚ0 fzero fzero fzero = refl
eqA₅₈ₚ0 fzero fzero (fsuc fzero) = refl
eqA₅₈ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ0 fzero (fsuc fzero) fzero = refl
eqA₅₈ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ0 (fsuc fzero) fzero fzero = refl
eqA₅₈ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₈ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₈ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₅₈ₚ0 (C₅₈ₚ0 k)) R̂₅₈ₚ0) i j ≡ (B₉ k i j)
eqB₅₈ₚ0 fzero fzero fzero = refl
eqB₅₈ₚ0 fzero fzero (fsuc fzero) = refl
eqB₅₈ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ0 fzero (fsuc fzero) fzero = refl
eqB₅₈ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ0 (fsuc fzero) fzero fzero = refl
eqB₅₈ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₈ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₈ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₈ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₈ₚ0 c k) ⊗ (T₅₈ k y z))) r → 9 ≤ r
hyp₅₈ₚ0 {r} ρ = V₉-bound r (transport-mat C₅₈ₚ0 L̂₅₈ₚ0 R̂₅₈ₚ0 B₉ eqB₅₈ₚ0 (to-basis C₅₈ₚ0 (leaf-coef B₅₈ A₅₈ₚ0 C₅₈ₚ0 eqA₅₈ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 192 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₈ₚ0 : Fin 1 → Fin 13
Sel₅₈ₚ0 fzero = fzero
o₅₈ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₈ₚ0 q ≡ i)) → sumFin (λ k → (A₅₈ₚ0 c k) ⊗ (ω₅₈ i k)) ≡ T₀
o₅₈ₚ0 fzero .(Sel₅₈ₚ0 fzero) (fzero , refl) = refl
o₅₈ₚ0 (fsuc fzero) .(Sel₅₈ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₈ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₈ₚ0 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₅₈ (Pos 3) (Out 3) T₅₈ (suc j) p b
lf₅₈ₚ0 pos pos-inj s pick h =
  leaf′ A₅₈ₚ0 pos pos-inj (λ q → Sel₅₈ₚ0 (s q)) pick (λ c q → o₅₈ₚ0 c (Sel₅₈ₚ0 (s q)) (s q , refl)) 9 hyp₅₈ₚ0 h

--   块 1: 目标轨道 13（backtracking, 界 11）, 见证 q_l = 100010001, q_t = 000000000, s_r = 020200002（无转置）
L₅₈ₚ1 : Mat₃
L₅₈ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₈ₚ1 : Mat₃
R₅₈ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₈ₚ1 : Mat₃
L̂₅₈ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₈ₚ1 : Mat₃
R̂₅₈ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₈ₚ1 : Fin 2 → Mat₃
C₅₈ₚ1 k = (mm₃ L₅₈ₚ1 (mm₃ (B₁₃ k) R₅₈ₚ1))
A₅₈ₚ1 : Fin 2 → Fin 3 → Trit
A₅₈ₚ1 fzero = vec₃ T₀ T₂ T₀
A₅₈ₚ1 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₅₈ₚ1 : ∀ k i j → sumFin (λ l → (A₅₈ₚ1 k l) ⊗ (B₅₈ l i j)) ≡ (C₅₈ₚ1 k i j)
eqA₅₈ₚ1 fzero fzero fzero = refl
eqA₅₈ₚ1 fzero fzero (fsuc fzero) = refl
eqA₅₈ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ1 fzero (fsuc fzero) fzero = refl
eqA₅₈ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ1 (fsuc fzero) fzero fzero = refl
eqA₅₈ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₈ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₈ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₅₈ₚ1 (C₅₈ₚ1 k)) R̂₅₈ₚ1) i j ≡ (B₁₃ k i j)
eqB₅₈ₚ1 fzero fzero fzero = refl
eqB₅₈ₚ1 fzero fzero (fsuc fzero) = refl
eqB₅₈ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ1 fzero (fsuc fzero) fzero = refl
eqB₅₈ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ1 (fsuc fzero) fzero fzero = refl
eqB₅₈ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₈ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₈ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₈ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₈ₚ1 c k) ⊗ (T₅₈ k y z))) r → 11 ≤ r
hyp₅₈ₚ1 {r} ρ = V₁₃-bound r (transport-mat C₅₈ₚ1 L̂₅₈ₚ1 R̂₅₈ₚ1 B₁₃ eqB₅₈ₚ1 (to-basis C₅₈ₚ1 (leaf-coef B₅₈ A₅₈ₚ1 C₅₈ₚ1 eqA₅₈ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 192 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₈ₚ1 : Fin 1 → Fin 13
Sel₅₈ₚ1 fzero = (fsuc fzero)
o₅₈ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₈ₚ1 q ≡ i)) → sumFin (λ k → (A₅₈ₚ1 c k) ⊗ (ω₅₈ i k)) ≡ T₀
o₅₈ₚ1 fzero .(Sel₅₈ₚ1 fzero) (fzero , refl) = refl
o₅₈ₚ1 (fsuc fzero) .(Sel₅₈ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₈ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₈ₚ1 (s q)) → 12 ≤ m + 11 → BT 13 12 3 ω₅₈ (Pos 3) (Out 3) T₅₈ (suc j) p b
lf₅₈ₚ1 pos pos-inj s pick h =
  leaf′ A₅₈ₚ1 pos pos-inj (λ q → Sel₅₈ₚ1 (s q)) pick (λ c q → o₅₈ₚ1 c (Sel₅₈ₚ1 (s q)) (s q , refl)) 11 hyp₅₈ₚ1 h

--   块 2: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100011001, q_t = 000000000, s_r = 210020112（无转置）
L₅₈ₚ2 : Mat₃
L₅₈ₚ2 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₈ₚ2 : Mat₃
R₅₈ₚ2 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₈ₚ2 : Mat₃
L̂₅₈ₚ2 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₈ₚ2 : Mat₃
R̂₅₈ₚ2 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₈ₚ2 : Fin 2 → Mat₃
C₅₈ₚ2 k = (mm₃ L₅₈ₚ2 (mm₃ (B₁₄ k) R₅₈ₚ2))
A₅₈ₚ2 : Fin 2 → Fin 3 → Trit
A₅₈ₚ2 fzero = vec₃ T₂ T₂ T₁
A₅₈ₚ2 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₅₈ₚ2 : ∀ k i j → sumFin (λ l → (A₅₈ₚ2 k l) ⊗ (B₅₈ l i j)) ≡ (C₅₈ₚ2 k i j)
eqA₅₈ₚ2 fzero fzero fzero = refl
eqA₅₈ₚ2 fzero fzero (fsuc fzero) = refl
eqA₅₈ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ2 fzero (fsuc fzero) fzero = refl
eqA₅₈ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ2 (fsuc fzero) fzero fzero = refl
eqA₅₈ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₈ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₈ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₅₈ₚ2 (C₅₈ₚ2 k)) R̂₅₈ₚ2) i j ≡ (B₁₄ k i j)
eqB₅₈ₚ2 fzero fzero fzero = refl
eqB₅₈ₚ2 fzero fzero (fsuc fzero) = refl
eqB₅₈ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ2 fzero (fsuc fzero) fzero = refl
eqB₅₈ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ2 (fsuc fzero) fzero fzero = refl
eqB₅₈ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₈ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₈ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₈ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₈ₚ2 c k) ⊗ (T₅₈ k y z))) r → 10 ≤ r
hyp₅₈ₚ2 {r} ρ = V₁₄-bound r (transport-mat C₅₈ₚ2 L̂₅₈ₚ2 R̂₅₈ₚ2 B₁₄ eqB₅₈ₚ2 (to-basis C₅₈ₚ2 (leaf-coef B₅₈ A₅₈ₚ2 C₅₈ₚ2 eqA₅₈ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 96 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₈ₚ2 : Fin 1 → Fin 13
Sel₅₈ₚ2 fzero = (fsuc (fsuc fzero))
o₅₈ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₈ₚ2 q ≡ i)) → sumFin (λ k → (A₅₈ₚ2 c k) ⊗ (ω₅₈ i k)) ≡ T₀
o₅₈ₚ2 fzero .(Sel₅₈ₚ2 fzero) (fzero , refl) = refl
o₅₈ₚ2 (fsuc fzero) .(Sel₅₈ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₈ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₈ₚ2 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₅₈ (Pos 3) (Out 3) T₅₈ (suc j) p b
lf₅₈ₚ2 pos pos-inj s pick h =
  leaf′ A₅₈ₚ2 pos pos-inj (λ q → Sel₅₈ₚ2 (s q)) pick (λ c q → o₅₈ₚ2 c (Sel₅₈ₚ2 (s q)) (s q , refl)) 10 hyp₅₈ₚ2 h

--   块 3: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 110021001, q_t = 000000000, s_r = 110020202（无转置）
L₅₈ₚ3 : Mat₃
L₅₈ₚ3 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₈ₚ3 : Mat₃
R₅₈ₚ3 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₈ₚ3 : Mat₃
L̂₅₈ₚ3 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₈ₚ3 : Mat₃
R̂₅₈ₚ3 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₈ₚ3 : Fin 2 → Mat₃
C₅₈ₚ3 k = (mm₃ L₅₈ₚ3 (mm₃ (B₁₄ k) R₅₈ₚ3))
A₅₈ₚ3 : Fin 2 → Fin 3 → Trit
A₅₈ₚ3 fzero = vec₃ T₁ T₂ T₂
A₅₈ₚ3 (fsuc fzero) = vec₃ T₁ T₀ T₀
eqA₅₈ₚ3 : ∀ k i j → sumFin (λ l → (A₅₈ₚ3 k l) ⊗ (B₅₈ l i j)) ≡ (C₅₈ₚ3 k i j)
eqA₅₈ₚ3 fzero fzero fzero = refl
eqA₅₈ₚ3 fzero fzero (fsuc fzero) = refl
eqA₅₈ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ3 fzero (fsuc fzero) fzero = refl
eqA₅₈ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ3 (fsuc fzero) fzero fzero = refl
eqA₅₈ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₈ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₈ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₅₈ₚ3 (C₅₈ₚ3 k)) R̂₅₈ₚ3) i j ≡ (B₁₄ k i j)
eqB₅₈ₚ3 fzero fzero fzero = refl
eqB₅₈ₚ3 fzero fzero (fsuc fzero) = refl
eqB₅₈ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ3 fzero (fsuc fzero) fzero = refl
eqB₅₈ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ3 (fsuc fzero) fzero fzero = refl
eqB₅₈ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₈ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₈ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₈ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₈ₚ3 c k) ⊗ (T₅₈ k y z))) r → 10 ≤ r
hyp₅₈ₚ3 {r} ρ = V₁₄-bound r (transport-mat C₅₈ₚ3 L̂₅₈ₚ3 R̂₅₈ₚ3 B₁₄ eqB₅₈ₚ3 (to-basis C₅₈ₚ3 (leaf-coef B₅₈ A₅₈ₚ3 C₅₈ₚ3 eqA₅₈ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 48 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₈ₚ3 : Fin 1 → Fin 13
Sel₅₈ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₅₈ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₈ₚ3 q ≡ i)) → sumFin (λ k → (A₅₈ₚ3 c k) ⊗ (ω₅₈ i k)) ≡ T₀
o₅₈ₚ3 fzero .(Sel₅₈ₚ3 fzero) (fzero , refl) = refl
o₅₈ₚ3 (fsuc fzero) .(Sel₅₈ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₈ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₈ₚ3 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₅₈ (Pos 3) (Out 3) T₅₈ (suc j) p b
lf₅₈ₚ3 pos pos-inj s pick h =
  leaf′ A₅₈ₚ3 pos pos-inj (λ q → Sel₅₈ₚ3 (s q)) pick (λ c q → o₅₈ₚ3 c (Sel₅₈ₚ3 (s q)) (s q , refl)) 10 hyp₅₈ₚ3 h

--   块 4: 目标轨道 13（backtracking, 界 11）, 见证 q_l = 100001010, q_t = 000000000, s_r = 200020002（无转置）
L₅₈ₚ4 : Mat₃
L₅₈ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₈ₚ4 : Mat₃
R₅₈ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₈ₚ4 : Mat₃
L̂₅₈ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₅₈ₚ4 : Mat₃
R̂₅₈ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₈ₚ4 : Fin 2 → Mat₃
C₅₈ₚ4 k = (mm₃ L₅₈ₚ4 (mm₃ (B₁₃ k) R₅₈ₚ4))
A₅₈ₚ4 : Fin 2 → Fin 3 → Trit
A₅₈ₚ4 fzero = vec₃ T₀ T₂ T₀
A₅₈ₚ4 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₅₈ₚ4 : ∀ k i j → sumFin (λ l → (A₅₈ₚ4 k l) ⊗ (B₅₈ l i j)) ≡ (C₅₈ₚ4 k i j)
eqA₅₈ₚ4 fzero fzero fzero = refl
eqA₅₈ₚ4 fzero fzero (fsuc fzero) = refl
eqA₅₈ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ4 fzero (fsuc fzero) fzero = refl
eqA₅₈ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ4 (fsuc fzero) fzero fzero = refl
eqA₅₈ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₈ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₈ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₅₈ₚ4 (C₅₈ₚ4 k)) R̂₅₈ₚ4) i j ≡ (B₁₃ k i j)
eqB₅₈ₚ4 fzero fzero fzero = refl
eqB₅₈ₚ4 fzero fzero (fsuc fzero) = refl
eqB₅₈ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ4 fzero (fsuc fzero) fzero = refl
eqB₅₈ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ4 (fsuc fzero) fzero fzero = refl
eqB₅₈ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₈ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₈ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₈ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₈ₚ4 c k) ⊗ (T₅₈ k y z))) r → 11 ≤ r
hyp₅₈ₚ4 {r} ρ = V₁₃-bound r (transport-mat C₅₈ₚ4 L̂₅₈ₚ4 R̂₅₈ₚ4 B₁₃ eqB₅₈ₚ4 (to-basis C₅₈ₚ4 (leaf-coef B₅₈ A₅₈ₚ4 C₅₈ₚ4 eqA₅₈ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 48 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₈ₚ4 : Fin 1 → Fin 13
Sel₅₈ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₅₈ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₈ₚ4 q ≡ i)) → sumFin (λ k → (A₅₈ₚ4 c k) ⊗ (ω₅₈ i k)) ≡ T₀
o₅₈ₚ4 fzero .(Sel₅₈ₚ4 fzero) (fzero , refl) = refl
o₅₈ₚ4 (fsuc fzero) .(Sel₅₈ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₈ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₈ₚ4 (s q)) → 12 ≤ m + 11 → BT 13 12 3 ω₅₈ (Pos 3) (Out 3) T₅₈ (suc j) p b
lf₅₈ₚ4 pos pos-inj s pick h =
  leaf′ A₅₈ₚ4 pos pos-inj (λ q → Sel₅₈ₚ4 (s q)) pick (λ c q → o₅₈ₚ4 c (Sel₅₈ₚ4 (s q)) (s q , refl)) 11 hyp₅₈ₚ4 h

--   块 5: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 110021010, q_t = 000000000, s_r = 220100122（无转置）
L₅₈ₚ5 : Mat₃
L₅₈ₚ5 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₈ₚ5 : Mat₃
R₅₈ₚ5 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₈ₚ5 : Mat₃
L̂₅₈ₚ5 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₈ₚ5 : Mat₃
R̂₅₈ₚ5 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₈ₚ5 : Fin 2 → Mat₃
C₅₈ₚ5 k = (mm₃ L₅₈ₚ5 (mm₃ (B₁₄ k) R₅₈ₚ5))
A₅₈ₚ5 : Fin 2 → Fin 3 → Trit
A₅₈ₚ5 fzero = vec₃ T₁ T₂ T₂
A₅₈ₚ5 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₅₈ₚ5 : ∀ k i j → sumFin (λ l → (A₅₈ₚ5 k l) ⊗ (B₅₈ l i j)) ≡ (C₅₈ₚ5 k i j)
eqA₅₈ₚ5 fzero fzero fzero = refl
eqA₅₈ₚ5 fzero fzero (fsuc fzero) = refl
eqA₅₈ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ5 fzero (fsuc fzero) fzero = refl
eqA₅₈ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ5 (fsuc fzero) fzero fzero = refl
eqA₅₈ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₈ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₈ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₅₈ₚ5 (C₅₈ₚ5 k)) R̂₅₈ₚ5) i j ≡ (B₁₄ k i j)
eqB₅₈ₚ5 fzero fzero fzero = refl
eqB₅₈ₚ5 fzero fzero (fsuc fzero) = refl
eqB₅₈ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ5 fzero (fsuc fzero) fzero = refl
eqB₅₈ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ5 (fsuc fzero) fzero fzero = refl
eqB₅₈ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₈ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₈ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₈ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₈ₚ5 c k) ⊗ (T₅₈ k y z))) r → 10 ≤ r
hyp₅₈ₚ5 {r} ρ = V₁₄-bound r (transport-mat C₅₈ₚ5 L̂₅₈ₚ5 R̂₅₈ₚ5 B₁₄ eqB₅₈ₚ5 (to-basis C₅₈ₚ5 (leaf-coef B₅₈ A₅₈ₚ5 C₅₈ₚ5 eqA₅₈ₚ5 ρ)))

--   这一块的叶子用到的候选编号（升序）[5], 叶子 24 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₈ₚ5 : Fin 1 → Fin 13
Sel₅₈ₚ5 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
o₅₈ₚ5 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₈ₚ5 q ≡ i)) → sumFin (λ k → (A₅₈ₚ5 c k) ⊗ (ω₅₈ i k)) ≡ T₀
o₅₈ₚ5 fzero .(Sel₅₈ₚ5 fzero) (fzero , refl) = refl
o₅₈ₚ5 (fsuc fzero) .(Sel₅₈ₚ5 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₈ₚ5 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₈ₚ5 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₅₈ (Pos 3) (Out 3) T₅₈ (suc j) p b
lf₅₈ₚ5 pos pos-inj s pick h =
  leaf′ A₅₈ₚ5 pos pos-inj (λ q → Sel₅₈ₚ5 (s q)) pick (λ c q → o₅₈ₚ5 c (Sel₅₈ₚ5 (s q)) (s q , refl)) 10 hyp₅₈ₚ5 h

--   块 6: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100011010, q_t = 000000000, s_r = 120200112（无转置）
L₅₈ₚ6 : Mat₃
L₅₈ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₈ₚ6 : Mat₃
R₅₈ₚ6 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₈ₚ6 : Mat₃
L̂₅₈ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₈ₚ6 : Mat₃
R̂₅₈ₚ6 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₈ₚ6 : Fin 2 → Mat₃
C₅₈ₚ6 k = (mm₃ L₅₈ₚ6 (mm₃ (B₁₄ k) R₅₈ₚ6))
A₅₈ₚ6 : Fin 2 → Fin 3 → Trit
A₅₈ₚ6 fzero = vec₃ T₂ T₂ T₁
A₅₈ₚ6 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₅₈ₚ6 : ∀ k i j → sumFin (λ l → (A₅₈ₚ6 k l) ⊗ (B₅₈ l i j)) ≡ (C₅₈ₚ6 k i j)
eqA₅₈ₚ6 fzero fzero fzero = refl
eqA₅₈ₚ6 fzero fzero (fsuc fzero) = refl
eqA₅₈ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ6 fzero (fsuc fzero) fzero = refl
eqA₅₈ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ6 (fsuc fzero) fzero fzero = refl
eqA₅₈ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₈ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₈ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₅₈ₚ6 (C₅₈ₚ6 k)) R̂₅₈ₚ6) i j ≡ (B₁₄ k i j)
eqB₅₈ₚ6 fzero fzero fzero = refl
eqB₅₈ₚ6 fzero fzero (fsuc fzero) = refl
eqB₅₈ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ6 fzero (fsuc fzero) fzero = refl
eqB₅₈ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ6 (fsuc fzero) fzero fzero = refl
eqB₅₈ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₈ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₈ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₈ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₈ₚ6 c k) ⊗ (T₅₈ k y z))) r → 10 ≤ r
hyp₅₈ₚ6 {r} ρ = V₁₄-bound r (transport-mat C₅₈ₚ6 L̂₅₈ₚ6 R̂₅₈ₚ6 B₁₄ eqB₅₈ₚ6 (to-basis C₅₈ₚ6 (leaf-coef B₅₈ A₅₈ₚ6 C₅₈ₚ6 eqA₅₈ₚ6 ρ)))

--   这一块的叶子用到的候选编号（升序）[6], 叶子 12 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₈ₚ6 : Fin 1 → Fin 13
Sel₅₈ₚ6 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
o₅₈ₚ6 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₈ₚ6 q ≡ i)) → sumFin (λ k → (A₅₈ₚ6 c k) ⊗ (ω₅₈ i k)) ≡ T₀
o₅₈ₚ6 fzero .(Sel₅₈ₚ6 fzero) (fzero , refl) = refl
o₅₈ₚ6 (fsuc fzero) .(Sel₅₈ₚ6 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₈ₚ6 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₈ₚ6 (s q)) → 12 ≤ m + 10 → BT 13 12 3 ω₅₈ (Pos 3) (Out 3) T₅₈ (suc j) p b
lf₅₈ₚ6 pos pos-inj s pick h =
  leaf′ A₅₈ₚ6 pos pos-inj (λ q → Sel₅₈ₚ6 (s q)) pick (λ c q → o₅₈ₚ6 c (Sel₅₈ₚ6 (s q)) (s q , refl)) 10 hyp₅₈ₚ6 h

--   块 7: 目标轨道 15（flatten, 界 9）, 见证 q_l = 021211011, q_t = 000000000, s_r = 220222120（无转置）
L₅₈ₚ7 : Mat₃
L₅₈ₚ7 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₈ₚ7 : Mat₃
R₅₈ₚ7 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₅₈ₚ7 : Mat₃
L̂₅₈ₚ7 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₈ₚ7 : Mat₃
R̂₅₈ₚ7 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₅₈ₚ7 : Fin 2 → Mat₃
C₅₈ₚ7 k = (mm₃ L₅₈ₚ7 (mm₃ (B₁₅ k) R₅₈ₚ7))
A₅₈ₚ7 : Fin 2 → Fin 3 → Trit
A₅₈ₚ7 fzero = vec₃ T₁ T₂ T₂
A₅₈ₚ7 (fsuc fzero) = vec₃ T₂ T₀ T₁
eqA₅₈ₚ7 : ∀ k i j → sumFin (λ l → (A₅₈ₚ7 k l) ⊗ (B₅₈ l i j)) ≡ (C₅₈ₚ7 k i j)
eqA₅₈ₚ7 fzero fzero fzero = refl
eqA₅₈ₚ7 fzero fzero (fsuc fzero) = refl
eqA₅₈ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ7 fzero (fsuc fzero) fzero = refl
eqA₅₈ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ7 (fsuc fzero) fzero fzero = refl
eqA₅₈ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₈ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₈ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₅₈ₚ7 (C₅₈ₚ7 k)) R̂₅₈ₚ7) i j ≡ (B₁₅ k i j)
eqB₅₈ₚ7 fzero fzero fzero = refl
eqB₅₈ₚ7 fzero fzero (fsuc fzero) = refl
eqB₅₈ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ7 fzero (fsuc fzero) fzero = refl
eqB₅₈ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ7 (fsuc fzero) fzero fzero = refl
eqB₅₈ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₈ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₈ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₈ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₈ₚ7 c k) ⊗ (T₅₈ k y z))) r → 9 ≤ r
hyp₅₈ₚ7 {r} ρ = V₁₅-bound r (transport-mat C₅₈ₚ7 L̂₅₈ₚ7 R̂₅₈ₚ7 B₁₅ eqB₅₈ₚ7 (to-basis C₅₈ₚ7 (leaf-coef B₅₈ A₅₈ₚ7 C₅₈ₚ7 eqA₅₈ₚ7 ρ)))

--   这一块的叶子用到的候选编号（升序）[7], 叶子 4 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₅₈ₚ7 : Fin 1 → Fin 13
Sel₅₈ₚ7 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
o₅₈ₚ7 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₅₈ₚ7 q ≡ i)) → sumFin (λ k → (A₅₈ₚ7 c k) ⊗ (ω₅₈ i k)) ≡ T₀
o₅₈ₚ7 fzero .(Sel₅₈ₚ7 fzero) (fzero , refl) = refl
o₅₈ₚ7 (fsuc fzero) .(Sel₅₈ₚ7 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₅₈ₚ7 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₅₈ₚ7 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₅₈ (Pos 3) (Out 3) T₅₈ (suc j) p b
lf₅₈ₚ7 pos pos-inj s pick h =
  leaf′ A₅₈ₚ7 pos pos-inj (λ q → Sel₅₈ₚ7 (s q)) pick (λ c q → o₅₈ₚ7 c (Sel₅₈ₚ7 (s q)) (s q , refl)) 9 hyp₅₈ₚ7 h

--   块 8: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 110021010, q_t = 000000000, s_r = 020120222（无转置）
L₅₈ₚ8 : Mat₃
L₅₈ₚ8 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₈ₚ8 : Mat₃
R₅₈ₚ8 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₈ₚ8 : Mat₃
L̂₅₈ₚ8 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₈ₚ8 : Mat₃
R̂₅₈ₚ8 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₈ₚ8 : Fin 2 → Mat₃
C₅₈ₚ8 k = (mm₃ L₅₈ₚ8 (mm₃ (B₁₆ k) R₅₈ₚ8))
A₅₈ₚ8 : Fin 2 → Fin 3 → Trit
A₅₈ₚ8 fzero = vec₃ T₂ T₀ T₁
A₅₈ₚ8 (fsuc fzero) = vec₃ T₂ T₂ T₂
eqA₅₈ₚ8 : ∀ k i j → sumFin (λ l → (A₅₈ₚ8 k l) ⊗ (B₅₈ l i j)) ≡ (C₅₈ₚ8 k i j)
eqA₅₈ₚ8 fzero fzero fzero = refl
eqA₅₈ₚ8 fzero fzero (fsuc fzero) = refl
eqA₅₈ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ8 fzero (fsuc fzero) fzero = refl
eqA₅₈ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ8 (fsuc fzero) fzero fzero = refl
eqA₅₈ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₈ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₈ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₅₈ₚ8 (C₅₈ₚ8 k)) R̂₅₈ₚ8) i j ≡ (B₁₆ k i j)
eqB₅₈ₚ8 fzero fzero fzero = refl
eqB₅₈ₚ8 fzero fzero (fsuc fzero) = refl
eqB₅₈ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ8 fzero (fsuc fzero) fzero = refl
eqB₅₈ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ8 (fsuc fzero) fzero fzero = refl
eqB₅₈ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₈ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₈ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₈ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₈ₚ8 c k) ⊗ (T₅₈ k y z))) r → 11 ≤ r
hyp₅₈ₚ8 {r} ρ = V₁₆-bound r (transport-mat C₅₈ₚ8 L̂₅₈ₚ8 R̂₅₈ₚ8 B₁₆ eqB₅₈ₚ8 (to-basis C₅₈ₚ8 (leaf-coef B₅₈ A₅₈ₚ8 C₅₈ₚ8 eqA₅₈ₚ8 ρ)))


--   块 9: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 101011010, q_t = 000000000, s_r = 020110222（无转置）
L₅₈ₚ9 : Mat₃
L₅₈ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₈ₚ9 : Mat₃
R₅₈ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₈ₚ9 : Mat₃
L̂₅₈ₚ9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₈ₚ9 : Mat₃
R̂₅₈ₚ9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₈ₚ9 : Fin 2 → Mat₃
C₅₈ₚ9 k = (mm₃ L₅₈ₚ9 (mm₃ (B₁₆ k) R₅₈ₚ9))
A₅₈ₚ9 : Fin 2 → Fin 3 → Trit
A₅₈ₚ9 fzero = vec₃ T₂ T₀ T₁
A₅₈ₚ9 (fsuc fzero) = vec₃ T₁ T₂ T₁
eqA₅₈ₚ9 : ∀ k i j → sumFin (λ l → (A₅₈ₚ9 k l) ⊗ (B₅₈ l i j)) ≡ (C₅₈ₚ9 k i j)
eqA₅₈ₚ9 fzero fzero fzero = refl
eqA₅₈ₚ9 fzero fzero (fsuc fzero) = refl
eqA₅₈ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ9 fzero (fsuc fzero) fzero = refl
eqA₅₈ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ9 (fsuc fzero) fzero fzero = refl
eqA₅₈ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₈ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₈ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₅₈ₚ9 (C₅₈ₚ9 k)) R̂₅₈ₚ9) i j ≡ (B₁₆ k i j)
eqB₅₈ₚ9 fzero fzero fzero = refl
eqB₅₈ₚ9 fzero fzero (fsuc fzero) = refl
eqB₅₈ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ9 fzero (fsuc fzero) fzero = refl
eqB₅₈ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ9 (fsuc fzero) fzero fzero = refl
eqB₅₈ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₈ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₈ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₈ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₈ₚ9 c k) ⊗ (T₅₈ k y z))) r → 11 ≤ r
hyp₅₈ₚ9 {r} ρ = V₁₆-bound r (transport-mat C₅₈ₚ9 L̂₅₈ₚ9 R̂₅₈ₚ9 B₁₆ eqB₅₈ₚ9 (to-basis C₅₈ₚ9 (leaf-coef B₅₈ A₅₈ₚ9 C₅₈ₚ9 eqA₅₈ₚ9 ρ)))


--   块 10: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 111001010, q_t = 000000000, s_r = 020200112（无转置）
L₅₈ₚ10 : Mat₃
L₅₈ₚ10 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₈ₚ10 : Mat₃
R₅₈ₚ10 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₈ₚ10 : Mat₃
L̂₅₈ₚ10 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₅₈ₚ10 : Mat₃
R̂₅₈ₚ10 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₈ₚ10 : Fin 2 → Mat₃
C₅₈ₚ10 k = (mm₃ L₅₈ₚ10 (mm₃ (B₁₆ k) R₅₈ₚ10))
A₅₈ₚ10 : Fin 2 → Fin 3 → Trit
A₅₈ₚ10 fzero = vec₃ T₁ T₀ T₁
A₅₈ₚ10 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₅₈ₚ10 : ∀ k i j → sumFin (λ l → (A₅₈ₚ10 k l) ⊗ (B₅₈ l i j)) ≡ (C₅₈ₚ10 k i j)
eqA₅₈ₚ10 fzero fzero fzero = refl
eqA₅₈ₚ10 fzero fzero (fsuc fzero) = refl
eqA₅₈ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ10 fzero (fsuc fzero) fzero = refl
eqA₅₈ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ10 (fsuc fzero) fzero fzero = refl
eqA₅₈ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₈ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₈ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₅₈ₚ10 (C₅₈ₚ10 k)) R̂₅₈ₚ10) i j ≡ (B₁₆ k i j)
eqB₅₈ₚ10 fzero fzero fzero = refl
eqB₅₈ₚ10 fzero fzero (fsuc fzero) = refl
eqB₅₈ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ10 fzero (fsuc fzero) fzero = refl
eqB₅₈ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ10 (fsuc fzero) fzero fzero = refl
eqB₅₈ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₈ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₈ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₈ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₈ₚ10 c k) ⊗ (T₅₈ k y z))) r → 11 ≤ r
hyp₅₈ₚ10 {r} ρ = V₁₆-bound r (transport-mat C₅₈ₚ10 L̂₅₈ₚ10 R̂₅₈ₚ10 B₁₆ eqB₅₈ₚ10 (to-basis C₅₈ₚ10 (leaf-coef B₅₈ A₅₈ₚ10 C₅₈ₚ10 eqA₅₈ₚ10 ρ)))


--   块 11: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010011100, q_t = 000000000, s_r = 112210020（无转置）
L₅₈ₚ11 : Mat₃
L₅₈ₚ11 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₈ₚ11 : Mat₃
R₅₈ₚ11 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₈ₚ11 : Mat₃
L̂₅₈ₚ11 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₅₈ₚ11 : Mat₃
R̂₅₈ₚ11 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₅₈ₚ11 : Fin 2 → Mat₃
C₅₈ₚ11 k = (mm₃ L₅₈ₚ11 (mm₃ (B₁₄ k) R₅₈ₚ11))
A₅₈ₚ11 : Fin 2 → Fin 3 → Trit
A₅₈ₚ11 fzero = vec₃ T₂ T₀ T₂
A₅₈ₚ11 (fsuc fzero) = vec₃ T₁ T₁ T₂
eqA₅₈ₚ11 : ∀ k i j → sumFin (λ l → (A₅₈ₚ11 k l) ⊗ (B₅₈ l i j)) ≡ (C₅₈ₚ11 k i j)
eqA₅₈ₚ11 fzero fzero fzero = refl
eqA₅₈ₚ11 fzero fzero (fsuc fzero) = refl
eqA₅₈ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ11 fzero (fsuc fzero) fzero = refl
eqA₅₈ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ11 (fsuc fzero) fzero fzero = refl
eqA₅₈ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₈ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₈ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₅₈ₚ11 (C₅₈ₚ11 k)) R̂₅₈ₚ11) i j ≡ (B₁₄ k i j)
eqB₅₈ₚ11 fzero fzero fzero = refl
eqB₅₈ₚ11 fzero fzero (fsuc fzero) = refl
eqB₅₈ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ11 fzero (fsuc fzero) fzero = refl
eqB₅₈ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ11 (fsuc fzero) fzero fzero = refl
eqB₅₈ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₈ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₈ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₈ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₈ₚ11 c k) ⊗ (T₅₈ k y z))) r → 10 ≤ r
hyp₅₈ₚ11 {r} ρ = V₁₄-bound r (transport-mat C₅₈ₚ11 L̂₅₈ₚ11 R̂₅₈ₚ11 B₁₄ eqB₅₈ₚ11 (to-basis C₅₈ₚ11 (leaf-coef B₅₈ A₅₈ₚ11 C₅₈ₚ11 eqA₅₈ₚ11 ρ)))


--   块 12: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010021211, q_t = 000000000, s_r = 221220020（无转置）
L₅₈ₚ12 : Mat₃
L₅₈ₚ12 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₈ₚ12 : Mat₃
R₅₈ₚ12 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₅₈ₚ12 : Mat₃
L̂₅₈ₚ12 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₅₈ₚ12 : Mat₃
R̂₅₈ₚ12 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₅₈ₚ12 : Fin 2 → Mat₃
C₅₈ₚ12 k = (mm₃ L₅₈ₚ12 (mm₃ (B₁₄ k) R₅₈ₚ12))
A₅₈ₚ12 : Fin 2 → Fin 3 → Trit
A₅₈ₚ12 fzero = vec₃ T₂ T₀ T₂
A₅₈ₚ12 (fsuc fzero) = vec₃ T₂ T₁ T₁
eqA₅₈ₚ12 : ∀ k i j → sumFin (λ l → (A₅₈ₚ12 k l) ⊗ (B₅₈ l i j)) ≡ (C₅₈ₚ12 k i j)
eqA₅₈ₚ12 fzero fzero fzero = refl
eqA₅₈ₚ12 fzero fzero (fsuc fzero) = refl
eqA₅₈ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ12 fzero (fsuc fzero) fzero = refl
eqA₅₈ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ12 (fsuc fzero) fzero fzero = refl
eqA₅₈ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₈ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₈ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₈ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₈ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₈ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₈ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₅₈ₚ12 (C₅₈ₚ12 k)) R̂₅₈ₚ12) i j ≡ (B₁₄ k i j)
eqB₅₈ₚ12 fzero fzero fzero = refl
eqB₅₈ₚ12 fzero fzero (fsuc fzero) = refl
eqB₅₈ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ12 fzero (fsuc fzero) fzero = refl
eqB₅₈ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ12 (fsuc fzero) fzero fzero = refl
eqB₅₈ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₈ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₈ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₈ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₈ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₈ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₈ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₅₈ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₅₈ₚ12 c k) ⊗ (T₅₈ k y z))) r → 10 ≤ r
hyp₅₈ₚ12 {r} ρ = V₁₄-bound r (transport-mat C₅₈ₚ12 L̂₅₈ₚ12 R̂₅₈ₚ12 B₁₄ eqB₅₈ₚ12 (to-basis C₅₈ₚ12 (leaf-coef B₅₈ A₅₈ₚ12 C₅₈ₚ12 eqA₅₈ₚ12 ρ)))


-- 叶子（631 片: 直线 0、平面 631）: 路径、mask 选中的格（证书从最早的一格数起; 内核的 path-nth 从最新数起, 所以格取 n−1−格）
--   叶 0: 路径 (0, 0, 0), 选格 [0, 1, 2], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ0 : Fin 3 → Fin 1
s₅₈ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1: 路径 (1), 选格 [0], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ1 : Fin 1 → Fin 1
s₅₈ₗ1 = (λ { fzero → fzero })

--   叶 2: 路径 (2, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ2 : Fin 3 → Fin 1
s₅₈ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 3: 路径 (2, 1), 选格 [1], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ3 : Fin 1 → Fin 1
s₅₈ₗ3 = (λ { fzero → fzero })

--   叶 4: 路径 (2, 2), 选格 [0, 1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ4 : Fin 2 → Fin 1
s₅₈ₗ4 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 5: 路径 (3, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ5 : Fin 3 → Fin 1
s₅₈ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 6: 路径 (3, 1), 选格 [1], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ6 : Fin 1 → Fin 1
s₅₈ₗ6 = (λ { fzero → fzero })

--   叶 7: 路径 (3, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ7 : Fin 3 → Fin 1
s₅₈ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 8: 路径 (3, 2, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ8 : Fin 1 → Fin 1
s₅₈ₗ8 = (λ { fzero → fzero })

--   叶 9: 路径 (3, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ9 : Fin 2 → Fin 1
s₅₈ₗ9 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 10: 路径 (3, 3), 选格 [0, 1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ10 : Fin 2 → Fin 1
s₅₈ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 11: 路径 (4), 选格 [0], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ11 : Fin 1 → Fin 1
s₅₈ₗ11 = (λ { fzero → fzero })

--   叶 12: 路径 (5, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ12 : Fin 3 → Fin 1
s₅₈ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 13: 路径 (5, 1), 选格 [1], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ13 : Fin 1 → Fin 1
s₅₈ₗ13 = (λ { fzero → fzero })

--   叶 14: 路径 (5, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ14 : Fin 3 → Fin 1
s₅₈ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 15: 路径 (5, 2, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ15 : Fin 1 → Fin 1
s₅₈ₗ15 = (λ { fzero → fzero })

--   叶 16: 路径 (5, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ16 : Fin 2 → Fin 1
s₅₈ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 17: 路径 (5, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ17 : Fin 3 → Fin 1
s₅₈ₗ17 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 18: 路径 (5, 3, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ18 : Fin 1 → Fin 1
s₅₈ₗ18 = (λ { fzero → fzero })

--   叶 19: 路径 (5, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ19 : Fin 3 → Fin 1
s₅₈ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 20: 路径 (5, 3, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ20 : Fin 1 → Fin 1
s₅₈ₗ20 = (λ { fzero → fzero })

--   叶 21: 路径 (5, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ21 : Fin 2 → Fin 1
s₅₈ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 22: 路径 (5, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ22 : Fin 2 → Fin 1
s₅₈ₗ22 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 23: 路径 (5, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ23 : Fin 1 → Fin 1
s₅₈ₗ23 = (λ { fzero → fzero })

--   叶 24: 路径 (5, 5), 选格 [0, 1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ24 : Fin 2 → Fin 1
s₅₈ₗ24 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 25: 路径 (6, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ25 : Fin 3 → Fin 1
s₅₈ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 26: 路径 (6, 1), 选格 [1], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ26 : Fin 1 → Fin 1
s₅₈ₗ26 = (λ { fzero → fzero })

--   叶 27: 路径 (6, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ27 : Fin 3 → Fin 1
s₅₈ₗ27 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 28: 路径 (6, 2, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ28 : Fin 1 → Fin 1
s₅₈ₗ28 = (λ { fzero → fzero })

--   叶 29: 路径 (6, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ29 : Fin 2 → Fin 1
s₅₈ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 30: 路径 (6, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ30 : Fin 3 → Fin 1
s₅₈ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 31: 路径 (6, 3, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ31 : Fin 1 → Fin 1
s₅₈ₗ31 = (λ { fzero → fzero })

--   叶 32: 路径 (6, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ32 : Fin 3 → Fin 1
s₅₈ₗ32 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 33: 路径 (6, 3, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ33 : Fin 1 → Fin 1
s₅₈ₗ33 = (λ { fzero → fzero })

--   叶 34: 路径 (6, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ34 : Fin 2 → Fin 1
s₅₈ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 35: 路径 (6, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ35 : Fin 2 → Fin 1
s₅₈ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 36: 路径 (6, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ36 : Fin 1 → Fin 1
s₅₈ₗ36 = (λ { fzero → fzero })

--   叶 37: 路径 (6, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ37 : Fin 3 → Fin 1
s₅₈ₗ37 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 38: 路径 (6, 5, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ38 : Fin 1 → Fin 1
s₅₈ₗ38 = (λ { fzero → fzero })

--   叶 39: 路径 (6, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ39 : Fin 3 → Fin 1
s₅₈ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 40: 路径 (6, 5, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ40 : Fin 1 → Fin 1
s₅₈ₗ40 = (λ { fzero → fzero })

--   叶 41: 路径 (6, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ41 : Fin 2 → Fin 1
s₅₈ₗ41 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 42: 路径 (6, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ42 : Fin 3 → Fin 1
s₅₈ₗ42 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 43: 路径 (6, 5, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ43 : Fin 1 → Fin 1
s₅₈ₗ43 = (λ { fzero → fzero })

--   叶 44: 路径 (6, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ44 : Fin 3 → Fin 1
s₅₈ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 45: 路径 (6, 5, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ45 : Fin 1 → Fin 1
s₅₈ₗ45 = (λ { fzero → fzero })

--   叶 46: 路径 (6, 5, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ46 : Fin 2 → Fin 1
s₅₈ₗ46 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 47: 路径 (6, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ47 : Fin 2 → Fin 1
s₅₈ₗ47 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 48: 路径 (6, 5, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ48 : Fin 1 → Fin 1
s₅₈ₗ48 = (λ { fzero → fzero })

--   叶 49: 路径 (6, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ49 : Fin 2 → Fin 1
s₅₈ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 50: 路径 (6, 6), 选格 [0, 1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ50 : Fin 2 → Fin 1
s₅₈ₗ50 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 51: 路径 (7, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ51 : Fin 3 → Fin 1
s₅₈ₗ51 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 52: 路径 (7, 1), 选格 [1], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ52 : Fin 1 → Fin 1
s₅₈ₗ52 = (λ { fzero → fzero })

--   叶 53: 路径 (7, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ53 : Fin 3 → Fin 1
s₅₈ₗ53 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 54: 路径 (7, 2, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ54 : Fin 1 → Fin 1
s₅₈ₗ54 = (λ { fzero → fzero })

--   叶 55: 路径 (7, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ55 : Fin 2 → Fin 1
s₅₈ₗ55 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 56: 路径 (7, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ56 : Fin 3 → Fin 1
s₅₈ₗ56 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 57: 路径 (7, 3, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ57 : Fin 1 → Fin 1
s₅₈ₗ57 = (λ { fzero → fzero })

--   叶 58: 路径 (7, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ58 : Fin 3 → Fin 1
s₅₈ₗ58 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 59: 路径 (7, 3, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ59 : Fin 1 → Fin 1
s₅₈ₗ59 = (λ { fzero → fzero })

--   叶 60: 路径 (7, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ60 : Fin 2 → Fin 1
s₅₈ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 61: 路径 (7, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ61 : Fin 2 → Fin 1
s₅₈ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 62: 路径 (7, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ62 : Fin 1 → Fin 1
s₅₈ₗ62 = (λ { fzero → fzero })

--   叶 63: 路径 (7, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ63 : Fin 3 → Fin 1
s₅₈ₗ63 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 64: 路径 (7, 5, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ64 : Fin 1 → Fin 1
s₅₈ₗ64 = (λ { fzero → fzero })

--   叶 65: 路径 (7, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ65 : Fin 3 → Fin 1
s₅₈ₗ65 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 66: 路径 (7, 5, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ66 : Fin 1 → Fin 1
s₅₈ₗ66 = (λ { fzero → fzero })

--   叶 67: 路径 (7, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ67 : Fin 2 → Fin 1
s₅₈ₗ67 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 68: 路径 (7, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ68 : Fin 3 → Fin 1
s₅₈ₗ68 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 69: 路径 (7, 5, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ69 : Fin 1 → Fin 1
s₅₈ₗ69 = (λ { fzero → fzero })

--   叶 70: 路径 (7, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ70 : Fin 3 → Fin 1
s₅₈ₗ70 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 71: 路径 (7, 5, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ71 : Fin 1 → Fin 1
s₅₈ₗ71 = (λ { fzero → fzero })

--   叶 72: 路径 (7, 5, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ72 : Fin 2 → Fin 1
s₅₈ₗ72 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 73: 路径 (7, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ73 : Fin 2 → Fin 1
s₅₈ₗ73 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 74: 路径 (7, 5, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ74 : Fin 1 → Fin 1
s₅₈ₗ74 = (λ { fzero → fzero })

--   叶 75: 路径 (7, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ75 : Fin 2 → Fin 1
s₅₈ₗ75 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 76: 路径 (7, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ76 : Fin 3 → Fin 1
s₅₈ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 77: 路径 (7, 6, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ77 : Fin 1 → Fin 1
s₅₈ₗ77 = (λ { fzero → fzero })

--   叶 78: 路径 (7, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ78 : Fin 3 → Fin 1
s₅₈ₗ78 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 79: 路径 (7, 6, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ79 : Fin 1 → Fin 1
s₅₈ₗ79 = (λ { fzero → fzero })

--   叶 80: 路径 (7, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ80 : Fin 2 → Fin 1
s₅₈ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 81: 路径 (7, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ81 : Fin 3 → Fin 1
s₅₈ₗ81 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 82: 路径 (7, 6, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ82 : Fin 1 → Fin 1
s₅₈ₗ82 = (λ { fzero → fzero })

--   叶 83: 路径 (7, 6, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ83 : Fin 3 → Fin 1
s₅₈ₗ83 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 84: 路径 (7, 6, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ84 : Fin 1 → Fin 1
s₅₈ₗ84 = (λ { fzero → fzero })

--   叶 85: 路径 (7, 6, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ85 : Fin 2 → Fin 1
s₅₈ₗ85 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 86: 路径 (7, 6, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ86 : Fin 2 → Fin 1
s₅₈ₗ86 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 87: 路径 (7, 6, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ87 : Fin 1 → Fin 1
s₅₈ₗ87 = (λ { fzero → fzero })

--   叶 88: 路径 (7, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ88 : Fin 3 → Fin 1
s₅₈ₗ88 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 89: 路径 (7, 6, 5, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ89 : Fin 1 → Fin 1
s₅₈ₗ89 = (λ { fzero → fzero })

--   叶 90: 路径 (7, 6, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ90 : Fin 3 → Fin 1
s₅₈ₗ90 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 91: 路径 (7, 6, 5, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ91 : Fin 1 → Fin 1
s₅₈ₗ91 = (λ { fzero → fzero })

--   叶 92: 路径 (7, 6, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ92 : Fin 2 → Fin 1
s₅₈ₗ92 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 93: 路径 (7, 6, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ93 : Fin 3 → Fin 1
s₅₈ₗ93 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 94: 路径 (7, 6, 5, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ94 : Fin 1 → Fin 1
s₅₈ₗ94 = (λ { fzero → fzero })

--   叶 95: 路径 (7, 6, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ95 : Fin 3 → Fin 1
s₅₈ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 96: 路径 (7, 6, 5, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ96 : Fin 1 → Fin 1
s₅₈ₗ96 = (λ { fzero → fzero })

--   叶 97: 路径 (7, 6, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ97 : Fin 2 → Fin 1
s₅₈ₗ97 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 98: 路径 (7, 6, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ98 : Fin 2 → Fin 1
s₅₈ₗ98 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 99: 路径 (7, 6, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ99 : Fin 1 → Fin 1
s₅₈ₗ99 = (λ { fzero → fzero })

--   叶 100: 路径 (7, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ100 : Fin 2 → Fin 1
s₅₈ₗ100 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 101: 路径 (7, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ101 : Fin 2 → Fin 1
s₅₈ₗ101 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 102: 路径 (7, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ102 : Fin 3 → Fin 1
s₅₈ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 103: 路径 (7, 7, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ103 : Fin 1 → Fin 1
s₅₈ₗ103 = (λ { fzero → fzero })

--   叶 104: 路径 (7, 7, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ104 : Fin 3 → Fin 1
s₅₈ₗ104 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 105: 路径 (7, 7, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ105 : Fin 1 → Fin 1
s₅₈ₗ105 = (λ { fzero → fzero })

--   叶 106: 路径 (7, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ106 : Fin 2 → Fin 1
s₅₈ₗ106 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 107: 路径 (7, 7, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ107 : Fin 3 → Fin 1
s₅₈ₗ107 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 108: 路径 (7, 7, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ108 : Fin 1 → Fin 1
s₅₈ₗ108 = (λ { fzero → fzero })

--   叶 109: 路径 (7, 7, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ109 : Fin 3 → Fin 1
s₅₈ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 110: 路径 (7, 7, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ110 : Fin 1 → Fin 1
s₅₈ₗ110 = (λ { fzero → fzero })

--   叶 111: 路径 (7, 7, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ111 : Fin 2 → Fin 1
s₅₈ₗ111 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 112: 路径 (7, 7, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ112 : Fin 2 → Fin 1
s₅₈ₗ112 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 113: 路径 (7, 7, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ113 : Fin 1 → Fin 1
s₅₈ₗ113 = (λ { fzero → fzero })

--   叶 114: 路径 (7, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ114 : Fin 3 → Fin 1
s₅₈ₗ114 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 115: 路径 (7, 7, 5, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ115 : Fin 1 → Fin 1
s₅₈ₗ115 = (λ { fzero → fzero })

--   叶 116: 路径 (7, 7, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ116 : Fin 3 → Fin 1
s₅₈ₗ116 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 117: 路径 (7, 7, 5, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ117 : Fin 1 → Fin 1
s₅₈ₗ117 = (λ { fzero → fzero })

--   叶 118: 路径 (7, 7, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ118 : Fin 2 → Fin 1
s₅₈ₗ118 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 119: 路径 (7, 7, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ119 : Fin 3 → Fin 1
s₅₈ₗ119 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 120: 路径 (7, 7, 5, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ120 : Fin 1 → Fin 1
s₅₈ₗ120 = (λ { fzero → fzero })

--   叶 121: 路径 (7, 7, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ121 : Fin 3 → Fin 1
s₅₈ₗ121 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 122: 路径 (7, 7, 5, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ122 : Fin 1 → Fin 1
s₅₈ₗ122 = (λ { fzero → fzero })

--   叶 123: 路径 (7, 7, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ123 : Fin 2 → Fin 1
s₅₈ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 124: 路径 (7, 7, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ124 : Fin 2 → Fin 1
s₅₈ₗ124 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 125: 路径 (7, 7, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ125 : Fin 1 → Fin 1
s₅₈ₗ125 = (λ { fzero → fzero })

--   叶 126: 路径 (7, 7, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ126 : Fin 2 → Fin 1
s₅₈ₗ126 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 127: 路径 (7, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ127 : Fin 3 → Fin 1
s₅₈ₗ127 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 128: 路径 (7, 7, 6, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ128 : Fin 1 → Fin 1
s₅₈ₗ128 = (λ { fzero → fzero })

--   叶 129: 路径 (7, 7, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ129 : Fin 3 → Fin 1
s₅₈ₗ129 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 130: 路径 (7, 7, 6, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ130 : Fin 1 → Fin 1
s₅₈ₗ130 = (λ { fzero → fzero })

--   叶 131: 路径 (7, 7, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ131 : Fin 2 → Fin 1
s₅₈ₗ131 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 132: 路径 (7, 7, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ132 : Fin 3 → Fin 1
s₅₈ₗ132 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 133: 路径 (7, 7, 6, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ133 : Fin 1 → Fin 1
s₅₈ₗ133 = (λ { fzero → fzero })

--   叶 134: 路径 (7, 7, 6, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ134 : Fin 3 → Fin 1
s₅₈ₗ134 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 135: 路径 (7, 7, 6, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ135 : Fin 1 → Fin 1
s₅₈ₗ135 = (λ { fzero → fzero })

--   叶 136: 路径 (7, 7, 6, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ136 : Fin 2 → Fin 1
s₅₈ₗ136 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 137: 路径 (7, 7, 6, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ137 : Fin 2 → Fin 1
s₅₈ₗ137 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 138: 路径 (7, 7, 6, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ138 : Fin 1 → Fin 1
s₅₈ₗ138 = (λ { fzero → fzero })

--   叶 139: 路径 (7, 7, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ139 : Fin 3 → Fin 1
s₅₈ₗ139 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 140: 路径 (7, 7, 6, 5, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ140 : Fin 1 → Fin 1
s₅₈ₗ140 = (λ { fzero → fzero })

--   叶 141: 路径 (7, 7, 6, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ141 : Fin 3 → Fin 1
s₅₈ₗ141 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 142: 路径 (7, 7, 6, 5, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ142 : Fin 1 → Fin 1
s₅₈ₗ142 = (λ { fzero → fzero })

--   叶 143: 路径 (7, 7, 6, 5, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ143 : Fin 2 → Fin 1
s₅₈ₗ143 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 144: 路径 (7, 7, 6, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ144 : Fin 3 → Fin 1
s₅₈ₗ144 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 145: 路径 (7, 7, 6, 5, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ145 : Fin 1 → Fin 1
s₅₈ₗ145 = (λ { fzero → fzero })

--   叶 146: 路径 (7, 7, 6, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ146 : Fin 3 → Fin 1
s₅₈ₗ146 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 147: 路径 (7, 7, 6, 5, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ147 : Fin 1 → Fin 1
s₅₈ₗ147 = (λ { fzero → fzero })

--   叶 148: 路径 (7, 7, 6, 5, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ148 : Fin 2 → Fin 1
s₅₈ₗ148 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 149: 路径 (7, 7, 6, 5, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ149 : Fin 2 → Fin 1
s₅₈ₗ149 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 150: 路径 (7, 7, 6, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ150 : Fin 1 → Fin 1
s₅₈ₗ150 = (λ { fzero → fzero })

--   叶 151: 路径 (7, 7, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ151 : Fin 2 → Fin 1
s₅₈ₗ151 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 152: 路径 (7, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ152 : Fin 2 → Fin 1
s₅₈ₗ152 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 153: 路径 (7, 7, 7), 选格 [0, 1, 2], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ153 : Fin 3 → Fin 1
s₅₈ₗ153 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 154: 路径 (8), 选格 [0], 平面, 块 8; 证书: 轨道 16（backtracking, 11）
orth₅₈ₗ154 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₈ₚ8 c k) ⊗ (ω₅₈ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₈ₗ154 fzero fzero = refl
orth₅₈ₗ154 (fsuc fzero) fzero = refl

--   叶 155: 路径 (9), 选格 [0], 平面, 块 9; 证书: 轨道 16（backtracking, 11）
orth₅₈ₗ155 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₈ₚ9 c k) ⊗ (ω₅₈ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₈ₗ155 fzero fzero = refl
orth₅₈ₗ155 (fsuc fzero) fzero = refl

--   叶 156: 路径 (10), 选格 [0], 平面, 块 10; 证书: 轨道 16（backtracking, 11）
orth₅₈ₗ156 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₈ₚ10 c k) ⊗ (ω₅₈ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₈ₗ156 fzero fzero = refl
orth₅₈ₗ156 (fsuc fzero) fzero = refl

--   叶 157: 路径 (11, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ157 : Fin 3 → Fin 1
s₅₈ₗ157 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 158: 路径 (11, 1), 选格 [1], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ158 : Fin 1 → Fin 1
s₅₈ₗ158 = (λ { fzero → fzero })

--   叶 159: 路径 (11, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ159 : Fin 3 → Fin 1
s₅₈ₗ159 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 160: 路径 (11, 2, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ160 : Fin 1 → Fin 1
s₅₈ₗ160 = (λ { fzero → fzero })

--   叶 161: 路径 (11, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ161 : Fin 2 → Fin 1
s₅₈ₗ161 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 162: 路径 (11, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ162 : Fin 3 → Fin 1
s₅₈ₗ162 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 163: 路径 (11, 3, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ163 : Fin 1 → Fin 1
s₅₈ₗ163 = (λ { fzero → fzero })

--   叶 164: 路径 (11, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ164 : Fin 3 → Fin 1
s₅₈ₗ164 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 165: 路径 (11, 3, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ165 : Fin 1 → Fin 1
s₅₈ₗ165 = (λ { fzero → fzero })

--   叶 166: 路径 (11, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ166 : Fin 2 → Fin 1
s₅₈ₗ166 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 167: 路径 (11, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ167 : Fin 2 → Fin 1
s₅₈ₗ167 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 168: 路径 (11, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ168 : Fin 1 → Fin 1
s₅₈ₗ168 = (λ { fzero → fzero })

--   叶 169: 路径 (11, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ169 : Fin 3 → Fin 1
s₅₈ₗ169 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 170: 路径 (11, 5, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ170 : Fin 1 → Fin 1
s₅₈ₗ170 = (λ { fzero → fzero })

--   叶 171: 路径 (11, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ171 : Fin 3 → Fin 1
s₅₈ₗ171 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 172: 路径 (11, 5, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ172 : Fin 1 → Fin 1
s₅₈ₗ172 = (λ { fzero → fzero })

--   叶 173: 路径 (11, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ173 : Fin 2 → Fin 1
s₅₈ₗ173 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 174: 路径 (11, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ174 : Fin 3 → Fin 1
s₅₈ₗ174 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 175: 路径 (11, 5, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ175 : Fin 1 → Fin 1
s₅₈ₗ175 = (λ { fzero → fzero })

--   叶 176: 路径 (11, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ176 : Fin 3 → Fin 1
s₅₈ₗ176 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 177: 路径 (11, 5, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ177 : Fin 1 → Fin 1
s₅₈ₗ177 = (λ { fzero → fzero })

--   叶 178: 路径 (11, 5, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ178 : Fin 2 → Fin 1
s₅₈ₗ178 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 179: 路径 (11, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ179 : Fin 2 → Fin 1
s₅₈ₗ179 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 180: 路径 (11, 5, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ180 : Fin 1 → Fin 1
s₅₈ₗ180 = (λ { fzero → fzero })

--   叶 181: 路径 (11, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ181 : Fin 2 → Fin 1
s₅₈ₗ181 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 182: 路径 (11, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ182 : Fin 3 → Fin 1
s₅₈ₗ182 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 183: 路径 (11, 6, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ183 : Fin 1 → Fin 1
s₅₈ₗ183 = (λ { fzero → fzero })

--   叶 184: 路径 (11, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ184 : Fin 3 → Fin 1
s₅₈ₗ184 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 185: 路径 (11, 6, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ185 : Fin 1 → Fin 1
s₅₈ₗ185 = (λ { fzero → fzero })

--   叶 186: 路径 (11, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ186 : Fin 2 → Fin 1
s₅₈ₗ186 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 187: 路径 (11, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ187 : Fin 3 → Fin 1
s₅₈ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 188: 路径 (11, 6, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ188 : Fin 1 → Fin 1
s₅₈ₗ188 = (λ { fzero → fzero })

--   叶 189: 路径 (11, 6, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ189 : Fin 3 → Fin 1
s₅₈ₗ189 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 190: 路径 (11, 6, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ190 : Fin 1 → Fin 1
s₅₈ₗ190 = (λ { fzero → fzero })

--   叶 191: 路径 (11, 6, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ191 : Fin 2 → Fin 1
s₅₈ₗ191 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 192: 路径 (11, 6, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ192 : Fin 2 → Fin 1
s₅₈ₗ192 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 193: 路径 (11, 6, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ193 : Fin 1 → Fin 1
s₅₈ₗ193 = (λ { fzero → fzero })

--   叶 194: 路径 (11, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ194 : Fin 3 → Fin 1
s₅₈ₗ194 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 195: 路径 (11, 6, 5, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ195 : Fin 1 → Fin 1
s₅₈ₗ195 = (λ { fzero → fzero })

--   叶 196: 路径 (11, 6, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ196 : Fin 3 → Fin 1
s₅₈ₗ196 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 197: 路径 (11, 6, 5, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ197 : Fin 1 → Fin 1
s₅₈ₗ197 = (λ { fzero → fzero })

--   叶 198: 路径 (11, 6, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ198 : Fin 2 → Fin 1
s₅₈ₗ198 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 199: 路径 (11, 6, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ199 : Fin 3 → Fin 1
s₅₈ₗ199 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 200: 路径 (11, 6, 5, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ200 : Fin 1 → Fin 1
s₅₈ₗ200 = (λ { fzero → fzero })

--   叶 201: 路径 (11, 6, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ201 : Fin 3 → Fin 1
s₅₈ₗ201 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 202: 路径 (11, 6, 5, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ202 : Fin 1 → Fin 1
s₅₈ₗ202 = (λ { fzero → fzero })

--   叶 203: 路径 (11, 6, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ203 : Fin 2 → Fin 1
s₅₈ₗ203 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 204: 路径 (11, 6, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ204 : Fin 2 → Fin 1
s₅₈ₗ204 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 205: 路径 (11, 6, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ205 : Fin 1 → Fin 1
s₅₈ₗ205 = (λ { fzero → fzero })

--   叶 206: 路径 (11, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ206 : Fin 2 → Fin 1
s₅₈ₗ206 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 207: 路径 (11, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ207 : Fin 2 → Fin 1
s₅₈ₗ207 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 208: 路径 (11, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ208 : Fin 3 → Fin 1
s₅₈ₗ208 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 209: 路径 (11, 7, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ209 : Fin 1 → Fin 1
s₅₈ₗ209 = (λ { fzero → fzero })

--   叶 210: 路径 (11, 7, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ210 : Fin 3 → Fin 1
s₅₈ₗ210 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 211: 路径 (11, 7, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ211 : Fin 1 → Fin 1
s₅₈ₗ211 = (λ { fzero → fzero })

--   叶 212: 路径 (11, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ212 : Fin 2 → Fin 1
s₅₈ₗ212 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 213: 路径 (11, 7, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ213 : Fin 3 → Fin 1
s₅₈ₗ213 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 214: 路径 (11, 7, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ214 : Fin 1 → Fin 1
s₅₈ₗ214 = (λ { fzero → fzero })

--   叶 215: 路径 (11, 7, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ215 : Fin 3 → Fin 1
s₅₈ₗ215 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 216: 路径 (11, 7, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ216 : Fin 1 → Fin 1
s₅₈ₗ216 = (λ { fzero → fzero })

--   叶 217: 路径 (11, 7, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ217 : Fin 2 → Fin 1
s₅₈ₗ217 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 218: 路径 (11, 7, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ218 : Fin 2 → Fin 1
s₅₈ₗ218 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 219: 路径 (11, 7, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ219 : Fin 1 → Fin 1
s₅₈ₗ219 = (λ { fzero → fzero })

--   叶 220: 路径 (11, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ220 : Fin 3 → Fin 1
s₅₈ₗ220 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 221: 路径 (11, 7, 5, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ221 : Fin 1 → Fin 1
s₅₈ₗ221 = (λ { fzero → fzero })

--   叶 222: 路径 (11, 7, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ222 : Fin 3 → Fin 1
s₅₈ₗ222 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 223: 路径 (11, 7, 5, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ223 : Fin 1 → Fin 1
s₅₈ₗ223 = (λ { fzero → fzero })

--   叶 224: 路径 (11, 7, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ224 : Fin 2 → Fin 1
s₅₈ₗ224 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 225: 路径 (11, 7, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ225 : Fin 3 → Fin 1
s₅₈ₗ225 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 226: 路径 (11, 7, 5, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ226 : Fin 1 → Fin 1
s₅₈ₗ226 = (λ { fzero → fzero })

--   叶 227: 路径 (11, 7, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ227 : Fin 3 → Fin 1
s₅₈ₗ227 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 228: 路径 (11, 7, 5, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ228 : Fin 1 → Fin 1
s₅₈ₗ228 = (λ { fzero → fzero })

--   叶 229: 路径 (11, 7, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ229 : Fin 2 → Fin 1
s₅₈ₗ229 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 230: 路径 (11, 7, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ230 : Fin 2 → Fin 1
s₅₈ₗ230 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 231: 路径 (11, 7, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ231 : Fin 1 → Fin 1
s₅₈ₗ231 = (λ { fzero → fzero })

--   叶 232: 路径 (11, 7, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ232 : Fin 2 → Fin 1
s₅₈ₗ232 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 233: 路径 (11, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ233 : Fin 3 → Fin 1
s₅₈ₗ233 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 234: 路径 (11, 7, 6, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ234 : Fin 1 → Fin 1
s₅₈ₗ234 = (λ { fzero → fzero })

--   叶 235: 路径 (11, 7, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ235 : Fin 3 → Fin 1
s₅₈ₗ235 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 236: 路径 (11, 7, 6, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ236 : Fin 1 → Fin 1
s₅₈ₗ236 = (λ { fzero → fzero })

--   叶 237: 路径 (11, 7, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ237 : Fin 2 → Fin 1
s₅₈ₗ237 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 238: 路径 (11, 7, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ238 : Fin 3 → Fin 1
s₅₈ₗ238 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 239: 路径 (11, 7, 6, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ239 : Fin 1 → Fin 1
s₅₈ₗ239 = (λ { fzero → fzero })

--   叶 240: 路径 (11, 7, 6, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ240 : Fin 3 → Fin 1
s₅₈ₗ240 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 241: 路径 (11, 7, 6, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ241 : Fin 1 → Fin 1
s₅₈ₗ241 = (λ { fzero → fzero })

--   叶 242: 路径 (11, 7, 6, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ242 : Fin 2 → Fin 1
s₅₈ₗ242 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 243: 路径 (11, 7, 6, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ243 : Fin 2 → Fin 1
s₅₈ₗ243 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 244: 路径 (11, 7, 6, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ244 : Fin 1 → Fin 1
s₅₈ₗ244 = (λ { fzero → fzero })

--   叶 245: 路径 (11, 7, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ245 : Fin 3 → Fin 1
s₅₈ₗ245 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 246: 路径 (11, 7, 6, 5, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ246 : Fin 1 → Fin 1
s₅₈ₗ246 = (λ { fzero → fzero })

--   叶 247: 路径 (11, 7, 6, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ247 : Fin 3 → Fin 1
s₅₈ₗ247 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 248: 路径 (11, 7, 6, 5, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ248 : Fin 1 → Fin 1
s₅₈ₗ248 = (λ { fzero → fzero })

--   叶 249: 路径 (11, 7, 6, 5, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ249 : Fin 2 → Fin 1
s₅₈ₗ249 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 250: 路径 (11, 7, 6, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ250 : Fin 3 → Fin 1
s₅₈ₗ250 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 251: 路径 (11, 7, 6, 5, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ251 : Fin 1 → Fin 1
s₅₈ₗ251 = (λ { fzero → fzero })

--   叶 252: 路径 (11, 7, 6, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ252 : Fin 3 → Fin 1
s₅₈ₗ252 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 253: 路径 (11, 7, 6, 5, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ253 : Fin 1 → Fin 1
s₅₈ₗ253 = (λ { fzero → fzero })

--   叶 254: 路径 (11, 7, 6, 5, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ254 : Fin 2 → Fin 1
s₅₈ₗ254 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 255: 路径 (11, 7, 6, 5, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ255 : Fin 2 → Fin 1
s₅₈ₗ255 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 256: 路径 (11, 7, 6, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ256 : Fin 1 → Fin 1
s₅₈ₗ256 = (λ { fzero → fzero })

--   叶 257: 路径 (11, 7, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ257 : Fin 2 → Fin 1
s₅₈ₗ257 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 258: 路径 (11, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ258 : Fin 2 → Fin 1
s₅₈ₗ258 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 259: 路径 (11, 7, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ259 : Fin 3 → Fin 1
s₅₈ₗ259 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 260: 路径 (11, 7, 7, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ260 : Fin 1 → Fin 1
s₅₈ₗ260 = (λ { fzero → fzero })

--   叶 261: 路径 (11, 7, 7, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ261 : Fin 3 → Fin 1
s₅₈ₗ261 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 262: 路径 (11, 7, 7, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ262 : Fin 1 → Fin 1
s₅₈ₗ262 = (λ { fzero → fzero })

--   叶 263: 路径 (11, 7, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ263 : Fin 2 → Fin 1
s₅₈ₗ263 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 264: 路径 (11, 7, 7, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ264 : Fin 3 → Fin 1
s₅₈ₗ264 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 265: 路径 (11, 7, 7, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ265 : Fin 1 → Fin 1
s₅₈ₗ265 = (λ { fzero → fzero })

--   叶 266: 路径 (11, 7, 7, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ266 : Fin 3 → Fin 1
s₅₈ₗ266 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 267: 路径 (11, 7, 7, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ267 : Fin 1 → Fin 1
s₅₈ₗ267 = (λ { fzero → fzero })

--   叶 268: 路径 (11, 7, 7, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ268 : Fin 2 → Fin 1
s₅₈ₗ268 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 269: 路径 (11, 7, 7, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ269 : Fin 2 → Fin 1
s₅₈ₗ269 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 270: 路径 (11, 7, 7, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ270 : Fin 1 → Fin 1
s₅₈ₗ270 = (λ { fzero → fzero })

--   叶 271: 路径 (11, 7, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ271 : Fin 3 → Fin 1
s₅₈ₗ271 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 272: 路径 (11, 7, 7, 5, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ272 : Fin 1 → Fin 1
s₅₈ₗ272 = (λ { fzero → fzero })

--   叶 273: 路径 (11, 7, 7, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ273 : Fin 3 → Fin 1
s₅₈ₗ273 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 274: 路径 (11, 7, 7, 5, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ274 : Fin 1 → Fin 1
s₅₈ₗ274 = (λ { fzero → fzero })

--   叶 275: 路径 (11, 7, 7, 5, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ275 : Fin 2 → Fin 1
s₅₈ₗ275 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 276: 路径 (11, 7, 7, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ276 : Fin 3 → Fin 1
s₅₈ₗ276 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 277: 路径 (11, 7, 7, 5, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ277 : Fin 1 → Fin 1
s₅₈ₗ277 = (λ { fzero → fzero })

--   叶 278: 路径 (11, 7, 7, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ278 : Fin 3 → Fin 1
s₅₈ₗ278 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 279: 路径 (11, 7, 7, 5, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ279 : Fin 1 → Fin 1
s₅₈ₗ279 = (λ { fzero → fzero })

--   叶 280: 路径 (11, 7, 7, 5, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ280 : Fin 2 → Fin 1
s₅₈ₗ280 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 281: 路径 (11, 7, 7, 5, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ281 : Fin 2 → Fin 1
s₅₈ₗ281 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 282: 路径 (11, 7, 7, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ282 : Fin 1 → Fin 1
s₅₈ₗ282 = (λ { fzero → fzero })

--   叶 283: 路径 (11, 7, 7, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ283 : Fin 2 → Fin 1
s₅₈ₗ283 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 284: 路径 (11, 7, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ284 : Fin 3 → Fin 1
s₅₈ₗ284 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 285: 路径 (11, 7, 7, 6, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ285 : Fin 1 → Fin 1
s₅₈ₗ285 = (λ { fzero → fzero })

--   叶 286: 路径 (11, 7, 7, 6, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ286 : Fin 3 → Fin 1
s₅₈ₗ286 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 287: 路径 (11, 7, 7, 6, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ287 : Fin 1 → Fin 1
s₅₈ₗ287 = (λ { fzero → fzero })

--   叶 288: 路径 (11, 7, 7, 6, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ288 : Fin 2 → Fin 1
s₅₈ₗ288 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 289: 路径 (11, 7, 7, 6, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ289 : Fin 3 → Fin 1
s₅₈ₗ289 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 290: 路径 (11, 7, 7, 6, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ290 : Fin 1 → Fin 1
s₅₈ₗ290 = (λ { fzero → fzero })

--   叶 291: 路径 (11, 7, 7, 6, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ291 : Fin 3 → Fin 1
s₅₈ₗ291 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 292: 路径 (11, 7, 7, 6, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ292 : Fin 1 → Fin 1
s₅₈ₗ292 = (λ { fzero → fzero })

--   叶 293: 路径 (11, 7, 7, 6, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ293 : Fin 2 → Fin 1
s₅₈ₗ293 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 294: 路径 (11, 7, 7, 6, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ294 : Fin 2 → Fin 1
s₅₈ₗ294 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 295: 路径 (11, 7, 7, 6, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ295 : Fin 1 → Fin 1
s₅₈ₗ295 = (λ { fzero → fzero })

--   叶 296: 路径 (11, 7, 7, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ296 : Fin 3 → Fin 1
s₅₈ₗ296 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 297: 路径 (11, 7, 7, 6, 5, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ297 : Fin 1 → Fin 1
s₅₈ₗ297 = (λ { fzero → fzero })

--   叶 298: 路径 (11, 7, 7, 6, 5, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ298 : Fin 3 → Fin 1
s₅₈ₗ298 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 299: 路径 (11, 7, 7, 6, 5, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ299 : Fin 1 → Fin 1
s₅₈ₗ299 = (λ { fzero → fzero })

--   叶 300: 路径 (11, 7, 7, 6, 5, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ300 : Fin 2 → Fin 1
s₅₈ₗ300 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 301: 路径 (11, 7, 7, 6, 5, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ301 : Fin 3 → Fin 1
s₅₈ₗ301 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 302: 路径 (11, 7, 7, 6, 5, 3, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ302 : Fin 1 → Fin 1
s₅₈ₗ302 = (λ { fzero → fzero })

--   叶 303: 路径 (11, 7, 7, 6, 5, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ303 : Fin 3 → Fin 1
s₅₈ₗ303 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 304: 路径 (11, 7, 7, 6, 5, 3, 2, 1), 选格 [7], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ304 : Fin 1 → Fin 1
s₅₈ₗ304 = (λ { fzero → fzero })

--   叶 305: 路径 (11, 7, 7, 6, 5, 3, 2, 2), 选格 [6, 7], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ305 : Fin 2 → Fin 1
s₅₈ₗ305 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 306: 路径 (11, 7, 7, 6, 5, 3, 3), 选格 [5, 6], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ306 : Fin 2 → Fin 1
s₅₈ₗ306 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 307: 路径 (11, 7, 7, 6, 5, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ307 : Fin 1 → Fin 1
s₅₈ₗ307 = (λ { fzero → fzero })

--   叶 308: 路径 (11, 7, 7, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ308 : Fin 2 → Fin 1
s₅₈ₗ308 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 309: 路径 (11, 7, 7, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ309 : Fin 2 → Fin 1
s₅₈ₗ309 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 310: 路径 (11, 7, 7, 7), 选格 [1, 2, 3], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ310 : Fin 3 → Fin 1
s₅₈ₗ310 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 311: 路径 (11, 8), 选格 [1], 平面, 块 8; 证书: 轨道 16（backtracking, 11）
orth₅₈ₗ311 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₈ₚ8 c k) ⊗ (ω₅₈ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₈ₗ311 fzero fzero = refl
orth₅₈ₗ311 (fsuc fzero) fzero = refl

--   叶 312: 路径 (11, 9), 选格 [1], 平面, 块 9; 证书: 轨道 16（backtracking, 11）
orth₅₈ₗ312 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₈ₚ9 c k) ⊗ (ω₅₈ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₈ₗ312 fzero fzero = refl
orth₅₈ₗ312 (fsuc fzero) fzero = refl

--   叶 313: 路径 (11, 10), 选格 [1], 平面, 块 10; 证书: 轨道 16（backtracking, 11）
orth₅₈ₗ313 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₈ₚ10 c k) ⊗ (ω₅₈ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₈ₗ313 fzero fzero = refl
orth₅₈ₗ313 (fsuc fzero) fzero = refl

--   叶 314: 路径 (11, 11), 选格 [0, 1], 平面, 块 11; 证书: 轨道 14（backtracking, 10）
orth₅₈ₗ314 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₅₈ₚ11 c k) ⊗ (ω₅₈ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₈ₗ314 fzero fzero = refl
orth₅₈ₗ314 fzero (fsuc fzero) = refl
orth₅₈ₗ314 (fsuc fzero) fzero = refl
orth₅₈ₗ314 (fsuc fzero) (fsuc fzero) = refl

--   叶 315: 路径 (12, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ315 : Fin 3 → Fin 1
s₅₈ₗ315 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 316: 路径 (12, 1), 选格 [1], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ316 : Fin 1 → Fin 1
s₅₈ₗ316 = (λ { fzero → fzero })

--   叶 317: 路径 (12, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ317 : Fin 3 → Fin 1
s₅₈ₗ317 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 318: 路径 (12, 2, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ318 : Fin 1 → Fin 1
s₅₈ₗ318 = (λ { fzero → fzero })

--   叶 319: 路径 (12, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ319 : Fin 2 → Fin 1
s₅₈ₗ319 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 320: 路径 (12, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ320 : Fin 3 → Fin 1
s₅₈ₗ320 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 321: 路径 (12, 3, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ321 : Fin 1 → Fin 1
s₅₈ₗ321 = (λ { fzero → fzero })

--   叶 322: 路径 (12, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ322 : Fin 3 → Fin 1
s₅₈ₗ322 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 323: 路径 (12, 3, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ323 : Fin 1 → Fin 1
s₅₈ₗ323 = (λ { fzero → fzero })

--   叶 324: 路径 (12, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ324 : Fin 2 → Fin 1
s₅₈ₗ324 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 325: 路径 (12, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ325 : Fin 2 → Fin 1
s₅₈ₗ325 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 326: 路径 (12, 4), 选格 [1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ326 : Fin 1 → Fin 1
s₅₈ₗ326 = (λ { fzero → fzero })

--   叶 327: 路径 (12, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ327 : Fin 3 → Fin 1
s₅₈ₗ327 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 328: 路径 (12, 5, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ328 : Fin 1 → Fin 1
s₅₈ₗ328 = (λ { fzero → fzero })

--   叶 329: 路径 (12, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ329 : Fin 3 → Fin 1
s₅₈ₗ329 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 330: 路径 (12, 5, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ330 : Fin 1 → Fin 1
s₅₈ₗ330 = (λ { fzero → fzero })

--   叶 331: 路径 (12, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ331 : Fin 2 → Fin 1
s₅₈ₗ331 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 332: 路径 (12, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ332 : Fin 3 → Fin 1
s₅₈ₗ332 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 333: 路径 (12, 5, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ333 : Fin 1 → Fin 1
s₅₈ₗ333 = (λ { fzero → fzero })

--   叶 334: 路径 (12, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ334 : Fin 3 → Fin 1
s₅₈ₗ334 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 335: 路径 (12, 5, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ335 : Fin 1 → Fin 1
s₅₈ₗ335 = (λ { fzero → fzero })

--   叶 336: 路径 (12, 5, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ336 : Fin 2 → Fin 1
s₅₈ₗ336 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 337: 路径 (12, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ337 : Fin 2 → Fin 1
s₅₈ₗ337 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 338: 路径 (12, 5, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ338 : Fin 1 → Fin 1
s₅₈ₗ338 = (λ { fzero → fzero })

--   叶 339: 路径 (12, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ339 : Fin 2 → Fin 1
s₅₈ₗ339 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 340: 路径 (12, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ340 : Fin 3 → Fin 1
s₅₈ₗ340 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 341: 路径 (12, 6, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ341 : Fin 1 → Fin 1
s₅₈ₗ341 = (λ { fzero → fzero })

--   叶 342: 路径 (12, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ342 : Fin 3 → Fin 1
s₅₈ₗ342 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 343: 路径 (12, 6, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ343 : Fin 1 → Fin 1
s₅₈ₗ343 = (λ { fzero → fzero })

--   叶 344: 路径 (12, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ344 : Fin 2 → Fin 1
s₅₈ₗ344 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 345: 路径 (12, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ345 : Fin 3 → Fin 1
s₅₈ₗ345 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 346: 路径 (12, 6, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ346 : Fin 1 → Fin 1
s₅₈ₗ346 = (λ { fzero → fzero })

--   叶 347: 路径 (12, 6, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ347 : Fin 3 → Fin 1
s₅₈ₗ347 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 348: 路径 (12, 6, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ348 : Fin 1 → Fin 1
s₅₈ₗ348 = (λ { fzero → fzero })

--   叶 349: 路径 (12, 6, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ349 : Fin 2 → Fin 1
s₅₈ₗ349 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 350: 路径 (12, 6, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ350 : Fin 2 → Fin 1
s₅₈ₗ350 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 351: 路径 (12, 6, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ351 : Fin 1 → Fin 1
s₅₈ₗ351 = (λ { fzero → fzero })

--   叶 352: 路径 (12, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ352 : Fin 3 → Fin 1
s₅₈ₗ352 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 353: 路径 (12, 6, 5, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ353 : Fin 1 → Fin 1
s₅₈ₗ353 = (λ { fzero → fzero })

--   叶 354: 路径 (12, 6, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ354 : Fin 3 → Fin 1
s₅₈ₗ354 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 355: 路径 (12, 6, 5, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ355 : Fin 1 → Fin 1
s₅₈ₗ355 = (λ { fzero → fzero })

--   叶 356: 路径 (12, 6, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ356 : Fin 2 → Fin 1
s₅₈ₗ356 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 357: 路径 (12, 6, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ357 : Fin 3 → Fin 1
s₅₈ₗ357 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 358: 路径 (12, 6, 5, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ358 : Fin 1 → Fin 1
s₅₈ₗ358 = (λ { fzero → fzero })

--   叶 359: 路径 (12, 6, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ359 : Fin 3 → Fin 1
s₅₈ₗ359 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 360: 路径 (12, 6, 5, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ360 : Fin 1 → Fin 1
s₅₈ₗ360 = (λ { fzero → fzero })

--   叶 361: 路径 (12, 6, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ361 : Fin 2 → Fin 1
s₅₈ₗ361 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 362: 路径 (12, 6, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ362 : Fin 2 → Fin 1
s₅₈ₗ362 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 363: 路径 (12, 6, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ363 : Fin 1 → Fin 1
s₅₈ₗ363 = (λ { fzero → fzero })

--   叶 364: 路径 (12, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ364 : Fin 2 → Fin 1
s₅₈ₗ364 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 365: 路径 (12, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ365 : Fin 2 → Fin 1
s₅₈ₗ365 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 366: 路径 (12, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ366 : Fin 3 → Fin 1
s₅₈ₗ366 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 367: 路径 (12, 7, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ367 : Fin 1 → Fin 1
s₅₈ₗ367 = (λ { fzero → fzero })

--   叶 368: 路径 (12, 7, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ368 : Fin 3 → Fin 1
s₅₈ₗ368 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 369: 路径 (12, 7, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ369 : Fin 1 → Fin 1
s₅₈ₗ369 = (λ { fzero → fzero })

--   叶 370: 路径 (12, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ370 : Fin 2 → Fin 1
s₅₈ₗ370 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 371: 路径 (12, 7, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ371 : Fin 3 → Fin 1
s₅₈ₗ371 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 372: 路径 (12, 7, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ372 : Fin 1 → Fin 1
s₅₈ₗ372 = (λ { fzero → fzero })

--   叶 373: 路径 (12, 7, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ373 : Fin 3 → Fin 1
s₅₈ₗ373 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 374: 路径 (12, 7, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ374 : Fin 1 → Fin 1
s₅₈ₗ374 = (λ { fzero → fzero })

--   叶 375: 路径 (12, 7, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ375 : Fin 2 → Fin 1
s₅₈ₗ375 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 376: 路径 (12, 7, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ376 : Fin 2 → Fin 1
s₅₈ₗ376 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 377: 路径 (12, 7, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ377 : Fin 1 → Fin 1
s₅₈ₗ377 = (λ { fzero → fzero })

--   叶 378: 路径 (12, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ378 : Fin 3 → Fin 1
s₅₈ₗ378 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 379: 路径 (12, 7, 5, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ379 : Fin 1 → Fin 1
s₅₈ₗ379 = (λ { fzero → fzero })

--   叶 380: 路径 (12, 7, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ380 : Fin 3 → Fin 1
s₅₈ₗ380 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 381: 路径 (12, 7, 5, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ381 : Fin 1 → Fin 1
s₅₈ₗ381 = (λ { fzero → fzero })

--   叶 382: 路径 (12, 7, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ382 : Fin 2 → Fin 1
s₅₈ₗ382 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 383: 路径 (12, 7, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ383 : Fin 3 → Fin 1
s₅₈ₗ383 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 384: 路径 (12, 7, 5, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ384 : Fin 1 → Fin 1
s₅₈ₗ384 = (λ { fzero → fzero })

--   叶 385: 路径 (12, 7, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ385 : Fin 3 → Fin 1
s₅₈ₗ385 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 386: 路径 (12, 7, 5, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ386 : Fin 1 → Fin 1
s₅₈ₗ386 = (λ { fzero → fzero })

--   叶 387: 路径 (12, 7, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ387 : Fin 2 → Fin 1
s₅₈ₗ387 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 388: 路径 (12, 7, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ388 : Fin 2 → Fin 1
s₅₈ₗ388 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 389: 路径 (12, 7, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ389 : Fin 1 → Fin 1
s₅₈ₗ389 = (λ { fzero → fzero })

--   叶 390: 路径 (12, 7, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ390 : Fin 2 → Fin 1
s₅₈ₗ390 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 391: 路径 (12, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ391 : Fin 3 → Fin 1
s₅₈ₗ391 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 392: 路径 (12, 7, 6, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ392 : Fin 1 → Fin 1
s₅₈ₗ392 = (λ { fzero → fzero })

--   叶 393: 路径 (12, 7, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ393 : Fin 3 → Fin 1
s₅₈ₗ393 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 394: 路径 (12, 7, 6, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ394 : Fin 1 → Fin 1
s₅₈ₗ394 = (λ { fzero → fzero })

--   叶 395: 路径 (12, 7, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ395 : Fin 2 → Fin 1
s₅₈ₗ395 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 396: 路径 (12, 7, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ396 : Fin 3 → Fin 1
s₅₈ₗ396 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 397: 路径 (12, 7, 6, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ397 : Fin 1 → Fin 1
s₅₈ₗ397 = (λ { fzero → fzero })

--   叶 398: 路径 (12, 7, 6, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ398 : Fin 3 → Fin 1
s₅₈ₗ398 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 399: 路径 (12, 7, 6, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ399 : Fin 1 → Fin 1
s₅₈ₗ399 = (λ { fzero → fzero })

--   叶 400: 路径 (12, 7, 6, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ400 : Fin 2 → Fin 1
s₅₈ₗ400 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 401: 路径 (12, 7, 6, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ401 : Fin 2 → Fin 1
s₅₈ₗ401 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 402: 路径 (12, 7, 6, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ402 : Fin 1 → Fin 1
s₅₈ₗ402 = (λ { fzero → fzero })

--   叶 403: 路径 (12, 7, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ403 : Fin 3 → Fin 1
s₅₈ₗ403 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 404: 路径 (12, 7, 6, 5, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ404 : Fin 1 → Fin 1
s₅₈ₗ404 = (λ { fzero → fzero })

--   叶 405: 路径 (12, 7, 6, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ405 : Fin 3 → Fin 1
s₅₈ₗ405 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 406: 路径 (12, 7, 6, 5, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ406 : Fin 1 → Fin 1
s₅₈ₗ406 = (λ { fzero → fzero })

--   叶 407: 路径 (12, 7, 6, 5, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ407 : Fin 2 → Fin 1
s₅₈ₗ407 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 408: 路径 (12, 7, 6, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ408 : Fin 3 → Fin 1
s₅₈ₗ408 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 409: 路径 (12, 7, 6, 5, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ409 : Fin 1 → Fin 1
s₅₈ₗ409 = (λ { fzero → fzero })

--   叶 410: 路径 (12, 7, 6, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ410 : Fin 3 → Fin 1
s₅₈ₗ410 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 411: 路径 (12, 7, 6, 5, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ411 : Fin 1 → Fin 1
s₅₈ₗ411 = (λ { fzero → fzero })

--   叶 412: 路径 (12, 7, 6, 5, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ412 : Fin 2 → Fin 1
s₅₈ₗ412 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 413: 路径 (12, 7, 6, 5, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ413 : Fin 2 → Fin 1
s₅₈ₗ413 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 414: 路径 (12, 7, 6, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ414 : Fin 1 → Fin 1
s₅₈ₗ414 = (λ { fzero → fzero })

--   叶 415: 路径 (12, 7, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ415 : Fin 2 → Fin 1
s₅₈ₗ415 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 416: 路径 (12, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ416 : Fin 2 → Fin 1
s₅₈ₗ416 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 417: 路径 (12, 7, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ417 : Fin 3 → Fin 1
s₅₈ₗ417 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 418: 路径 (12, 7, 7, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ418 : Fin 1 → Fin 1
s₅₈ₗ418 = (λ { fzero → fzero })

--   叶 419: 路径 (12, 7, 7, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ419 : Fin 3 → Fin 1
s₅₈ₗ419 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 420: 路径 (12, 7, 7, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ420 : Fin 1 → Fin 1
s₅₈ₗ420 = (λ { fzero → fzero })

--   叶 421: 路径 (12, 7, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ421 : Fin 2 → Fin 1
s₅₈ₗ421 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 422: 路径 (12, 7, 7, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ422 : Fin 3 → Fin 1
s₅₈ₗ422 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 423: 路径 (12, 7, 7, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ423 : Fin 1 → Fin 1
s₅₈ₗ423 = (λ { fzero → fzero })

--   叶 424: 路径 (12, 7, 7, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ424 : Fin 3 → Fin 1
s₅₈ₗ424 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 425: 路径 (12, 7, 7, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ425 : Fin 1 → Fin 1
s₅₈ₗ425 = (λ { fzero → fzero })

--   叶 426: 路径 (12, 7, 7, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ426 : Fin 2 → Fin 1
s₅₈ₗ426 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 427: 路径 (12, 7, 7, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ427 : Fin 2 → Fin 1
s₅₈ₗ427 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 428: 路径 (12, 7, 7, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ428 : Fin 1 → Fin 1
s₅₈ₗ428 = (λ { fzero → fzero })

--   叶 429: 路径 (12, 7, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ429 : Fin 3 → Fin 1
s₅₈ₗ429 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 430: 路径 (12, 7, 7, 5, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ430 : Fin 1 → Fin 1
s₅₈ₗ430 = (λ { fzero → fzero })

--   叶 431: 路径 (12, 7, 7, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ431 : Fin 3 → Fin 1
s₅₈ₗ431 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 432: 路径 (12, 7, 7, 5, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ432 : Fin 1 → Fin 1
s₅₈ₗ432 = (λ { fzero → fzero })

--   叶 433: 路径 (12, 7, 7, 5, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ433 : Fin 2 → Fin 1
s₅₈ₗ433 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 434: 路径 (12, 7, 7, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ434 : Fin 3 → Fin 1
s₅₈ₗ434 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 435: 路径 (12, 7, 7, 5, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ435 : Fin 1 → Fin 1
s₅₈ₗ435 = (λ { fzero → fzero })

--   叶 436: 路径 (12, 7, 7, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ436 : Fin 3 → Fin 1
s₅₈ₗ436 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 437: 路径 (12, 7, 7, 5, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ437 : Fin 1 → Fin 1
s₅₈ₗ437 = (λ { fzero → fzero })

--   叶 438: 路径 (12, 7, 7, 5, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ438 : Fin 2 → Fin 1
s₅₈ₗ438 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 439: 路径 (12, 7, 7, 5, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ439 : Fin 2 → Fin 1
s₅₈ₗ439 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 440: 路径 (12, 7, 7, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ440 : Fin 1 → Fin 1
s₅₈ₗ440 = (λ { fzero → fzero })

--   叶 441: 路径 (12, 7, 7, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ441 : Fin 2 → Fin 1
s₅₈ₗ441 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 442: 路径 (12, 7, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ442 : Fin 3 → Fin 1
s₅₈ₗ442 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 443: 路径 (12, 7, 7, 6, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ443 : Fin 1 → Fin 1
s₅₈ₗ443 = (λ { fzero → fzero })

--   叶 444: 路径 (12, 7, 7, 6, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ444 : Fin 3 → Fin 1
s₅₈ₗ444 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 445: 路径 (12, 7, 7, 6, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ445 : Fin 1 → Fin 1
s₅₈ₗ445 = (λ { fzero → fzero })

--   叶 446: 路径 (12, 7, 7, 6, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ446 : Fin 2 → Fin 1
s₅₈ₗ446 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 447: 路径 (12, 7, 7, 6, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ447 : Fin 3 → Fin 1
s₅₈ₗ447 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 448: 路径 (12, 7, 7, 6, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ448 : Fin 1 → Fin 1
s₅₈ₗ448 = (λ { fzero → fzero })

--   叶 449: 路径 (12, 7, 7, 6, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ449 : Fin 3 → Fin 1
s₅₈ₗ449 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 450: 路径 (12, 7, 7, 6, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ450 : Fin 1 → Fin 1
s₅₈ₗ450 = (λ { fzero → fzero })

--   叶 451: 路径 (12, 7, 7, 6, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ451 : Fin 2 → Fin 1
s₅₈ₗ451 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 452: 路径 (12, 7, 7, 6, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ452 : Fin 2 → Fin 1
s₅₈ₗ452 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 453: 路径 (12, 7, 7, 6, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ453 : Fin 1 → Fin 1
s₅₈ₗ453 = (λ { fzero → fzero })

--   叶 454: 路径 (12, 7, 7, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ454 : Fin 3 → Fin 1
s₅₈ₗ454 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 455: 路径 (12, 7, 7, 6, 5, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ455 : Fin 1 → Fin 1
s₅₈ₗ455 = (λ { fzero → fzero })

--   叶 456: 路径 (12, 7, 7, 6, 5, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ456 : Fin 3 → Fin 1
s₅₈ₗ456 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 457: 路径 (12, 7, 7, 6, 5, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ457 : Fin 1 → Fin 1
s₅₈ₗ457 = (λ { fzero → fzero })

--   叶 458: 路径 (12, 7, 7, 6, 5, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ458 : Fin 2 → Fin 1
s₅₈ₗ458 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 459: 路径 (12, 7, 7, 6, 5, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ459 : Fin 3 → Fin 1
s₅₈ₗ459 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 460: 路径 (12, 7, 7, 6, 5, 3, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ460 : Fin 1 → Fin 1
s₅₈ₗ460 = (λ { fzero → fzero })

--   叶 461: 路径 (12, 7, 7, 6, 5, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ461 : Fin 3 → Fin 1
s₅₈ₗ461 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 462: 路径 (12, 7, 7, 6, 5, 3, 2, 1), 选格 [7], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ462 : Fin 1 → Fin 1
s₅₈ₗ462 = (λ { fzero → fzero })

--   叶 463: 路径 (12, 7, 7, 6, 5, 3, 2, 2), 选格 [6, 7], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ463 : Fin 2 → Fin 1
s₅₈ₗ463 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 464: 路径 (12, 7, 7, 6, 5, 3, 3), 选格 [5, 6], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ464 : Fin 2 → Fin 1
s₅₈ₗ464 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 465: 路径 (12, 7, 7, 6, 5, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ465 : Fin 1 → Fin 1
s₅₈ₗ465 = (λ { fzero → fzero })

--   叶 466: 路径 (12, 7, 7, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ466 : Fin 2 → Fin 1
s₅₈ₗ466 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 467: 路径 (12, 7, 7, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ467 : Fin 2 → Fin 1
s₅₈ₗ467 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 468: 路径 (12, 7, 7, 7), 选格 [1, 2, 3], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ468 : Fin 3 → Fin 1
s₅₈ₗ468 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 469: 路径 (12, 8), 选格 [1], 平面, 块 8; 证书: 轨道 16（backtracking, 11）
orth₅₈ₗ469 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₈ₚ8 c k) ⊗ (ω₅₈ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₈ₗ469 fzero fzero = refl
orth₅₈ₗ469 (fsuc fzero) fzero = refl

--   叶 470: 路径 (12, 9), 选格 [1], 平面, 块 9; 证书: 轨道 16（backtracking, 11）
orth₅₈ₗ470 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₈ₚ9 c k) ⊗ (ω₅₈ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₈ₗ470 fzero fzero = refl
orth₅₈ₗ470 (fsuc fzero) fzero = refl

--   叶 471: 路径 (12, 10), 选格 [1], 平面, 块 10; 证书: 轨道 16（backtracking, 11）
orth₅₈ₗ471 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₈ₚ10 c k) ⊗ (ω₅₈ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₈ₗ471 fzero fzero = refl
orth₅₈ₗ471 (fsuc fzero) fzero = refl

--   叶 472: 路径 (12, 11, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ472 : Fin 3 → Fin 1
s₅₈ₗ472 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 473: 路径 (12, 11, 1), 选格 [2], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ473 : Fin 1 → Fin 1
s₅₈ₗ473 = (λ { fzero → fzero })

--   叶 474: 路径 (12, 11, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ474 : Fin 3 → Fin 1
s₅₈ₗ474 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 475: 路径 (12, 11, 2, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ475 : Fin 1 → Fin 1
s₅₈ₗ475 = (λ { fzero → fzero })

--   叶 476: 路径 (12, 11, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ476 : Fin 2 → Fin 1
s₅₈ₗ476 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 477: 路径 (12, 11, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ477 : Fin 3 → Fin 1
s₅₈ₗ477 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 478: 路径 (12, 11, 3, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ478 : Fin 1 → Fin 1
s₅₈ₗ478 = (λ { fzero → fzero })

--   叶 479: 路径 (12, 11, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ479 : Fin 3 → Fin 1
s₅₈ₗ479 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 480: 路径 (12, 11, 3, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ480 : Fin 1 → Fin 1
s₅₈ₗ480 = (λ { fzero → fzero })

--   叶 481: 路径 (12, 11, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ481 : Fin 2 → Fin 1
s₅₈ₗ481 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 482: 路径 (12, 11, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ482 : Fin 2 → Fin 1
s₅₈ₗ482 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 483: 路径 (12, 11, 4), 选格 [2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ483 : Fin 1 → Fin 1
s₅₈ₗ483 = (λ { fzero → fzero })

--   叶 484: 路径 (12, 11, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ484 : Fin 3 → Fin 1
s₅₈ₗ484 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 485: 路径 (12, 11, 5, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ485 : Fin 1 → Fin 1
s₅₈ₗ485 = (λ { fzero → fzero })

--   叶 486: 路径 (12, 11, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ486 : Fin 3 → Fin 1
s₅₈ₗ486 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 487: 路径 (12, 11, 5, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ487 : Fin 1 → Fin 1
s₅₈ₗ487 = (λ { fzero → fzero })

--   叶 488: 路径 (12, 11, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ488 : Fin 2 → Fin 1
s₅₈ₗ488 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 489: 路径 (12, 11, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ489 : Fin 3 → Fin 1
s₅₈ₗ489 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 490: 路径 (12, 11, 5, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ490 : Fin 1 → Fin 1
s₅₈ₗ490 = (λ { fzero → fzero })

--   叶 491: 路径 (12, 11, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ491 : Fin 3 → Fin 1
s₅₈ₗ491 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 492: 路径 (12, 11, 5, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ492 : Fin 1 → Fin 1
s₅₈ₗ492 = (λ { fzero → fzero })

--   叶 493: 路径 (12, 11, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ493 : Fin 2 → Fin 1
s₅₈ₗ493 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 494: 路径 (12, 11, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ494 : Fin 2 → Fin 1
s₅₈ₗ494 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 495: 路径 (12, 11, 5, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ495 : Fin 1 → Fin 1
s₅₈ₗ495 = (λ { fzero → fzero })

--   叶 496: 路径 (12, 11, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ496 : Fin 2 → Fin 1
s₅₈ₗ496 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 497: 路径 (12, 11, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ497 : Fin 3 → Fin 1
s₅₈ₗ497 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 498: 路径 (12, 11, 6, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ498 : Fin 1 → Fin 1
s₅₈ₗ498 = (λ { fzero → fzero })

--   叶 499: 路径 (12, 11, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ499 : Fin 3 → Fin 1
s₅₈ₗ499 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 500: 路径 (12, 11, 6, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ500 : Fin 1 → Fin 1
s₅₈ₗ500 = (λ { fzero → fzero })

--   叶 501: 路径 (12, 11, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ501 : Fin 2 → Fin 1
s₅₈ₗ501 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 502: 路径 (12, 11, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ502 : Fin 3 → Fin 1
s₅₈ₗ502 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 503: 路径 (12, 11, 6, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ503 : Fin 1 → Fin 1
s₅₈ₗ503 = (λ { fzero → fzero })

--   叶 504: 路径 (12, 11, 6, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ504 : Fin 3 → Fin 1
s₅₈ₗ504 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 505: 路径 (12, 11, 6, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ505 : Fin 1 → Fin 1
s₅₈ₗ505 = (λ { fzero → fzero })

--   叶 506: 路径 (12, 11, 6, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ506 : Fin 2 → Fin 1
s₅₈ₗ506 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 507: 路径 (12, 11, 6, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ507 : Fin 2 → Fin 1
s₅₈ₗ507 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 508: 路径 (12, 11, 6, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ508 : Fin 1 → Fin 1
s₅₈ₗ508 = (λ { fzero → fzero })

--   叶 509: 路径 (12, 11, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ509 : Fin 3 → Fin 1
s₅₈ₗ509 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 510: 路径 (12, 11, 6, 5, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ510 : Fin 1 → Fin 1
s₅₈ₗ510 = (λ { fzero → fzero })

--   叶 511: 路径 (12, 11, 6, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ511 : Fin 3 → Fin 1
s₅₈ₗ511 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 512: 路径 (12, 11, 6, 5, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ512 : Fin 1 → Fin 1
s₅₈ₗ512 = (λ { fzero → fzero })

--   叶 513: 路径 (12, 11, 6, 5, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ513 : Fin 2 → Fin 1
s₅₈ₗ513 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 514: 路径 (12, 11, 6, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ514 : Fin 3 → Fin 1
s₅₈ₗ514 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 515: 路径 (12, 11, 6, 5, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ515 : Fin 1 → Fin 1
s₅₈ₗ515 = (λ { fzero → fzero })

--   叶 516: 路径 (12, 11, 6, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ516 : Fin 3 → Fin 1
s₅₈ₗ516 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 517: 路径 (12, 11, 6, 5, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ517 : Fin 1 → Fin 1
s₅₈ₗ517 = (λ { fzero → fzero })

--   叶 518: 路径 (12, 11, 6, 5, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ518 : Fin 2 → Fin 1
s₅₈ₗ518 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 519: 路径 (12, 11, 6, 5, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ519 : Fin 2 → Fin 1
s₅₈ₗ519 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 520: 路径 (12, 11, 6, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ520 : Fin 1 → Fin 1
s₅₈ₗ520 = (λ { fzero → fzero })

--   叶 521: 路径 (12, 11, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ521 : Fin 2 → Fin 1
s₅₈ₗ521 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 522: 路径 (12, 11, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ522 : Fin 2 → Fin 1
s₅₈ₗ522 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 523: 路径 (12, 11, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ523 : Fin 3 → Fin 1
s₅₈ₗ523 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 524: 路径 (12, 11, 7, 1), 选格 [3], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ524 : Fin 1 → Fin 1
s₅₈ₗ524 = (λ { fzero → fzero })

--   叶 525: 路径 (12, 11, 7, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ525 : Fin 3 → Fin 1
s₅₈ₗ525 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 526: 路径 (12, 11, 7, 2, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ526 : Fin 1 → Fin 1
s₅₈ₗ526 = (λ { fzero → fzero })

--   叶 527: 路径 (12, 11, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ527 : Fin 2 → Fin 1
s₅₈ₗ527 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 528: 路径 (12, 11, 7, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ528 : Fin 3 → Fin 1
s₅₈ₗ528 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 529: 路径 (12, 11, 7, 3, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ529 : Fin 1 → Fin 1
s₅₈ₗ529 = (λ { fzero → fzero })

--   叶 530: 路径 (12, 11, 7, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ530 : Fin 3 → Fin 1
s₅₈ₗ530 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 531: 路径 (12, 11, 7, 3, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ531 : Fin 1 → Fin 1
s₅₈ₗ531 = (λ { fzero → fzero })

--   叶 532: 路径 (12, 11, 7, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ532 : Fin 2 → Fin 1
s₅₈ₗ532 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 533: 路径 (12, 11, 7, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ533 : Fin 2 → Fin 1
s₅₈ₗ533 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 534: 路径 (12, 11, 7, 4), 选格 [3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ534 : Fin 1 → Fin 1
s₅₈ₗ534 = (λ { fzero → fzero })

--   叶 535: 路径 (12, 11, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ535 : Fin 3 → Fin 1
s₅₈ₗ535 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 536: 路径 (12, 11, 7, 5, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ536 : Fin 1 → Fin 1
s₅₈ₗ536 = (λ { fzero → fzero })

--   叶 537: 路径 (12, 11, 7, 5, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ537 : Fin 3 → Fin 1
s₅₈ₗ537 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 538: 路径 (12, 11, 7, 5, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ538 : Fin 1 → Fin 1
s₅₈ₗ538 = (λ { fzero → fzero })

--   叶 539: 路径 (12, 11, 7, 5, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ539 : Fin 2 → Fin 1
s₅₈ₗ539 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 540: 路径 (12, 11, 7, 5, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ540 : Fin 3 → Fin 1
s₅₈ₗ540 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 541: 路径 (12, 11, 7, 5, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ541 : Fin 1 → Fin 1
s₅₈ₗ541 = (λ { fzero → fzero })

--   叶 542: 路径 (12, 11, 7, 5, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ542 : Fin 3 → Fin 1
s₅₈ₗ542 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 543: 路径 (12, 11, 7, 5, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ543 : Fin 1 → Fin 1
s₅₈ₗ543 = (λ { fzero → fzero })

--   叶 544: 路径 (12, 11, 7, 5, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ544 : Fin 2 → Fin 1
s₅₈ₗ544 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 545: 路径 (12, 11, 7, 5, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ545 : Fin 2 → Fin 1
s₅₈ₗ545 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 546: 路径 (12, 11, 7, 5, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ546 : Fin 1 → Fin 1
s₅₈ₗ546 = (λ { fzero → fzero })

--   叶 547: 路径 (12, 11, 7, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ547 : Fin 2 → Fin 1
s₅₈ₗ547 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 548: 路径 (12, 11, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ548 : Fin 3 → Fin 1
s₅₈ₗ548 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 549: 路径 (12, 11, 7, 6, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ549 : Fin 1 → Fin 1
s₅₈ₗ549 = (λ { fzero → fzero })

--   叶 550: 路径 (12, 11, 7, 6, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ550 : Fin 3 → Fin 1
s₅₈ₗ550 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 551: 路径 (12, 11, 7, 6, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ551 : Fin 1 → Fin 1
s₅₈ₗ551 = (λ { fzero → fzero })

--   叶 552: 路径 (12, 11, 7, 6, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ552 : Fin 2 → Fin 1
s₅₈ₗ552 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 553: 路径 (12, 11, 7, 6, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ553 : Fin 3 → Fin 1
s₅₈ₗ553 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 554: 路径 (12, 11, 7, 6, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ554 : Fin 1 → Fin 1
s₅₈ₗ554 = (λ { fzero → fzero })

--   叶 555: 路径 (12, 11, 7, 6, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ555 : Fin 3 → Fin 1
s₅₈ₗ555 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 556: 路径 (12, 11, 7, 6, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ556 : Fin 1 → Fin 1
s₅₈ₗ556 = (λ { fzero → fzero })

--   叶 557: 路径 (12, 11, 7, 6, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ557 : Fin 2 → Fin 1
s₅₈ₗ557 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 558: 路径 (12, 11, 7, 6, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ558 : Fin 2 → Fin 1
s₅₈ₗ558 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 559: 路径 (12, 11, 7, 6, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ559 : Fin 1 → Fin 1
s₅₈ₗ559 = (λ { fzero → fzero })

--   叶 560: 路径 (12, 11, 7, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ560 : Fin 3 → Fin 1
s₅₈ₗ560 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 561: 路径 (12, 11, 7, 6, 5, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ561 : Fin 1 → Fin 1
s₅₈ₗ561 = (λ { fzero → fzero })

--   叶 562: 路径 (12, 11, 7, 6, 5, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ562 : Fin 3 → Fin 1
s₅₈ₗ562 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 563: 路径 (12, 11, 7, 6, 5, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ563 : Fin 1 → Fin 1
s₅₈ₗ563 = (λ { fzero → fzero })

--   叶 564: 路径 (12, 11, 7, 6, 5, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ564 : Fin 2 → Fin 1
s₅₈ₗ564 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 565: 路径 (12, 11, 7, 6, 5, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ565 : Fin 3 → Fin 1
s₅₈ₗ565 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 566: 路径 (12, 11, 7, 6, 5, 3, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ566 : Fin 1 → Fin 1
s₅₈ₗ566 = (λ { fzero → fzero })

--   叶 567: 路径 (12, 11, 7, 6, 5, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ567 : Fin 3 → Fin 1
s₅₈ₗ567 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 568: 路径 (12, 11, 7, 6, 5, 3, 2, 1), 选格 [7], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ568 : Fin 1 → Fin 1
s₅₈ₗ568 = (λ { fzero → fzero })

--   叶 569: 路径 (12, 11, 7, 6, 5, 3, 2, 2), 选格 [6, 7], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ569 : Fin 2 → Fin 1
s₅₈ₗ569 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 570: 路径 (12, 11, 7, 6, 5, 3, 3), 选格 [5, 6], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ570 : Fin 2 → Fin 1
s₅₈ₗ570 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 571: 路径 (12, 11, 7, 6, 5, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ571 : Fin 1 → Fin 1
s₅₈ₗ571 = (λ { fzero → fzero })

--   叶 572: 路径 (12, 11, 7, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ572 : Fin 2 → Fin 1
s₅₈ₗ572 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 573: 路径 (12, 11, 7, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ573 : Fin 2 → Fin 1
s₅₈ₗ573 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 574: 路径 (12, 11, 7, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ574 : Fin 3 → Fin 1
s₅₈ₗ574 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 575: 路径 (12, 11, 7, 7, 1), 选格 [4], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ575 : Fin 1 → Fin 1
s₅₈ₗ575 = (λ { fzero → fzero })

--   叶 576: 路径 (12, 11, 7, 7, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ576 : Fin 3 → Fin 1
s₅₈ₗ576 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 577: 路径 (12, 11, 7, 7, 2, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ577 : Fin 1 → Fin 1
s₅₈ₗ577 = (λ { fzero → fzero })

--   叶 578: 路径 (12, 11, 7, 7, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ578 : Fin 2 → Fin 1
s₅₈ₗ578 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 579: 路径 (12, 11, 7, 7, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ579 : Fin 3 → Fin 1
s₅₈ₗ579 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 580: 路径 (12, 11, 7, 7, 3, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ580 : Fin 1 → Fin 1
s₅₈ₗ580 = (λ { fzero → fzero })

--   叶 581: 路径 (12, 11, 7, 7, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ581 : Fin 3 → Fin 1
s₅₈ₗ581 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 582: 路径 (12, 11, 7, 7, 3, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ582 : Fin 1 → Fin 1
s₅₈ₗ582 = (λ { fzero → fzero })

--   叶 583: 路径 (12, 11, 7, 7, 3, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ583 : Fin 2 → Fin 1
s₅₈ₗ583 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 584: 路径 (12, 11, 7, 7, 3, 3), 选格 [4, 5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ584 : Fin 2 → Fin 1
s₅₈ₗ584 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 585: 路径 (12, 11, 7, 7, 4), 选格 [4], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ585 : Fin 1 → Fin 1
s₅₈ₗ585 = (λ { fzero → fzero })

--   叶 586: 路径 (12, 11, 7, 7, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ586 : Fin 3 → Fin 1
s₅₈ₗ586 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 587: 路径 (12, 11, 7, 7, 5, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ587 : Fin 1 → Fin 1
s₅₈ₗ587 = (λ { fzero → fzero })

--   叶 588: 路径 (12, 11, 7, 7, 5, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ588 : Fin 3 → Fin 1
s₅₈ₗ588 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 589: 路径 (12, 11, 7, 7, 5, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ589 : Fin 1 → Fin 1
s₅₈ₗ589 = (λ { fzero → fzero })

--   叶 590: 路径 (12, 11, 7, 7, 5, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ590 : Fin 2 → Fin 1
s₅₈ₗ590 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 591: 路径 (12, 11, 7, 7, 5, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ591 : Fin 3 → Fin 1
s₅₈ₗ591 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 592: 路径 (12, 11, 7, 7, 5, 3, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ592 : Fin 1 → Fin 1
s₅₈ₗ592 = (λ { fzero → fzero })

--   叶 593: 路径 (12, 11, 7, 7, 5, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ593 : Fin 3 → Fin 1
s₅₈ₗ593 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 594: 路径 (12, 11, 7, 7, 5, 3, 2, 1), 选格 [7], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ594 : Fin 1 → Fin 1
s₅₈ₗ594 = (λ { fzero → fzero })

--   叶 595: 路径 (12, 11, 7, 7, 5, 3, 2, 2), 选格 [6, 7], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ595 : Fin 2 → Fin 1
s₅₈ₗ595 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 596: 路径 (12, 11, 7, 7, 5, 3, 3), 选格 [5, 6], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ596 : Fin 2 → Fin 1
s₅₈ₗ596 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 597: 路径 (12, 11, 7, 7, 5, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ597 : Fin 1 → Fin 1
s₅₈ₗ597 = (λ { fzero → fzero })

--   叶 598: 路径 (12, 11, 7, 7, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ598 : Fin 2 → Fin 1
s₅₈ₗ598 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 599: 路径 (12, 11, 7, 7, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ599 : Fin 3 → Fin 1
s₅₈ₗ599 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 600: 路径 (12, 11, 7, 7, 6, 1), 选格 [5], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ600 : Fin 1 → Fin 1
s₅₈ₗ600 = (λ { fzero → fzero })

--   叶 601: 路径 (12, 11, 7, 7, 6, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ601 : Fin 3 → Fin 1
s₅₈ₗ601 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 602: 路径 (12, 11, 7, 7, 6, 2, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ602 : Fin 1 → Fin 1
s₅₈ₗ602 = (λ { fzero → fzero })

--   叶 603: 路径 (12, 11, 7, 7, 6, 2, 2), 选格 [5, 6], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ603 : Fin 2 → Fin 1
s₅₈ₗ603 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 604: 路径 (12, 11, 7, 7, 6, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ604 : Fin 3 → Fin 1
s₅₈ₗ604 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 605: 路径 (12, 11, 7, 7, 6, 3, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ605 : Fin 1 → Fin 1
s₅₈ₗ605 = (λ { fzero → fzero })

--   叶 606: 路径 (12, 11, 7, 7, 6, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ606 : Fin 3 → Fin 1
s₅₈ₗ606 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 607: 路径 (12, 11, 7, 7, 6, 3, 2, 1), 选格 [7], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ607 : Fin 1 → Fin 1
s₅₈ₗ607 = (λ { fzero → fzero })

--   叶 608: 路径 (12, 11, 7, 7, 6, 3, 2, 2), 选格 [6, 7], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ608 : Fin 2 → Fin 1
s₅₈ₗ608 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 609: 路径 (12, 11, 7, 7, 6, 3, 3), 选格 [5, 6], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ609 : Fin 2 → Fin 1
s₅₈ₗ609 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 610: 路径 (12, 11, 7, 7, 6, 4), 选格 [5], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ610 : Fin 1 → Fin 1
s₅₈ₗ610 = (λ { fzero → fzero })

--   叶 611: 路径 (12, 11, 7, 7, 6, 5, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ611 : Fin 3 → Fin 1
s₅₈ₗ611 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 612: 路径 (12, 11, 7, 7, 6, 5, 1), 选格 [6], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ612 : Fin 1 → Fin 1
s₅₈ₗ612 = (λ { fzero → fzero })

--   叶 613: 路径 (12, 11, 7, 7, 6, 5, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ613 : Fin 3 → Fin 1
s₅₈ₗ613 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 614: 路径 (12, 11, 7, 7, 6, 5, 2, 1), 选格 [7], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ614 : Fin 1 → Fin 1
s₅₈ₗ614 = (λ { fzero → fzero })

--   叶 615: 路径 (12, 11, 7, 7, 6, 5, 2, 2), 选格 [6, 7], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ615 : Fin 2 → Fin 1
s₅₈ₗ615 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 616: 路径 (12, 11, 7, 7, 6, 5, 3, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ616 : Fin 3 → Fin 1
s₅₈ₗ616 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 617: 路径 (12, 11, 7, 7, 6, 5, 3, 1), 选格 [7], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ617 : Fin 1 → Fin 1
s₅₈ₗ617 = (λ { fzero → fzero })

--   叶 618: 路径 (12, 11, 7, 7, 6, 5, 3, 2, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ618 : Fin 3 → Fin 1
s₅₈ₗ618 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 619: 路径 (12, 11, 7, 7, 6, 5, 3, 2, 1), 选格 [8], 平面, 块 1; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ619 : Fin 1 → Fin 1
s₅₈ₗ619 = (λ { fzero → fzero })

--   叶 620: 路径 (12, 11, 7, 7, 6, 5, 3, 2, 2), 选格 [7, 8], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ620 : Fin 2 → Fin 1
s₅₈ₗ620 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 621: 路径 (12, 11, 7, 7, 6, 5, 3, 3), 选格 [6, 7], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ621 : Fin 2 → Fin 1
s₅₈ₗ621 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 622: 路径 (12, 11, 7, 7, 6, 5, 4), 选格 [6], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₅₈ₗ622 : Fin 1 → Fin 1
s₅₈ₗ622 = (λ { fzero → fzero })

--   叶 623: 路径 (12, 11, 7, 7, 6, 5, 5), 选格 [5, 6], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ623 : Fin 2 → Fin 1
s₅₈ₗ623 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 624: 路径 (12, 11, 7, 7, 6, 6), 选格 [4, 5], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₅₈ₗ624 : Fin 2 → Fin 1
s₅₈ₗ624 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 625: 路径 (12, 11, 7, 7, 7), 选格 [2, 3, 4], 平面, 块 7; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₅₈ₗ625 : Fin 3 → Fin 1
s₅₈ₗ625 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 626: 路径 (12, 11, 8), 选格 [2], 平面, 块 8; 证书: 轨道 16（backtracking, 11）
orth₅₈ₗ626 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₈ₚ8 c k) ⊗ (ω₅₈ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₈ₗ626 fzero fzero = refl
orth₅₈ₗ626 (fsuc fzero) fzero = refl

--   叶 627: 路径 (12, 11, 9), 选格 [2], 平面, 块 9; 证书: 轨道 16（backtracking, 11）
orth₅₈ₗ627 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₈ₚ9 c k) ⊗ (ω₅₈ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₈ₗ627 fzero fzero = refl
orth₅₈ₗ627 (fsuc fzero) fzero = refl

--   叶 628: 路径 (12, 11, 10), 选格 [2], 平面, 块 10; 证书: 轨道 16（backtracking, 11）
orth₅₈ₗ628 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₅₈ₚ10 c k) ⊗ (ω₅₈ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₅₈ₗ628 fzero fzero = refl
orth₅₈ₗ628 (fsuc fzero) fzero = refl

--   叶 629: 路径 (12, 11, 11), 选格 [1, 2], 平面, 块 11; 证书: 轨道 14（backtracking, 10）
orth₅₈ₗ629 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₅₈ₚ11 c k) ⊗ (ω₅₈ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₈ₗ629 fzero fzero = refl
orth₅₈ₗ629 fzero (fsuc fzero) = refl
orth₅₈ₗ629 (fsuc fzero) fzero = refl
orth₅₈ₗ629 (fsuc fzero) (fsuc fzero) = refl

--   叶 630: 路径 (12, 12), 选格 [0, 1], 平面, 块 12; 证书: 轨道 14（backtracking, 10）
orth₅₈ₗ630 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₅₈ₚ12 c k) ⊗ (ω₅₈ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₅₈ₗ630 fzero fzero = refl
orth₅₈ₗ630 fzero (fsuc fzero) = refl
orth₅₈ₗ630 (fsuc fzero) fzero = refl
orth₅₈ₗ630 (fsuc fzero) (fsuc fzero) = refl

-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）
tree₅₈ : BT 13 12 3 ω₅₈ (Pos 3) (Out 3) T₅₈ zero ε 13
tree₅₈ = node (s≤s (s≤s z≤n))
  (λ {
    fzero h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
         )
      )
  ; (fsuc fzero) h → (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ1 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc fzero)) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ4 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ3 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc fzero))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ9 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ8 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ6 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) h → (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ11 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ24 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ23 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ22 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ20 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ18 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ17 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ15 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ13 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₅₈ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ50 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ48 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ47 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ46 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ45 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ43 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ42 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ41 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ40 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ38 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ37 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ36 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ33 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ32 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ31 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ28 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ27 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ26 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ7 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ153 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ152 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ151 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ150 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ149 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ148 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ147 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ146 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ145 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ144 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ143 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ142 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ141 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ140 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ139 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ138 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ137 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ136 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ135 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ134 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ133 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ132 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ131 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ130 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ129 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ128 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ127 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ126 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ125 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ124 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ122 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ121 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ120 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ119 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ118 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ117 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ116 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ115 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ114 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ113 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ112 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ111 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ110 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ108 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ107 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ106 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ105 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ104 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ103 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ101 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ100 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ99 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ98 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ97 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ96 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ94 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ93 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ92 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ91 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ90 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ89 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ88 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ87 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ86 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ85 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ84 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ83 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ82 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ81 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ79 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ78 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ77 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ75 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ74 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ73 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ72 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ71 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ70 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ69 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ68 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ67 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ66 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ65 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ64 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ63 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ62 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ59 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ58 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ57 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ56 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ55 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ54 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ53 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ52 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ51 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) h → leaf 2 1 A₅₈ₚ8 (tab₁ fzero) (tab₁-inj fzero) orth₅₈ₗ154 11 hyp₅₈ₚ8 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) h → leaf 2 1 A₅₈ₚ9 (tab₁ fzero) (tab₁-inj fzero) orth₅₈ₗ155 11 hyp₅₈ₚ9 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) h → leaf 2 1 A₅₈ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₅₈ₗ156 11 hyp₅₈ₚ10 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₅₈ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₅₈ₗ314 10 hyp₅₈ₚ11 ≤-refl
       , leaf 2 1 A₅₈ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₅₈ₗ313 11 hyp₅₈ₚ10 ≤-refl
       , leaf 2 1 A₅₈ₚ9 (tab₁ fzero) (tab₁-inj fzero) orth₅₈ₗ312 11 hyp₅₈ₚ9 ≤-refl
       , leaf 2 1 A₅₈ₚ8 (tab₁ fzero) (tab₁-inj fzero) orth₅₈ₗ311 11 hyp₅₈ₚ8 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ7 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ310 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ309 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ308 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ307 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ306 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ305 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ304 (λ { fzero → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ303 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ302 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ301 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ300 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ299 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ298 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ297 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ296 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ295 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ294 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ293 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ292 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ291 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ290 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ289 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ288 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ287 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ286 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ285 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ284 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ283 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ282 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ281 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ280 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ279 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ278 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ277 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ276 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ275 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ274 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ273 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ272 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ271 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ270 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ269 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ268 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ267 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ266 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ265 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ264 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ263 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ262 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ261 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ260 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ259 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ258 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ257 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ256 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ255 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ254 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ253 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ252 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ251 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ250 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ249 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ248 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ247 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ246 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ245 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ244 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ243 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ242 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ241 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ240 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ239 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ238 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ237 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ236 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ235 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ234 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ233 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ232 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ231 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ230 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ229 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ228 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ227 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ226 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ225 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ224 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ223 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ222 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ221 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ220 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ219 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ218 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ217 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ216 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ215 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ214 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ213 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ212 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ211 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ210 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ209 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ208 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ207 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ206 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ205 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ204 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ203 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ202 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ201 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ200 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ199 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ198 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ197 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ196 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ195 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ194 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ193 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ192 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ191 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ190 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ189 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ188 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ186 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ185 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ184 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ183 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ182 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ181 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ180 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ179 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ178 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ177 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ176 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ175 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ174 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ173 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ172 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ171 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ170 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ169 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ168 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ167 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ166 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ165 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ164 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ163 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ162 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ161 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ160 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ159 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ158 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ157 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₅₈ₚ12 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₅₈ₗ630 10 hyp₅₈ₚ12 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₅₈ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₅₈ₗ629 10 hyp₅₈ₚ11 ≤-refl
          , leaf 2 1 A₅₈ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₅₈ₗ628 11 hyp₅₈ₚ10 ≤-refl
          , leaf 2 1 A₅₈ₚ9 (tab₁ fzero) (tab₁-inj fzero) orth₅₈ₗ627 11 hyp₅₈ₚ9 ≤-refl
          , leaf 2 1 A₅₈ₚ8 (tab₁ fzero) (tab₁-inj fzero) orth₅₈ₗ626 11 hyp₅₈ₚ8 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ7 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ625 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ624 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ623 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ622 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ621 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ620 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                            , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ619 (λ { fzero → refl }) ≤-refl)
                            , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                                 ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ618 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                                 )
                              )
                           )
                         , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ617 (λ { fzero → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ616 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ615 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ614 (λ { fzero → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ613 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ612 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ611 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ610 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ609 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ608 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ607 (λ { fzero → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ606 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ605 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ604 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ603 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ602 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ601 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ600 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ599 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ598 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ597 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ596 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ595 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ594 (λ { fzero → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ593 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ592 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ591 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ590 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ589 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ588 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ587 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ586 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ585 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ584 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ583 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ582 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ581 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ580 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ579 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ578 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ577 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ576 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ575 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ574 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ573 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ572 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ571 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ570 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ569 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ568 (λ { fzero → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ567 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ566 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ565 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ564 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ563 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ562 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ561 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ560 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ559 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ558 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ557 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ556 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ555 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ554 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ553 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ552 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ551 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ550 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ549 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ548 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ547 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ546 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ545 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ544 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ543 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ542 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ541 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ540 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ539 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ538 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ537 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ536 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ535 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ534 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ533 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ532 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ531 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ530 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ529 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ528 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ527 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ526 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ525 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ524 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ523 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ522 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ521 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ520 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ519 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ518 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ517 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ516 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ515 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ514 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ513 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ512 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ511 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ510 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ509 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ508 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ507 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ506 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ505 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ504 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ503 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ502 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ501 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ500 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ499 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ498 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ497 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ496 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ495 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ494 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ493 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ492 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ491 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ490 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ489 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ488 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ487 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ486 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ485 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ484 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ483 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ482 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ481 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ480 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ479 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ478 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ477 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ476 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ475 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ474 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ473 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ472 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , leaf 2 1 A₅₈ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₅₈ₗ471 11 hyp₅₈ₚ10 ≤-refl
       , leaf 2 1 A₅₈ₚ9 (tab₁ fzero) (tab₁-inj fzero) orth₅₈ₗ470 11 hyp₅₈ₚ9 ≤-refl
       , leaf 2 1 A₅₈ₚ8 (tab₁ fzero) (tab₁-inj fzero) orth₅₈ₗ469 11 hyp₅₈ₚ8 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ7 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ468 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ467 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ466 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ465 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ464 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ463 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                         , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ462 (λ { fzero → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ461 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ460 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ459 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ458 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ457 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ456 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ455 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ454 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ453 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ452 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ451 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ450 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ449 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ448 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ447 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ446 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ445 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ444 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ443 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ442 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ441 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ440 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ439 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ438 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ437 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ436 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ435 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ434 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ433 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ432 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ431 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ430 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ429 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ428 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ427 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ426 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ425 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ424 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ423 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ422 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ421 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ420 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ419 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ418 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ417 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ416 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ415 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ414 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ413 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ412 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ411 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ410 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ409 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ408 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ407 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ406 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ405 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ404 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ403 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ402 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ401 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ400 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ399 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ398 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ397 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ396 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ395 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ394 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ393 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ392 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ391 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ390 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ389 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ388 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ387 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ386 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ385 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ384 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ383 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ382 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ381 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ380 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ379 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ378 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ377 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ376 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ375 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ374 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ373 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ372 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ371 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ370 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ369 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ368 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ367 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ366 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ365 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ364 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ363 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ362 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ361 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ360 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ359 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ358 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ357 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ356 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ355 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ354 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ353 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ352 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ351 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ350 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ349 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ348 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ347 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ346 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ345 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ344 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ343 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ342 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ341 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ340 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ339 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ338 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ337 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ336 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ335 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ334 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ333 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ332 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ331 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ330 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ329 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ328 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ327 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₅₈ₚ4 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ326 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ325 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ324 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ323 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ322 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ321 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ320 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₅₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₅₈ₗ319 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ318 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ317 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₅₈ₚ1 (tab₁ fzero) (tab₁-inj fzero) s₅₈ₗ316 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₅₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₅₈ₗ315 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  })

-- ★★ 轨道 58 上的张量至少 12 项
V₅₈-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₈) r → 12 ≤ r
V₅₈-bound r ρ = bt-sound ω₅₈ (Pos 3) (Out 3) T₅₈ fzero cov₅₈ tree₅₈ r (rank-ix B₅₈ ρ)
