{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy60GF3
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 60, 界 12）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: 201 片叶子（直线 0、平面 201）、243 个内部节点、13 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 0 个）;
--   树里有叶子只选路径的一部分（一般 mask）; mask 的格数分布 {1: 80, 3: 121}; 5 个块用共用的正交性表, 其余逐片写。
--   目标平面: 轨道 9（flatten, 9）; 轨道 12（flatten, 9）; 轨道 16（backtracking, 11）。
--   模块的组织: 201 片叶子, 不超过 1000, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V₆₀-bound 都在这里。
--   理由是编译的峰值内存: 叶子少的条目一个模块就够了, 峰值不大（读数见 PROVEN §三十九）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V₆₀-bound: 轨道 60 上的张量至少 12 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（2596 行）, 不打算手读; 要读的话从 V₆₀-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy60GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₂; V₁₂-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₆; V₁₆-bound)

--------------------------------------------------------------------------------
-- §1 轨道 60: 001000000; 000020100; 000200021, 界 12
--------------------------------------------------------------------------------

B₆₀ : Fin 3 → Mat₃
B₆₀ fzero i j = (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))
B₆₀ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₆₀ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

T₆₀ : Fin 3 → Pos 3 → Out 3 → Trit
T₆₀ = ix B₆₀

-- 十三条候选限制到 V 上的泛函
ω₆₀ : Fin 13 → Fin 3 → Trit
ω₆₀ fzero = vec₃ T₁ T₀ T₀
ω₆₀ (fsuc fzero) = vec₃ T₀ T₀ T₂
ω₆₀ (fsuc (fsuc fzero)) = vec₃ T₁ T₀ T₂
ω₆₀ (fsuc (fsuc (fsuc fzero))) = vec₃ T₂ T₀ T₂
ω₆₀ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₀ T₂ T₀
ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₁ T₂ T₀
ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₂ T₂ T₀
ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₀ T₂ T₂
ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₁ T₂ T₂
ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₂ T₂ T₂
ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₀ T₂ T₁
ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₁ T₂ T₁
ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₂ T₂ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₆₀ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₆₀ i k))))
go₆₀ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₆₀ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₂ (ω₆₀ (fsuc fzero)) refl refl refl k))
go₆₀ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₁ (ω₆₀ (fsuc fzero)) refl refl refl k))
go₆₀ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₂ (ω₆₀ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₆₀ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₂ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₆₀ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₂ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₆₀ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₁ (ω₆₀ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₆₀ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₁ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₆₀ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₁ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₆₀ T₁ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₁ (ω₆₀ fzero) refl refl refl k))
go₆₀ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₂ (ω₆₀ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₆₀ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₁ (ω₆₀ (fsuc (fsuc fzero))) refl refl refl k))
go₆₀ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₂ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₆₀ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₂ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₆₀ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₂ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₆₀ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₁ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₆₀ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₁ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₆₀ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₁ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₆₀ T₂ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₂ (ω₆₀ fzero) refl refl refl k))
go₆₀ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₂ (ω₆₀ (fsuc (fsuc fzero))) refl refl refl k))
go₆₀ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₁ (ω₆₀ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₆₀ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₂ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₆₀ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₂ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₆₀ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₂ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₆₀ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₁ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₆₀ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₁ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₆₀ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₁ (ω₆₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))

cov₆₀ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₆₀ i k))))
cov₆₀ a (k , hk) = go₆₀ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 9（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 002200022（无转置）
L₆₀ₚ0 : Mat₃
L₆₀ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₀ₚ0 : Mat₃
R₆₀ₚ0 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₆₀ₚ0 : Mat₃
L̂₆₀ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₀ₚ0 : Mat₃
R̂₆₀ₚ0 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₀ₚ0 : Fin 2 → Mat₃
C₆₀ₚ0 k = (mm₃ L₆₀ₚ0 (mm₃ (B₉ k) R₆₀ₚ0))
A₆₀ₚ0 : Fin 2 → Fin 3 → Trit
A₆₀ₚ0 fzero = vec₃ T₀ T₀ T₂
A₆₀ₚ0 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₆₀ₚ0 : ∀ k i j → sumFin (λ l → (A₆₀ₚ0 k l) ⊗ (B₆₀ l i j)) ≡ (C₆₀ₚ0 k i j)
eqA₆₀ₚ0 fzero fzero fzero = refl
eqA₆₀ₚ0 fzero fzero (fsuc fzero) = refl
eqA₆₀ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ0 fzero (fsuc fzero) fzero = refl
eqA₆₀ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ0 (fsuc fzero) fzero fzero = refl
eqA₆₀ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₀ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₆₀ₚ0 (C₆₀ₚ0 k)) R̂₆₀ₚ0) i j ≡ (B₉ k i j)
eqB₆₀ₚ0 fzero fzero fzero = refl
eqB₆₀ₚ0 fzero fzero (fsuc fzero) = refl
eqB₆₀ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ0 fzero (fsuc fzero) fzero = refl
eqB₆₀ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ0 (fsuc fzero) fzero fzero = refl
eqB₆₀ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₀ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₀ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₀ₚ0 c k) ⊗ (T₆₀ k y z))) r → 9 ≤ r
hyp₆₀ₚ0 {r} ρ = V₉-bound r (transport-mat C₆₀ₚ0 L̂₆₀ₚ0 R̂₆₀ₚ0 B₉ eqB₆₀ₚ0 (to-basis C₆₀ₚ0 (leaf-coef B₆₀ A₆₀ₚ0 C₆₀ₚ0 eqA₆₀ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 81 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₀ₚ0 : Fin 1 → Fin 13
Sel₆₀ₚ0 fzero = fzero
o₆₀ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₀ₚ0 q ≡ i)) → sumFin (λ k → (A₆₀ₚ0 c k) ⊗ (ω₆₀ i k)) ≡ T₀
o₆₀ₚ0 fzero .(Sel₆₀ₚ0 fzero) (fzero , refl) = refl
o₆₀ₚ0 (fsuc fzero) .(Sel₆₀ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₀ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₀ₚ0 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₆₀ (Pos 3) (Out 3) T₆₀ (suc j) p b
lf₆₀ₚ0 pos pos-inj s pick h =
  leaf′ A₆₀ₚ0 pos pos-inj (λ q → Sel₆₀ₚ0 (s q)) pick (λ c q → o₆₀ₚ0 c (Sel₆₀ₚ0 (s q)) (s q , refl)) 9 hyp₆₀ₚ0 h

--   块 1: 目标轨道 12（flatten, 界 9）, 见证 q_l = 001010100, q_t = 000000000, s_r = 002020200（无转置）
L₆₀ₚ1 : Mat₃
L₆₀ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₆₀ₚ1 : Mat₃
R₆₀ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₆₀ₚ1 : Mat₃
L̂₆₀ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₆₀ₚ1 : Mat₃
R̂₆₀ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₆₀ₚ1 : Fin 2 → Mat₃
C₆₀ₚ1 k = (mm₃ L₆₀ₚ1 (mm₃ (B₁₂ k) R₆₀ₚ1))
A₆₀ₚ1 : Fin 2 → Fin 3 → Trit
A₆₀ₚ1 fzero = vec₃ T₀ T₁ T₀
A₆₀ₚ1 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₆₀ₚ1 : ∀ k i j → sumFin (λ l → (A₆₀ₚ1 k l) ⊗ (B₆₀ l i j)) ≡ (C₆₀ₚ1 k i j)
eqA₆₀ₚ1 fzero fzero fzero = refl
eqA₆₀ₚ1 fzero fzero (fsuc fzero) = refl
eqA₆₀ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ1 fzero (fsuc fzero) fzero = refl
eqA₆₀ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ1 (fsuc fzero) fzero fzero = refl
eqA₆₀ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₀ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₆₀ₚ1 (C₆₀ₚ1 k)) R̂₆₀ₚ1) i j ≡ (B₁₂ k i j)
eqB₆₀ₚ1 fzero fzero fzero = refl
eqB₆₀ₚ1 fzero fzero (fsuc fzero) = refl
eqB₆₀ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ1 fzero (fsuc fzero) fzero = refl
eqB₆₀ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ1 (fsuc fzero) fzero fzero = refl
eqB₆₀ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₀ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₀ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₀ₚ1 c k) ⊗ (T₆₀ k y z))) r → 9 ≤ r
hyp₆₀ₚ1 {r} ρ = V₁₂-bound r (transport-mat C₆₀ₚ1 L̂₆₀ₚ1 R̂₆₀ₚ1 B₁₂ eqB₆₀ₚ1 (to-basis C₆₀ₚ1 (leaf-coef B₆₀ A₆₀ₚ1 C₆₀ₚ1 eqA₆₀ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 27 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₀ₚ1 : Fin 1 → Fin 13
Sel₆₀ₚ1 fzero = (fsuc fzero)
o₆₀ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₀ₚ1 q ≡ i)) → sumFin (λ k → (A₆₀ₚ1 c k) ⊗ (ω₆₀ i k)) ≡ T₀
o₆₀ₚ1 fzero .(Sel₆₀ₚ1 fzero) (fzero , refl) = refl
o₆₀ₚ1 (fsuc fzero) .(Sel₆₀ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₀ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₀ₚ1 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₆₀ (Pos 3) (Out 3) T₆₀ (suc j) p b
lf₆₀ₚ1 pos pos-inj s pick h =
  leaf′ A₆₀ₚ1 pos pos-inj (λ q → Sel₆₀ₚ1 (s q)) pick (λ c q → o₆₀ₚ1 c (Sel₆₀ₚ1 (s q)) (s q , refl)) 9 hyp₆₀ₚ1 h

--   块 2: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 101001010, q_t = 000000000, s_r = 020200002（无转置）
L₆₀ₚ2 : Mat₃
L₆₀ₚ2 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₀ₚ2 : Mat₃
R₆₀ₚ2 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₀ₚ2 : Mat₃
L̂₆₀ₚ2 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₆₀ₚ2 : Mat₃
R̂₆₀ₚ2 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₀ₚ2 : Fin 2 → Mat₃
C₆₀ₚ2 k = (mm₃ L₆₀ₚ2 (mm₃ (B₁₆ k) R₆₀ₚ2))
A₆₀ₚ2 : Fin 2 → Fin 3 → Trit
A₆₀ₚ2 fzero = vec₃ T₀ T₁ T₀
A₆₀ₚ2 (fsuc fzero) = vec₃ T₁ T₀ T₁
eqA₆₀ₚ2 : ∀ k i j → sumFin (λ l → (A₆₀ₚ2 k l) ⊗ (B₆₀ l i j)) ≡ (C₆₀ₚ2 k i j)
eqA₆₀ₚ2 fzero fzero fzero = refl
eqA₆₀ₚ2 fzero fzero (fsuc fzero) = refl
eqA₆₀ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ2 fzero (fsuc fzero) fzero = refl
eqA₆₀ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ2 (fsuc fzero) fzero fzero = refl
eqA₆₀ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₀ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₆₀ₚ2 (C₆₀ₚ2 k)) R̂₆₀ₚ2) i j ≡ (B₁₆ k i j)
eqB₆₀ₚ2 fzero fzero fzero = refl
eqB₆₀ₚ2 fzero fzero (fsuc fzero) = refl
eqB₆₀ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ2 fzero (fsuc fzero) fzero = refl
eqB₆₀ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ2 (fsuc fzero) fzero fzero = refl
eqB₆₀ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₀ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₀ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₀ₚ2 c k) ⊗ (T₆₀ k y z))) r → 11 ≤ r
hyp₆₀ₚ2 {r} ρ = V₁₆-bound r (transport-mat C₆₀ₚ2 L̂₆₀ₚ2 R̂₆₀ₚ2 B₁₆ eqB₆₀ₚ2 (to-basis C₆₀ₚ2 (leaf-coef B₆₀ A₆₀ₚ2 C₆₀ₚ2 eqA₆₀ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 27 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₀ₚ2 : Fin 1 → Fin 13
Sel₆₀ₚ2 fzero = (fsuc (fsuc fzero))
o₆₀ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₀ₚ2 q ≡ i)) → sumFin (λ k → (A₆₀ₚ2 c k) ⊗ (ω₆₀ i k)) ≡ T₀
o₆₀ₚ2 fzero .(Sel₆₀ₚ2 fzero) (fzero , refl) = refl
o₆₀ₚ2 (fsuc fzero) .(Sel₆₀ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₀ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₀ₚ2 (s q)) → 12 ≤ m + 11 → BT 13 12 3 ω₆₀ (Pos 3) (Out 3) T₆₀ (suc j) p b
lf₆₀ₚ2 pos pos-inj s pick h =
  leaf′ A₆₀ₚ2 pos pos-inj (λ q → Sel₆₀ₚ2 (s q)) pick (λ c q → o₆₀ₚ2 c (Sel₆₀ₚ2 (s q)) (s q , refl)) 11 hyp₆₀ₚ2 h

--   块 3: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 201001010, q_t = 000000000, s_r = 020200002（无转置）
L₆₀ₚ3 : Mat₃
L₆₀ₚ3 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₀ₚ3 : Mat₃
R₆₀ₚ3 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₀ₚ3 : Mat₃
L̂₆₀ₚ3 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₆₀ₚ3 : Mat₃
R̂₆₀ₚ3 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₀ₚ3 : Fin 2 → Mat₃
C₆₀ₚ3 k = (mm₃ L₆₀ₚ3 (mm₃ (B₁₆ k) R₆₀ₚ3))
A₆₀ₚ3 : Fin 2 → Fin 3 → Trit
A₆₀ₚ3 fzero = vec₃ T₀ T₁ T₀
A₆₀ₚ3 (fsuc fzero) = vec₃ T₂ T₀ T₁
eqA₆₀ₚ3 : ∀ k i j → sumFin (λ l → (A₆₀ₚ3 k l) ⊗ (B₆₀ l i j)) ≡ (C₆₀ₚ3 k i j)
eqA₆₀ₚ3 fzero fzero fzero = refl
eqA₆₀ₚ3 fzero fzero (fsuc fzero) = refl
eqA₆₀ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ3 fzero (fsuc fzero) fzero = refl
eqA₆₀ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ3 (fsuc fzero) fzero fzero = refl
eqA₆₀ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₀ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₆₀ₚ3 (C₆₀ₚ3 k)) R̂₆₀ₚ3) i j ≡ (B₁₆ k i j)
eqB₆₀ₚ3 fzero fzero fzero = refl
eqB₆₀ₚ3 fzero fzero (fsuc fzero) = refl
eqB₆₀ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ3 fzero (fsuc fzero) fzero = refl
eqB₆₀ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ3 (fsuc fzero) fzero fzero = refl
eqB₆₀ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₀ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₀ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₀ₚ3 c k) ⊗ (T₆₀ k y z))) r → 11 ≤ r
hyp₆₀ₚ3 {r} ρ = V₁₆-bound r (transport-mat C₆₀ₚ3 L̂₆₀ₚ3 R̂₆₀ₚ3 B₁₆ eqB₆₀ₚ3 (to-basis C₆₀ₚ3 (leaf-coef B₆₀ A₆₀ₚ3 C₆₀ₚ3 eqA₆₀ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 27 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₀ₚ3 : Fin 1 → Fin 13
Sel₆₀ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₆₀ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₀ₚ3 q ≡ i)) → sumFin (λ k → (A₆₀ₚ3 c k) ⊗ (ω₆₀ i k)) ≡ T₀
o₆₀ₚ3 fzero .(Sel₆₀ₚ3 fzero) (fzero , refl) = refl
o₆₀ₚ3 (fsuc fzero) .(Sel₆₀ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₀ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₀ₚ3 (s q)) → 12 ≤ m + 11 → BT 13 12 3 ω₆₀ (Pos 3) (Out 3) T₆₀ (suc j) p b
lf₆₀ₚ3 pos pos-inj s pick h =
  leaf′ A₆₀ₚ3 pos pos-inj (λ q → Sel₆₀ₚ3 (s q)) pick (λ c q → o₆₀ₚ3 c (Sel₆₀ₚ3 (s q)) (s q , refl)) 11 hyp₆₀ₚ3 h

--   块 4: 目标轨道 12（flatten, 界 9）, 见证 q_l = 001010100, q_t = 000000000, s_r = 022100020（无转置）
L₆₀ₚ4 : Mat₃
L₆₀ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₆₀ₚ4 : Mat₃
R₆₀ₚ4 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₀ₚ4 : Mat₃
L̂₆₀ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₆₀ₚ4 : Mat₃
R̂₆₀ₚ4 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₆₀ₚ4 : Fin 2 → Mat₃
C₆₀ₚ4 k = (mm₃ L₆₀ₚ4 (mm₃ (B₁₂ k) R₆₀ₚ4))
A₆₀ₚ4 : Fin 2 → Fin 3 → Trit
A₆₀ₚ4 fzero = vec₃ T₀ T₀ T₂
A₆₀ₚ4 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₆₀ₚ4 : ∀ k i j → sumFin (λ l → (A₆₀ₚ4 k l) ⊗ (B₆₀ l i j)) ≡ (C₆₀ₚ4 k i j)
eqA₆₀ₚ4 fzero fzero fzero = refl
eqA₆₀ₚ4 fzero fzero (fsuc fzero) = refl
eqA₆₀ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ4 fzero (fsuc fzero) fzero = refl
eqA₆₀ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ4 (fsuc fzero) fzero fzero = refl
eqA₆₀ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₀ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₆₀ₚ4 (C₆₀ₚ4 k)) R̂₆₀ₚ4) i j ≡ (B₁₂ k i j)
eqB₆₀ₚ4 fzero fzero fzero = refl
eqB₆₀ₚ4 fzero fzero (fsuc fzero) = refl
eqB₆₀ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ4 fzero (fsuc fzero) fzero = refl
eqB₆₀ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ4 (fsuc fzero) fzero fzero = refl
eqB₆₀ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₀ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₀ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₀ₚ4 c k) ⊗ (T₆₀ k y z))) r → 9 ≤ r
hyp₆₀ₚ4 {r} ρ = V₁₂-bound r (transport-mat C₆₀ₚ4 L̂₆₀ₚ4 R̂₆₀ₚ4 B₁₂ eqB₆₀ₚ4 (to-basis C₆₀ₚ4 (leaf-coef B₆₀ A₆₀ₚ4 C₆₀ₚ4 eqA₆₀ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 9 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₀ₚ4 : Fin 1 → Fin 13
Sel₆₀ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₆₀ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₀ₚ4 q ≡ i)) → sumFin (λ k → (A₆₀ₚ4 c k) ⊗ (ω₆₀ i k)) ≡ T₀
o₆₀ₚ4 fzero .(Sel₆₀ₚ4 fzero) (fzero , refl) = refl
o₆₀ₚ4 (fsuc fzero) .(Sel₆₀ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₀ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₀ₚ4 (s q)) → 12 ≤ m + 9 → BT 13 12 3 ω₆₀ (Pos 3) (Out 3) T₆₀ (suc j) p b
lf₆₀ₚ4 pos pos-inj s pick h =
  leaf′ A₆₀ₚ4 pos pos-inj (λ q → Sel₆₀ₚ4 (s q)) pick (λ c q → o₆₀ₚ4 c (Sel₆₀ₚ4 (s q)) (s q , refl)) 9 hyp₆₀ₚ4 h

--   块 5: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 210001010, q_t = 000000000, s_r = 200010022（无转置）
L₆₀ₚ5 : Mat₃
L₆₀ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₀ₚ5 : Mat₃
R₆₀ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₀ₚ5 : Mat₃
L̂₆₀ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₆₀ₚ5 : Mat₃
R̂₆₀ₚ5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₀ₚ5 : Fin 2 → Mat₃
C₆₀ₚ5 k = (mm₃ L₆₀ₚ5 (mm₃ (B₁₆ k) R₆₀ₚ5))
A₆₀ₚ5 : Fin 2 → Fin 3 → Trit
A₆₀ₚ5 fzero = vec₃ T₀ T₀ T₁
A₆₀ₚ5 (fsuc fzero) = vec₃ T₂ T₂ T₀
eqA₆₀ₚ5 : ∀ k i j → sumFin (λ l → (A₆₀ₚ5 k l) ⊗ (B₆₀ l i j)) ≡ (C₆₀ₚ5 k i j)
eqA₆₀ₚ5 fzero fzero fzero = refl
eqA₆₀ₚ5 fzero fzero (fsuc fzero) = refl
eqA₆₀ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ5 fzero (fsuc fzero) fzero = refl
eqA₆₀ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ5 (fsuc fzero) fzero fzero = refl
eqA₆₀ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₀ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₆₀ₚ5 (C₆₀ₚ5 k)) R̂₆₀ₚ5) i j ≡ (B₁₆ k i j)
eqB₆₀ₚ5 fzero fzero fzero = refl
eqB₆₀ₚ5 fzero fzero (fsuc fzero) = refl
eqB₆₀ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ5 fzero (fsuc fzero) fzero = refl
eqB₆₀ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ5 (fsuc fzero) fzero fzero = refl
eqB₆₀ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₀ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₀ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₀ₚ5 c k) ⊗ (T₆₀ k y z))) r → 11 ≤ r
hyp₆₀ₚ5 {r} ρ = V₁₆-bound r (transport-mat C₆₀ₚ5 L̂₆₀ₚ5 R̂₆₀ₚ5 B₁₆ eqB₆₀ₚ5 (to-basis C₆₀ₚ5 (leaf-coef B₆₀ A₆₀ₚ5 C₆₀ₚ5 eqA₆₀ₚ5 ρ)))


--   块 6: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 110001010, q_t = 000000000, s_r = 200010022（无转置）
L₆₀ₚ6 : Mat₃
L₆₀ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₀ₚ6 : Mat₃
R₆₀ₚ6 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₀ₚ6 : Mat₃
L̂₆₀ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₆₀ₚ6 : Mat₃
R̂₆₀ₚ6 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₀ₚ6 : Fin 2 → Mat₃
C₆₀ₚ6 k = (mm₃ L₆₀ₚ6 (mm₃ (B₁₆ k) R₆₀ₚ6))
A₆₀ₚ6 : Fin 2 → Fin 3 → Trit
A₆₀ₚ6 fzero = vec₃ T₀ T₀ T₁
A₆₀ₚ6 (fsuc fzero) = vec₃ T₁ T₂ T₀
eqA₆₀ₚ6 : ∀ k i j → sumFin (λ l → (A₆₀ₚ6 k l) ⊗ (B₆₀ l i j)) ≡ (C₆₀ₚ6 k i j)
eqA₆₀ₚ6 fzero fzero fzero = refl
eqA₆₀ₚ6 fzero fzero (fsuc fzero) = refl
eqA₆₀ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ6 fzero (fsuc fzero) fzero = refl
eqA₆₀ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ6 (fsuc fzero) fzero fzero = refl
eqA₆₀ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₀ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₆₀ₚ6 (C₆₀ₚ6 k)) R̂₆₀ₚ6) i j ≡ (B₁₆ k i j)
eqB₆₀ₚ6 fzero fzero fzero = refl
eqB₆₀ₚ6 fzero fzero (fsuc fzero) = refl
eqB₆₀ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ6 fzero (fsuc fzero) fzero = refl
eqB₆₀ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ6 (fsuc fzero) fzero fzero = refl
eqB₆₀ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₀ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₀ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₀ₚ6 c k) ⊗ (T₆₀ k y z))) r → 11 ≤ r
hyp₆₀ₚ6 {r} ρ = V₁₆-bound r (transport-mat C₆₀ₚ6 L̂₆₀ₚ6 R̂₆₀ₚ6 B₁₆ eqB₆₀ₚ6 (to-basis C₆₀ₚ6 (leaf-coef B₆₀ A₆₀ₚ6 C₆₀ₚ6 eqA₆₀ₚ6 ρ)))


--   块 7: 目标轨道 12（flatten, 界 9）, 见证 q_l = 001010100, q_t = 000000000, s_r = 112120220（无转置）
L₆₀ₚ7 : Mat₃
L₆₀ₚ7 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₆₀ₚ7 : Mat₃
R₆₀ₚ7 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₀ₚ7 : Mat₃
L̂₆₀ₚ7 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₆₀ₚ7 : Mat₃
R̂₆₀ₚ7 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₆₀ₚ7 : Fin 2 → Mat₃
C₆₀ₚ7 k = (mm₃ L₆₀ₚ7 (mm₃ (B₁₂ k) R₆₀ₚ7))
A₆₀ₚ7 : Fin 2 → Fin 3 → Trit
A₆₀ₚ7 fzero = vec₃ T₀ T₂ T₁
A₆₀ₚ7 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₆₀ₚ7 : ∀ k i j → sumFin (λ l → (A₆₀ₚ7 k l) ⊗ (B₆₀ l i j)) ≡ (C₆₀ₚ7 k i j)
eqA₆₀ₚ7 fzero fzero fzero = refl
eqA₆₀ₚ7 fzero fzero (fsuc fzero) = refl
eqA₆₀ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ7 fzero (fsuc fzero) fzero = refl
eqA₆₀ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ7 (fsuc fzero) fzero fzero = refl
eqA₆₀ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₀ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₆₀ₚ7 (C₆₀ₚ7 k)) R̂₆₀ₚ7) i j ≡ (B₁₂ k i j)
eqB₆₀ₚ7 fzero fzero fzero = refl
eqB₆₀ₚ7 fzero fzero (fsuc fzero) = refl
eqB₆₀ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ7 fzero (fsuc fzero) fzero = refl
eqB₆₀ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ7 (fsuc fzero) fzero fzero = refl
eqB₆₀ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₀ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₀ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₀ₚ7 c k) ⊗ (T₆₀ k y z))) r → 9 ≤ r
hyp₆₀ₚ7 {r} ρ = V₁₂-bound r (transport-mat C₆₀ₚ7 L̂₆₀ₚ7 R̂₆₀ₚ7 B₁₂ eqB₆₀ₚ7 (to-basis C₆₀ₚ7 (leaf-coef B₆₀ A₆₀ₚ7 C₆₀ₚ7 eqA₆₀ₚ7 ρ)))


--   块 8: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 221001010, q_t = 000000000, s_r = 210110112（无转置）
L₆₀ₚ8 : Mat₃
L₆₀ₚ8 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₀ₚ8 : Mat₃
R₆₀ₚ8 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₀ₚ8 : Mat₃
L̂₆₀ₚ8 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₆₀ₚ8 : Mat₃
R̂₆₀ₚ8 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₀ₚ8 : Fin 2 → Mat₃
C₆₀ₚ8 k = (mm₃ L₆₀ₚ8 (mm₃ (B₁₆ k) R₆₀ₚ8))
A₆₀ₚ8 : Fin 2 → Fin 3 → Trit
A₆₀ₚ8 fzero = vec₃ T₀ T₁ T₂
A₆₀ₚ8 (fsuc fzero) = vec₃ T₂ T₁ T₁
eqA₆₀ₚ8 : ∀ k i j → sumFin (λ l → (A₆₀ₚ8 k l) ⊗ (B₆₀ l i j)) ≡ (C₆₀ₚ8 k i j)
eqA₆₀ₚ8 fzero fzero fzero = refl
eqA₆₀ₚ8 fzero fzero (fsuc fzero) = refl
eqA₆₀ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ8 fzero (fsuc fzero) fzero = refl
eqA₆₀ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ8 (fsuc fzero) fzero fzero = refl
eqA₆₀ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₀ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₆₀ₚ8 (C₆₀ₚ8 k)) R̂₆₀ₚ8) i j ≡ (B₁₆ k i j)
eqB₆₀ₚ8 fzero fzero fzero = refl
eqB₆₀ₚ8 fzero fzero (fsuc fzero) = refl
eqB₆₀ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ8 fzero (fsuc fzero) fzero = refl
eqB₆₀ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ8 (fsuc fzero) fzero fzero = refl
eqB₆₀ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₀ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₀ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₀ₚ8 c k) ⊗ (T₆₀ k y z))) r → 11 ≤ r
hyp₆₀ₚ8 {r} ρ = V₁₆-bound r (transport-mat C₆₀ₚ8 L̂₆₀ₚ8 R̂₆₀ₚ8 B₁₆ eqB₆₀ₚ8 (to-basis C₆₀ₚ8 (leaf-coef B₆₀ A₆₀ₚ8 C₆₀ₚ8 eqA₆₀ₚ8 ρ)))


--   块 9: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 121001010, q_t = 000000000, s_r = 210110112（无转置）
L₆₀ₚ9 : Mat₃
L₆₀ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₀ₚ9 : Mat₃
R₆₀ₚ9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₀ₚ9 : Mat₃
L̂₆₀ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₆₀ₚ9 : Mat₃
R̂₆₀ₚ9 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₀ₚ9 : Fin 2 → Mat₃
C₆₀ₚ9 k = (mm₃ L₆₀ₚ9 (mm₃ (B₁₆ k) R₆₀ₚ9))
A₆₀ₚ9 : Fin 2 → Fin 3 → Trit
A₆₀ₚ9 fzero = vec₃ T₀ T₁ T₂
A₆₀ₚ9 (fsuc fzero) = vec₃ T₁ T₁ T₁
eqA₆₀ₚ9 : ∀ k i j → sumFin (λ l → (A₆₀ₚ9 k l) ⊗ (B₆₀ l i j)) ≡ (C₆₀ₚ9 k i j)
eqA₆₀ₚ9 fzero fzero fzero = refl
eqA₆₀ₚ9 fzero fzero (fsuc fzero) = refl
eqA₆₀ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ9 fzero (fsuc fzero) fzero = refl
eqA₆₀ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ9 (fsuc fzero) fzero fzero = refl
eqA₆₀ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₀ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₆₀ₚ9 (C₆₀ₚ9 k)) R̂₆₀ₚ9) i j ≡ (B₁₆ k i j)
eqB₆₀ₚ9 fzero fzero fzero = refl
eqB₆₀ₚ9 fzero fzero (fsuc fzero) = refl
eqB₆₀ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ9 fzero (fsuc fzero) fzero = refl
eqB₆₀ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ9 (fsuc fzero) fzero fzero = refl
eqB₆₀ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₀ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₀ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₀ₚ9 c k) ⊗ (T₆₀ k y z))) r → 11 ≤ r
hyp₆₀ₚ9 {r} ρ = V₁₆-bound r (transport-mat C₆₀ₚ9 L̂₆₀ₚ9 R̂₆₀ₚ9 B₁₆ eqB₆₀ₚ9 (to-basis C₆₀ₚ9 (leaf-coef B₆₀ A₆₀ₚ9 C₆₀ₚ9 eqA₆₀ₚ9 ρ)))


--   块 10: 目标轨道 12（flatten, 界 9）, 见证 q_l = 001010100, q_t = 000000000, s_r = 212110120（无转置）
L₆₀ₚ10 : Mat₃
L₆₀ₚ10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₆₀ₚ10 : Mat₃
R₆₀ₚ10 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₀ₚ10 : Mat₃
L̂₆₀ₚ10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₆₀ₚ10 : Mat₃
R̂₆₀ₚ10 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₆₀ₚ10 : Fin 2 → Mat₃
C₆₀ₚ10 k = (mm₃ L₆₀ₚ10 (mm₃ (B₁₂ k) R₆₀ₚ10))
A₆₀ₚ10 : Fin 2 → Fin 3 → Trit
A₆₀ₚ10 fzero = vec₃ T₀ T₁ T₁
A₆₀ₚ10 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₆₀ₚ10 : ∀ k i j → sumFin (λ l → (A₆₀ₚ10 k l) ⊗ (B₆₀ l i j)) ≡ (C₆₀ₚ10 k i j)
eqA₆₀ₚ10 fzero fzero fzero = refl
eqA₆₀ₚ10 fzero fzero (fsuc fzero) = refl
eqA₆₀ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ10 fzero (fsuc fzero) fzero = refl
eqA₆₀ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ10 (fsuc fzero) fzero fzero = refl
eqA₆₀ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₀ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₆₀ₚ10 (C₆₀ₚ10 k)) R̂₆₀ₚ10) i j ≡ (B₁₂ k i j)
eqB₆₀ₚ10 fzero fzero fzero = refl
eqB₆₀ₚ10 fzero fzero (fsuc fzero) = refl
eqB₆₀ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ10 fzero (fsuc fzero) fzero = refl
eqB₆₀ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ10 (fsuc fzero) fzero fzero = refl
eqB₆₀ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₀ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₀ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₀ₚ10 c k) ⊗ (T₆₀ k y z))) r → 9 ≤ r
hyp₆₀ₚ10 {r} ρ = V₁₂-bound r (transport-mat C₆₀ₚ10 L̂₆₀ₚ10 R̂₆₀ₚ10 B₁₂ eqB₆₀ₚ10 (to-basis C₆₀ₚ10 (leaf-coef B₆₀ A₆₀ₚ10 C₆₀ₚ10 eqA₆₀ₚ10 ρ)))


--   块 11: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 111001010, q_t = 000000000, s_r = 110120212（无转置）
L₆₀ₚ11 : Mat₃
L₆₀ₚ11 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₀ₚ11 : Mat₃
R₆₀ₚ11 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₀ₚ11 : Mat₃
L̂₆₀ₚ11 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₆₀ₚ11 : Mat₃
R̂₆₀ₚ11 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₀ₚ11 : Fin 2 → Mat₃
C₆₀ₚ11 k = (mm₃ L₆₀ₚ11 (mm₃ (B₁₆ k) R₆₀ₚ11))
A₆₀ₚ11 : Fin 2 → Fin 3 → Trit
A₆₀ₚ11 fzero = vec₃ T₀ T₁ T₁
A₆₀ₚ11 (fsuc fzero) = vec₃ T₁ T₂ T₁
eqA₆₀ₚ11 : ∀ k i j → sumFin (λ l → (A₆₀ₚ11 k l) ⊗ (B₆₀ l i j)) ≡ (C₆₀ₚ11 k i j)
eqA₆₀ₚ11 fzero fzero fzero = refl
eqA₆₀ₚ11 fzero fzero (fsuc fzero) = refl
eqA₆₀ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ11 fzero (fsuc fzero) fzero = refl
eqA₆₀ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ11 (fsuc fzero) fzero fzero = refl
eqA₆₀ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₀ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₆₀ₚ11 (C₆₀ₚ11 k)) R̂₆₀ₚ11) i j ≡ (B₁₆ k i j)
eqB₆₀ₚ11 fzero fzero fzero = refl
eqB₆₀ₚ11 fzero fzero (fsuc fzero) = refl
eqB₆₀ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ11 fzero (fsuc fzero) fzero = refl
eqB₆₀ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ11 (fsuc fzero) fzero fzero = refl
eqB₆₀ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₀ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₀ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₀ₚ11 c k) ⊗ (T₆₀ k y z))) r → 11 ≤ r
hyp₆₀ₚ11 {r} ρ = V₁₆-bound r (transport-mat C₆₀ₚ11 L̂₆₀ₚ11 R̂₆₀ₚ11 B₁₆ eqB₆₀ₚ11 (to-basis C₆₀ₚ11 (leaf-coef B₆₀ A₆₀ₚ11 C₆₀ₚ11 eqA₆₀ₚ11 ρ)))


--   块 12: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 211001010, q_t = 000000000, s_r = 110120212（无转置）
L₆₀ₚ12 : Mat₃
L₆₀ₚ12 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₀ₚ12 : Mat₃
R₆₀ₚ12 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₀ₚ12 : Mat₃
L̂₆₀ₚ12 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₆₀ₚ12 : Mat₃
R̂₆₀ₚ12 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₀ₚ12 : Fin 2 → Mat₃
C₆₀ₚ12 k = (mm₃ L₆₀ₚ12 (mm₃ (B₁₆ k) R₆₀ₚ12))
A₆₀ₚ12 : Fin 2 → Fin 3 → Trit
A₆₀ₚ12 fzero = vec₃ T₀ T₁ T₁
A₆₀ₚ12 (fsuc fzero) = vec₃ T₂ T₂ T₁
eqA₆₀ₚ12 : ∀ k i j → sumFin (λ l → (A₆₀ₚ12 k l) ⊗ (B₆₀ l i j)) ≡ (C₆₀ₚ12 k i j)
eqA₆₀ₚ12 fzero fzero fzero = refl
eqA₆₀ₚ12 fzero fzero (fsuc fzero) = refl
eqA₆₀ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ12 fzero (fsuc fzero) fzero = refl
eqA₆₀ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ12 (fsuc fzero) fzero fzero = refl
eqA₆₀ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₀ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₆₀ₚ12 (C₆₀ₚ12 k)) R̂₆₀ₚ12) i j ≡ (B₁₆ k i j)
eqB₆₀ₚ12 fzero fzero fzero = refl
eqB₆₀ₚ12 fzero fzero (fsuc fzero) = refl
eqB₆₀ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ12 fzero (fsuc fzero) fzero = refl
eqB₆₀ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ12 (fsuc fzero) fzero fzero = refl
eqB₆₀ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₀ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₀ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₀ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₀ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₀ₚ12 c k) ⊗ (T₆₀ k y z))) r → 11 ≤ r
hyp₆₀ₚ12 {r} ρ = V₁₆-bound r (transport-mat C₆₀ₚ12 L̂₆₀ₚ12 R̂₆₀ₚ12 B₁₆ eqB₆₀ₚ12 (to-basis C₆₀ₚ12 (leaf-coef B₆₀ A₆₀ₚ12 C₆₀ₚ12 eqA₆₀ₚ12 ρ)))


-- 叶子（201 片: 直线 0、平面 201）: 路径、mask 选中的格（证书从最早的一格数起; 内核的 path-nth 从最新数起, 所以格取 n−1−格）
--   叶 0: 路径 (0, 0, 0), 选格 [0, 1, 2], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ0 : Fin 3 → Fin 1
s₆₀ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1: 路径 (1, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ1 : Fin 3 → Fin 1
s₆₀ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2: 路径 (1, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ2 : Fin 3 → Fin 1
s₆₀ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 3: 路径 (1, 1, 1), 选格 [0, 1, 2], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ3 : Fin 3 → Fin 1
s₆₀ₗ3 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 4: 路径 (2), 选格 [0], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ4 : Fin 1 → Fin 1
s₆₀ₗ4 = (λ { fzero → fzero })

--   叶 5: 路径 (3), 选格 [0], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ5 : Fin 1 → Fin 1
s₆₀ₗ5 = (λ { fzero → fzero })

--   叶 6: 路径 (4, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ6 : Fin 3 → Fin 1
s₆₀ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 7: 路径 (4, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ7 : Fin 3 → Fin 1
s₆₀ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 8: 路径 (4, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ8 : Fin 3 → Fin 1
s₆₀ₗ8 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 9: 路径 (4, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ9 : Fin 3 → Fin 1
s₆₀ₗ9 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 10: 路径 (4, 2), 选格 [1], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ10 : Fin 1 → Fin 1
s₆₀ₗ10 = (λ { fzero → fzero })

--   叶 11: 路径 (4, 3), 选格 [1], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ11 : Fin 1 → Fin 1
s₆₀ₗ11 = (λ { fzero → fzero })

--   叶 12: 路径 (4, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ12 : Fin 3 → Fin 1
s₆₀ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 13: 路径 (4, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ13 : Fin 3 → Fin 1
s₆₀ₗ13 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 14: 路径 (4, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ14 : Fin 3 → Fin 1
s₆₀ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 15: 路径 (4, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ15 : Fin 3 → Fin 1
s₆₀ₗ15 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 16: 路径 (4, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ16 : Fin 1 → Fin 1
s₆₀ₗ16 = (λ { fzero → fzero })

--   叶 17: 路径 (4, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ17 : Fin 1 → Fin 1
s₆₀ₗ17 = (λ { fzero → fzero })

--   叶 18: 路径 (4, 4, 4), 选格 [0, 1, 2], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ18 : Fin 3 → Fin 1
s₆₀ₗ18 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 19: 路径 (5), 选格 [0], 平面, 块 5; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ19 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ5 c k) ⊗ (ω₆₀ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ19 fzero fzero = refl
orth₆₀ₗ19 (fsuc fzero) fzero = refl

--   叶 20: 路径 (6), 选格 [0], 平面, 块 6; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ20 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ6 c k) ⊗ (ω₆₀ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ20 fzero fzero = refl
orth₆₀ₗ20 (fsuc fzero) fzero = refl

--   叶 21: 路径 (7, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ21 : Fin 3 → Fin 1
s₆₀ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 22: 路径 (7, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ22 : Fin 3 → Fin 1
s₆₀ₗ22 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 23: 路径 (7, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ23 : Fin 3 → Fin 1
s₆₀ₗ23 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 24: 路径 (7, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ24 : Fin 3 → Fin 1
s₆₀ₗ24 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 25: 路径 (7, 2), 选格 [1], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ25 : Fin 1 → Fin 1
s₆₀ₗ25 = (λ { fzero → fzero })

--   叶 26: 路径 (7, 3), 选格 [1], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ26 : Fin 1 → Fin 1
s₆₀ₗ26 = (λ { fzero → fzero })

--   叶 27: 路径 (7, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ27 : Fin 3 → Fin 1
s₆₀ₗ27 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 28: 路径 (7, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ28 : Fin 3 → Fin 1
s₆₀ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 29: 路径 (7, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ29 : Fin 3 → Fin 1
s₆₀ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 30: 路径 (7, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ30 : Fin 3 → Fin 1
s₆₀ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 31: 路径 (7, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ31 : Fin 1 → Fin 1
s₆₀ₗ31 = (λ { fzero → fzero })

--   叶 32: 路径 (7, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ32 : Fin 1 → Fin 1
s₆₀ₗ32 = (λ { fzero → fzero })

--   叶 33: 路径 (7, 4, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ33 : Fin 3 → Fin 1
s₆₀ₗ33 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 34: 路径 (7, 4, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ34 : Fin 3 → Fin 1
s₆₀ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 35: 路径 (7, 4, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ35 : Fin 3 → Fin 1
s₆₀ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 36: 路径 (7, 4, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ36 : Fin 3 → Fin 1
s₆₀ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 37: 路径 (7, 4, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ37 : Fin 1 → Fin 1
s₆₀ₗ37 = (λ { fzero → fzero })

--   叶 38: 路径 (7, 4, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ38 : Fin 1 → Fin 1
s₆₀ₗ38 = (λ { fzero → fzero })

--   叶 39: 路径 (7, 4, 4, 4), 选格 [1, 2, 3], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ39 : Fin 3 → Fin 1
s₆₀ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 40: 路径 (7, 5), 选格 [1], 平面, 块 5; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ40 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ5 c k) ⊗ (ω₆₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ40 fzero fzero = refl
orth₆₀ₗ40 (fsuc fzero) fzero = refl

--   叶 41: 路径 (7, 6), 选格 [1], 平面, 块 6; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ41 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ6 c k) ⊗ (ω₆₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ41 fzero fzero = refl
orth₆₀ₗ41 (fsuc fzero) fzero = refl

--   叶 42: 路径 (7, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ42 : Fin 3 → Fin 1
s₆₀ₗ42 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 43: 路径 (7, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ43 : Fin 3 → Fin 1
s₆₀ₗ43 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 44: 路径 (7, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ44 : Fin 3 → Fin 1
s₆₀ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 45: 路径 (7, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ45 : Fin 3 → Fin 1
s₆₀ₗ45 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 46: 路径 (7, 7, 2), 选格 [2], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ46 : Fin 1 → Fin 1
s₆₀ₗ46 = (λ { fzero → fzero })

--   叶 47: 路径 (7, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ47 : Fin 1 → Fin 1
s₆₀ₗ47 = (λ { fzero → fzero })

--   叶 48: 路径 (7, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ48 : Fin 3 → Fin 1
s₆₀ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 49: 路径 (7, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ49 : Fin 3 → Fin 1
s₆₀ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 50: 路径 (7, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ50 : Fin 3 → Fin 1
s₆₀ₗ50 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 51: 路径 (7, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ51 : Fin 3 → Fin 1
s₆₀ₗ51 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 52: 路径 (7, 7, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ52 : Fin 1 → Fin 1
s₆₀ₗ52 = (λ { fzero → fzero })

--   叶 53: 路径 (7, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ53 : Fin 1 → Fin 1
s₆₀ₗ53 = (λ { fzero → fzero })

--   叶 54: 路径 (7, 7, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ54 : Fin 3 → Fin 1
s₆₀ₗ54 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 55: 路径 (7, 7, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ55 : Fin 3 → Fin 1
s₆₀ₗ55 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 56: 路径 (7, 7, 4, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ56 : Fin 3 → Fin 1
s₆₀ₗ56 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 57: 路径 (7, 7, 4, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ57 : Fin 3 → Fin 1
s₆₀ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 58: 路径 (7, 7, 4, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ58 : Fin 1 → Fin 1
s₆₀ₗ58 = (λ { fzero → fzero })

--   叶 59: 路径 (7, 7, 4, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ59 : Fin 1 → Fin 1
s₆₀ₗ59 = (λ { fzero → fzero })

--   叶 60: 路径 (7, 7, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ60 : Fin 3 → Fin 1
s₆₀ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 61: 路径 (7, 7, 5), 选格 [2], 平面, 块 5; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ61 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ5 c k) ⊗ (ω₆₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ61 fzero fzero = refl
orth₆₀ₗ61 (fsuc fzero) fzero = refl

--   叶 62: 路径 (7, 7, 6), 选格 [2], 平面, 块 6; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ62 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ6 c k) ⊗ (ω₆₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ62 fzero fzero = refl
orth₆₀ₗ62 (fsuc fzero) fzero = refl

--   叶 63: 路径 (7, 7, 7), 选格 [0, 1, 2], 平面, 块 7; 证书: 轨道 12（flatten, 9）
orth₆₀ₗ63 : ∀ (c : Fin 2) (q : Fin 3) → sumFin (λ k → (A₆₀ₚ7 c k) ⊗ (ω₆₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₀ₗ63 fzero fzero = refl
orth₆₀ₗ63 fzero (fsuc fzero) = refl
orth₆₀ₗ63 fzero (fsuc (fsuc fzero)) = refl
orth₆₀ₗ63 (fsuc fzero) fzero = refl
orth₆₀ₗ63 (fsuc fzero) (fsuc fzero) = refl
orth₆₀ₗ63 (fsuc fzero) (fsuc (fsuc fzero)) = refl

--   叶 64: 路径 (8), 选格 [0], 平面, 块 8; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ64 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ8 c k) ⊗ (ω₆₀ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ64 fzero fzero = refl
orth₆₀ₗ64 (fsuc fzero) fzero = refl

--   叶 65: 路径 (9), 选格 [0], 平面, 块 9; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ65 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ9 c k) ⊗ (ω₆₀ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ65 fzero fzero = refl
orth₆₀ₗ65 (fsuc fzero) fzero = refl

--   叶 66: 路径 (10, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ66 : Fin 3 → Fin 1
s₆₀ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 67: 路径 (10, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ67 : Fin 3 → Fin 1
s₆₀ₗ67 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 68: 路径 (10, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ68 : Fin 3 → Fin 1
s₆₀ₗ68 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 69: 路径 (10, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ69 : Fin 3 → Fin 1
s₆₀ₗ69 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 70: 路径 (10, 2), 选格 [1], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ70 : Fin 1 → Fin 1
s₆₀ₗ70 = (λ { fzero → fzero })

--   叶 71: 路径 (10, 3), 选格 [1], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ71 : Fin 1 → Fin 1
s₆₀ₗ71 = (λ { fzero → fzero })

--   叶 72: 路径 (10, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ72 : Fin 3 → Fin 1
s₆₀ₗ72 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 73: 路径 (10, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ73 : Fin 3 → Fin 1
s₆₀ₗ73 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 74: 路径 (10, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ74 : Fin 3 → Fin 1
s₆₀ₗ74 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 75: 路径 (10, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ75 : Fin 3 → Fin 1
s₆₀ₗ75 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 76: 路径 (10, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ76 : Fin 1 → Fin 1
s₆₀ₗ76 = (λ { fzero → fzero })

--   叶 77: 路径 (10, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ77 : Fin 1 → Fin 1
s₆₀ₗ77 = (λ { fzero → fzero })

--   叶 78: 路径 (10, 4, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ78 : Fin 3 → Fin 1
s₆₀ₗ78 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 79: 路径 (10, 4, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ79 : Fin 3 → Fin 1
s₆₀ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 80: 路径 (10, 4, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ80 : Fin 3 → Fin 1
s₆₀ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 81: 路径 (10, 4, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ81 : Fin 3 → Fin 1
s₆₀ₗ81 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 82: 路径 (10, 4, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ82 : Fin 1 → Fin 1
s₆₀ₗ82 = (λ { fzero → fzero })

--   叶 83: 路径 (10, 4, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ83 : Fin 1 → Fin 1
s₆₀ₗ83 = (λ { fzero → fzero })

--   叶 84: 路径 (10, 4, 4, 4), 选格 [1, 2, 3], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ84 : Fin 3 → Fin 1
s₆₀ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 85: 路径 (10, 5), 选格 [1], 平面, 块 5; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ85 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ5 c k) ⊗ (ω₆₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ85 fzero fzero = refl
orth₆₀ₗ85 (fsuc fzero) fzero = refl

--   叶 86: 路径 (10, 6), 选格 [1], 平面, 块 6; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ86 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ6 c k) ⊗ (ω₆₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ86 fzero fzero = refl
orth₆₀ₗ86 (fsuc fzero) fzero = refl

--   叶 87: 路径 (10, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ87 : Fin 3 → Fin 1
s₆₀ₗ87 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 88: 路径 (10, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ88 : Fin 3 → Fin 1
s₆₀ₗ88 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 89: 路径 (10, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ89 : Fin 3 → Fin 1
s₆₀ₗ89 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 90: 路径 (10, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ90 : Fin 3 → Fin 1
s₆₀ₗ90 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 91: 路径 (10, 7, 2), 选格 [2], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ91 : Fin 1 → Fin 1
s₆₀ₗ91 = (λ { fzero → fzero })

--   叶 92: 路径 (10, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ92 : Fin 1 → Fin 1
s₆₀ₗ92 = (λ { fzero → fzero })

--   叶 93: 路径 (10, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ93 : Fin 3 → Fin 1
s₆₀ₗ93 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 94: 路径 (10, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ94 : Fin 3 → Fin 1
s₆₀ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 95: 路径 (10, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ95 : Fin 3 → Fin 1
s₆₀ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 96: 路径 (10, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ96 : Fin 3 → Fin 1
s₆₀ₗ96 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 97: 路径 (10, 7, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ97 : Fin 1 → Fin 1
s₆₀ₗ97 = (λ { fzero → fzero })

--   叶 98: 路径 (10, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ98 : Fin 1 → Fin 1
s₆₀ₗ98 = (λ { fzero → fzero })

--   叶 99: 路径 (10, 7, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ99 : Fin 3 → Fin 1
s₆₀ₗ99 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 100: 路径 (10, 7, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ100 : Fin 3 → Fin 1
s₆₀ₗ100 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 101: 路径 (10, 7, 4, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ101 : Fin 3 → Fin 1
s₆₀ₗ101 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 102: 路径 (10, 7, 4, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ102 : Fin 3 → Fin 1
s₆₀ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 103: 路径 (10, 7, 4, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ103 : Fin 1 → Fin 1
s₆₀ₗ103 = (λ { fzero → fzero })

--   叶 104: 路径 (10, 7, 4, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ104 : Fin 1 → Fin 1
s₆₀ₗ104 = (λ { fzero → fzero })

--   叶 105: 路径 (10, 7, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ105 : Fin 3 → Fin 1
s₆₀ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 106: 路径 (10, 7, 5), 选格 [2], 平面, 块 5; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ106 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ5 c k) ⊗ (ω₆₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ106 fzero fzero = refl
orth₆₀ₗ106 (fsuc fzero) fzero = refl

--   叶 107: 路径 (10, 7, 6), 选格 [2], 平面, 块 6; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ107 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ6 c k) ⊗ (ω₆₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ107 fzero fzero = refl
orth₆₀ₗ107 (fsuc fzero) fzero = refl

--   叶 108: 路径 (10, 7, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ108 : Fin 3 → Fin 1
s₆₀ₗ108 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 109: 路径 (10, 7, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ109 : Fin 3 → Fin 1
s₆₀ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 110: 路径 (10, 7, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ110 : Fin 3 → Fin 1
s₆₀ₗ110 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 111: 路径 (10, 7, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ111 : Fin 3 → Fin 1
s₆₀ₗ111 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 112: 路径 (10, 7, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ112 : Fin 1 → Fin 1
s₆₀ₗ112 = (λ { fzero → fzero })

--   叶 113: 路径 (10, 7, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ113 : Fin 1 → Fin 1
s₆₀ₗ113 = (λ { fzero → fzero })

--   叶 114: 路径 (10, 7, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ114 : Fin 3 → Fin 1
s₆₀ₗ114 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 115: 路径 (10, 7, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ115 : Fin 3 → Fin 1
s₆₀ₗ115 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 116: 路径 (10, 7, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ116 : Fin 3 → Fin 1
s₆₀ₗ116 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 117: 路径 (10, 7, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ117 : Fin 3 → Fin 1
s₆₀ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 118: 路径 (10, 7, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ118 : Fin 1 → Fin 1
s₆₀ₗ118 = (λ { fzero → fzero })

--   叶 119: 路径 (10, 7, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ119 : Fin 1 → Fin 1
s₆₀ₗ119 = (λ { fzero → fzero })

--   叶 120: 路径 (10, 7, 7, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ120 : Fin 3 → Fin 1
s₆₀ₗ120 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 121: 路径 (10, 7, 7, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ121 : Fin 3 → Fin 1
s₆₀ₗ121 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 122: 路径 (10, 7, 7, 4, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ122 : Fin 3 → Fin 1
s₆₀ₗ122 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 123: 路径 (10, 7, 7, 4, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ123 : Fin 3 → Fin 1
s₆₀ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 124: 路径 (10, 7, 7, 4, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ124 : Fin 1 → Fin 1
s₆₀ₗ124 = (λ { fzero → fzero })

--   叶 125: 路径 (10, 7, 7, 4, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ125 : Fin 1 → Fin 1
s₆₀ₗ125 = (λ { fzero → fzero })

--   叶 126: 路径 (10, 7, 7, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ126 : Fin 3 → Fin 1
s₆₀ₗ126 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 127: 路径 (10, 7, 7, 5), 选格 [3], 平面, 块 5; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ127 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ5 c k) ⊗ (ω₆₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ127 fzero fzero = refl
orth₆₀ₗ127 (fsuc fzero) fzero = refl

--   叶 128: 路径 (10, 7, 7, 6), 选格 [3], 平面, 块 6; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ128 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ6 c k) ⊗ (ω₆₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ128 fzero fzero = refl
orth₆₀ₗ128 (fsuc fzero) fzero = refl

--   叶 129: 路径 (10, 7, 7, 7), 选格 [1, 2, 3], 平面, 块 7; 证书: 轨道 12（flatten, 9）
orth₆₀ₗ129 : ∀ (c : Fin 2) (q : Fin 3) → sumFin (λ k → (A₆₀ₚ7 c k) ⊗ (ω₆₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₀ₗ129 fzero fzero = refl
orth₆₀ₗ129 fzero (fsuc fzero) = refl
orth₆₀ₗ129 fzero (fsuc (fsuc fzero)) = refl
orth₆₀ₗ129 (fsuc fzero) fzero = refl
orth₆₀ₗ129 (fsuc fzero) (fsuc fzero) = refl
orth₆₀ₗ129 (fsuc fzero) (fsuc (fsuc fzero)) = refl

--   叶 130: 路径 (10, 8), 选格 [1], 平面, 块 8; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ130 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ8 c k) ⊗ (ω₆₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ130 fzero fzero = refl
orth₆₀ₗ130 (fsuc fzero) fzero = refl

--   叶 131: 路径 (10, 9), 选格 [1], 平面, 块 9; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ131 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ9 c k) ⊗ (ω₆₀ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ131 fzero fzero = refl
orth₆₀ₗ131 (fsuc fzero) fzero = refl

--   叶 132: 路径 (10, 10, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ132 : Fin 3 → Fin 1
s₆₀ₗ132 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 133: 路径 (10, 10, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ133 : Fin 3 → Fin 1
s₆₀ₗ133 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 134: 路径 (10, 10, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ134 : Fin 3 → Fin 1
s₆₀ₗ134 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 135: 路径 (10, 10, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ135 : Fin 3 → Fin 1
s₆₀ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 136: 路径 (10, 10, 2), 选格 [2], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ136 : Fin 1 → Fin 1
s₆₀ₗ136 = (λ { fzero → fzero })

--   叶 137: 路径 (10, 10, 3), 选格 [2], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ137 : Fin 1 → Fin 1
s₆₀ₗ137 = (λ { fzero → fzero })

--   叶 138: 路径 (10, 10, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ138 : Fin 3 → Fin 1
s₆₀ₗ138 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 139: 路径 (10, 10, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ139 : Fin 3 → Fin 1
s₆₀ₗ139 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 140: 路径 (10, 10, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ140 : Fin 3 → Fin 1
s₆₀ₗ140 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 141: 路径 (10, 10, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ141 : Fin 3 → Fin 1
s₆₀ₗ141 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 142: 路径 (10, 10, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ142 : Fin 1 → Fin 1
s₆₀ₗ142 = (λ { fzero → fzero })

--   叶 143: 路径 (10, 10, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ143 : Fin 1 → Fin 1
s₆₀ₗ143 = (λ { fzero → fzero })

--   叶 144: 路径 (10, 10, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ144 : Fin 3 → Fin 1
s₆₀ₗ144 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 145: 路径 (10, 10, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ145 : Fin 3 → Fin 1
s₆₀ₗ145 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 146: 路径 (10, 10, 4, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ146 : Fin 3 → Fin 1
s₆₀ₗ146 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 147: 路径 (10, 10, 4, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ147 : Fin 3 → Fin 1
s₆₀ₗ147 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 148: 路径 (10, 10, 4, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ148 : Fin 1 → Fin 1
s₆₀ₗ148 = (λ { fzero → fzero })

--   叶 149: 路径 (10, 10, 4, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ149 : Fin 1 → Fin 1
s₆₀ₗ149 = (λ { fzero → fzero })

--   叶 150: 路径 (10, 10, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ150 : Fin 3 → Fin 1
s₆₀ₗ150 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 151: 路径 (10, 10, 5), 选格 [2], 平面, 块 5; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ151 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ5 c k) ⊗ (ω₆₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ151 fzero fzero = refl
orth₆₀ₗ151 (fsuc fzero) fzero = refl

--   叶 152: 路径 (10, 10, 6), 选格 [2], 平面, 块 6; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ152 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ6 c k) ⊗ (ω₆₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ152 fzero fzero = refl
orth₆₀ₗ152 (fsuc fzero) fzero = refl

--   叶 153: 路径 (10, 10, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ153 : Fin 3 → Fin 1
s₆₀ₗ153 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 154: 路径 (10, 10, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ154 : Fin 3 → Fin 1
s₆₀ₗ154 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 155: 路径 (10, 10, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ155 : Fin 3 → Fin 1
s₆₀ₗ155 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 156: 路径 (10, 10, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ156 : Fin 3 → Fin 1
s₆₀ₗ156 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 157: 路径 (10, 10, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ157 : Fin 1 → Fin 1
s₆₀ₗ157 = (λ { fzero → fzero })

--   叶 158: 路径 (10, 10, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ158 : Fin 1 → Fin 1
s₆₀ₗ158 = (λ { fzero → fzero })

--   叶 159: 路径 (10, 10, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ159 : Fin 3 → Fin 1
s₆₀ₗ159 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 160: 路径 (10, 10, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ160 : Fin 3 → Fin 1
s₆₀ₗ160 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 161: 路径 (10, 10, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ161 : Fin 3 → Fin 1
s₆₀ₗ161 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 162: 路径 (10, 10, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ162 : Fin 3 → Fin 1
s₆₀ₗ162 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 163: 路径 (10, 10, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ163 : Fin 1 → Fin 1
s₆₀ₗ163 = (λ { fzero → fzero })

--   叶 164: 路径 (10, 10, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ164 : Fin 1 → Fin 1
s₆₀ₗ164 = (λ { fzero → fzero })

--   叶 165: 路径 (10, 10, 7, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ165 : Fin 3 → Fin 1
s₆₀ₗ165 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 166: 路径 (10, 10, 7, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ166 : Fin 3 → Fin 1
s₆₀ₗ166 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 167: 路径 (10, 10, 7, 4, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ167 : Fin 3 → Fin 1
s₆₀ₗ167 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 168: 路径 (10, 10, 7, 4, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ168 : Fin 3 → Fin 1
s₆₀ₗ168 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 169: 路径 (10, 10, 7, 4, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ169 : Fin 1 → Fin 1
s₆₀ₗ169 = (λ { fzero → fzero })

--   叶 170: 路径 (10, 10, 7, 4, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ170 : Fin 1 → Fin 1
s₆₀ₗ170 = (λ { fzero → fzero })

--   叶 171: 路径 (10, 10, 7, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ171 : Fin 3 → Fin 1
s₆₀ₗ171 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 172: 路径 (10, 10, 7, 5), 选格 [3], 平面, 块 5; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ172 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ5 c k) ⊗ (ω₆₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ172 fzero fzero = refl
orth₆₀ₗ172 (fsuc fzero) fzero = refl

--   叶 173: 路径 (10, 10, 7, 6), 选格 [3], 平面, 块 6; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ173 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ6 c k) ⊗ (ω₆₀ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ173 fzero fzero = refl
orth₆₀ₗ173 (fsuc fzero) fzero = refl

--   叶 174: 路径 (10, 10, 7, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ174 : Fin 3 → Fin 1
s₆₀ₗ174 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 175: 路径 (10, 10, 7, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ175 : Fin 3 → Fin 1
s₆₀ₗ175 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 176: 路径 (10, 10, 7, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ176 : Fin 3 → Fin 1
s₆₀ₗ176 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 177: 路径 (10, 10, 7, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ177 : Fin 3 → Fin 1
s₆₀ₗ177 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 178: 路径 (10, 10, 7, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ178 : Fin 1 → Fin 1
s₆₀ₗ178 = (λ { fzero → fzero })

--   叶 179: 路径 (10, 10, 7, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ179 : Fin 1 → Fin 1
s₆₀ₗ179 = (λ { fzero → fzero })

--   叶 180: 路径 (10, 10, 7, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ180 : Fin 3 → Fin 1
s₆₀ₗ180 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 181: 路径 (10, 10, 7, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ181 : Fin 3 → Fin 1
s₆₀ₗ181 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 182: 路径 (10, 10, 7, 7, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ182 : Fin 3 → Fin 1
s₆₀ₗ182 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 183: 路径 (10, 10, 7, 7, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ183 : Fin 3 → Fin 1
s₆₀ₗ183 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 184: 路径 (10, 10, 7, 7, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ184 : Fin 1 → Fin 1
s₆₀ₗ184 = (λ { fzero → fzero })

--   叶 185: 路径 (10, 10, 7, 7, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ185 : Fin 1 → Fin 1
s₆₀ₗ185 = (λ { fzero → fzero })

--   叶 186: 路径 (10, 10, 7, 7, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ186 : Fin 3 → Fin 1
s₆₀ₗ186 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 187: 路径 (10, 10, 7, 7, 4, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ187 : Fin 3 → Fin 1
s₆₀ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 188: 路径 (10, 10, 7, 7, 4, 4, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ188 : Fin 3 → Fin 1
s₆₀ₗ188 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 189: 路径 (10, 10, 7, 7, 4, 4, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ189 : Fin 3 → Fin 1
s₆₀ₗ189 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 190: 路径 (10, 10, 7, 7, 4, 4, 2), 选格 [6], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ190 : Fin 1 → Fin 1
s₆₀ₗ190 = (λ { fzero → fzero })

--   叶 191: 路径 (10, 10, 7, 7, 4, 4, 3), 选格 [6], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0]
s₆₀ₗ191 : Fin 1 → Fin 1
s₆₀ₗ191 = (λ { fzero → fzero })

--   叶 192: 路径 (10, 10, 7, 7, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₀ₗ192 : Fin 3 → Fin 1
s₆₀ₗ192 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 193: 路径 (10, 10, 7, 7, 5), 选格 [4], 平面, 块 5; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ193 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ5 c k) ⊗ (ω₆₀ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ193 fzero fzero = refl
orth₆₀ₗ193 (fsuc fzero) fzero = refl

--   叶 194: 路径 (10, 10, 7, 7, 6), 选格 [4], 平面, 块 6; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ194 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ6 c k) ⊗ (ω₆₀ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ194 fzero fzero = refl
orth₆₀ₗ194 (fsuc fzero) fzero = refl

--   叶 195: 路径 (10, 10, 7, 7, 7), 选格 [2, 3, 4], 平面, 块 7; 证书: 轨道 12（flatten, 9）
orth₆₀ₗ195 : ∀ (c : Fin 2) (q : Fin 3) → sumFin (λ k → (A₆₀ₚ7 c k) ⊗ (ω₆₀ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₀ₗ195 fzero fzero = refl
orth₆₀ₗ195 fzero (fsuc fzero) = refl
orth₆₀ₗ195 fzero (fsuc (fsuc fzero)) = refl
orth₆₀ₗ195 (fsuc fzero) fzero = refl
orth₆₀ₗ195 (fsuc fzero) (fsuc fzero) = refl
orth₆₀ₗ195 (fsuc fzero) (fsuc (fsuc fzero)) = refl

--   叶 196: 路径 (10, 10, 8), 选格 [2], 平面, 块 8; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ196 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ8 c k) ⊗ (ω₆₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ196 fzero fzero = refl
orth₆₀ₗ196 (fsuc fzero) fzero = refl

--   叶 197: 路径 (10, 10, 9), 选格 [2], 平面, 块 9; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ197 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ9 c k) ⊗ (ω₆₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ197 fzero fzero = refl
orth₆₀ₗ197 (fsuc fzero) fzero = refl

--   叶 198: 路径 (10, 10, 10), 选格 [0, 1, 2], 平面, 块 10; 证书: 轨道 12（flatten, 9）
orth₆₀ₗ198 : ∀ (c : Fin 2) (q : Fin 3) → sumFin (λ k → (A₆₀ₚ10 c k) ⊗ (ω₆₀ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₀ₗ198 fzero fzero = refl
orth₆₀ₗ198 fzero (fsuc fzero) = refl
orth₆₀ₗ198 fzero (fsuc (fsuc fzero)) = refl
orth₆₀ₗ198 (fsuc fzero) fzero = refl
orth₆₀ₗ198 (fsuc fzero) (fsuc fzero) = refl
orth₆₀ₗ198 (fsuc fzero) (fsuc (fsuc fzero)) = refl

--   叶 199: 路径 (11), 选格 [0], 平面, 块 11; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ199 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ11 c k) ⊗ (ω₆₀ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ199 fzero fzero = refl
orth₆₀ₗ199 (fsuc fzero) fzero = refl

--   叶 200: 路径 (12), 选格 [0], 平面, 块 12; 证书: 轨道 16（backtracking, 11）
orth₆₀ₗ200 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₀ₚ12 c k) ⊗ (ω₆₀ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₀ₗ200 fzero fzero = refl
orth₆₀ₗ200 (fsuc fzero) fzero = refl

-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）
tree₆₀ : BT 13 12 3 ω₆₀ (Pos 3) (Out 3) T₆₀ zero ε 13
tree₆₀ = node (s≤s (s≤s z≤n))
  (λ {
    fzero h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
         )
      )
  ; (fsuc fzero) h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ3 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc fzero)) h → (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ4 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc fzero))) h → (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ5 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₀ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ18 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ17 (λ { fzero → refl }) ≤-refl)
          , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ16 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ15 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ13 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ11 (λ { fzero → refl }) ≤-refl)
       , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ10 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ9 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ8 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) h → leaf 2 1 A₆₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ19 11 hyp₆₀ₚ5 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) h → leaf 2 1 A₆₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ20 11 hyp₆₀ₚ6 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 3 A₆₀ₚ7 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₀ₗ63 9 hyp₆₀ₚ7 ≤-refl
          , leaf 2 1 A₆₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ62 11 hyp₆₀ₚ6 ≤-refl
          , leaf 2 1 A₆₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ61 11 hyp₆₀ₚ5 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ59 (λ { fzero → refl }) ≤-refl)
                , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ58 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ56 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ55 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ54 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ53 (λ { fzero → refl }) ≤-refl)
             , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ52 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ51 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ50 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ47 (λ { fzero → refl }) ≤-refl)
          , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ46 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ45 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ43 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ42 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , leaf 2 1 A₆₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ41 11 hyp₆₀ₚ6 ≤-refl
       , leaf 2 1 A₆₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ40 11 hyp₆₀ₚ5 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₀ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ38 (λ { fzero → refl }) ≤-refl)
             , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ37 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ33 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ32 (λ { fzero → refl }) ≤-refl)
          , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ31 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ27 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ26 (λ { fzero → refl }) ≤-refl)
       , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ25 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ24 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ23 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ22 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) h → leaf 2 1 A₆₀ₚ8 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ64 11 hyp₆₀ₚ8 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) h → leaf 2 1 A₆₀ₚ9 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ65 11 hyp₆₀ₚ9 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 3 A₆₀ₚ10 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₀ₗ198 9 hyp₆₀ₚ10 ≤-refl
          , leaf 2 1 A₆₀ₚ9 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ197 11 hyp₆₀ₚ9 ≤-refl
          , leaf 2 1 A₆₀ₚ8 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ196 11 hyp₆₀ₚ8 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (leaf 2 3 A₆₀ₚ7 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₀ₗ195 9 hyp₆₀ₚ7 ≤-refl
                , leaf 2 1 A₆₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ194 11 hyp₆₀ₚ6 ≤-refl
                , leaf 2 1 A₆₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ193 11 hyp₆₀ₚ5 ≤-refl
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ192 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ191 (λ { fzero → refl }) ≤-refl)
                      , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ190 (λ { fzero → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ189 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                                 ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ188 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                                 )
                              )
                           )
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ186 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ185 (λ { fzero → refl }) ≤-refl)
                   , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ184 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ183 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ182 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ181 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ180 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ179 (λ { fzero → refl }) ≤-refl)
                , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ178 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ177 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ176 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ175 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ174 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , leaf 2 1 A₆₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ173 11 hyp₆₀ₚ6 ≤-refl
             , leaf 2 1 A₆₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ172 11 hyp₆₀ₚ5 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ171 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ170 (λ { fzero → refl }) ≤-refl)
                   , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ169 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ168 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ167 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ166 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ165 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ164 (λ { fzero → refl }) ≤-refl)
                , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ163 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ162 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ161 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ160 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ159 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ158 (λ { fzero → refl }) ≤-refl)
             , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ157 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ156 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ155 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ154 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ153 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , leaf 2 1 A₆₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ152 11 hyp₆₀ₚ6 ≤-refl
          , leaf 2 1 A₆₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ151 11 hyp₆₀ₚ5 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ150 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ149 (λ { fzero → refl }) ≤-refl)
                , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ148 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ147 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ146 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ145 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ144 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ143 (λ { fzero → refl }) ≤-refl)
             , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ142 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ141 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ140 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ139 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ138 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ137 (λ { fzero → refl }) ≤-refl)
          , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ136 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ134 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ133 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ132 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , leaf 2 1 A₆₀ₚ9 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ131 11 hyp₆₀ₚ9 ≤-refl
       , leaf 2 1 A₆₀ₚ8 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ130 11 hyp₆₀ₚ8 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 3 A₆₀ₚ7 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₀ₗ129 9 hyp₆₀ₚ7 ≤-refl
             , leaf 2 1 A₆₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ128 11 hyp₆₀ₚ6 ≤-refl
             , leaf 2 1 A₆₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ127 11 hyp₆₀ₚ5 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ126 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ125 (λ { fzero → refl }) ≤-refl)
                   , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ124 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                              ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ122 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                              )
                           )
                        )
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ121 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ120 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ119 (λ { fzero → refl }) ≤-refl)
                , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ118 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ116 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ115 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ114 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ113 (λ { fzero → refl }) ≤-refl)
             , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ112 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ111 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ110 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ108 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , leaf 2 1 A₆₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ107 11 hyp₆₀ₚ6 ≤-refl
          , leaf 2 1 A₆₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ106 11 hyp₆₀ₚ5 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ104 (λ { fzero → refl }) ≤-refl)
                , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ103 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ101 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ100 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ99 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ98 (λ { fzero → refl }) ≤-refl)
             , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ97 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ96 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ93 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ92 (λ { fzero → refl }) ≤-refl)
          , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ91 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ90 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ89 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ88 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ87 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , leaf 2 1 A₆₀ₚ6 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ86 11 hyp₆₀ₚ6 ≤-refl
       , leaf 2 1 A₆₀ₚ5 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ85 11 hyp₆₀ₚ5 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₀ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ83 (λ { fzero → refl }) ≤-refl)
             , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ82 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ81 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ78 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ77 (λ { fzero → refl }) ≤-refl)
          , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ76 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ75 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ74 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ73 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ72 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , (lf₆₀ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ71 (λ { fzero → refl }) ≤-refl)
       , (lf₆₀ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₀ₗ70 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₀ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ69 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ68 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ67 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₀ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₀ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) h → leaf 2 1 A₆₀ₚ11 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ199 11 hyp₆₀ₚ11 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) h → leaf 2 1 A₆₀ₚ12 (tab₁ fzero) (tab₁-inj fzero) orth₆₀ₗ200 11 hyp₆₀ₚ12 ≤-refl
  })

-- ★★ 轨道 60 上的张量至少 12 项
V₆₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₀) r → 12 ≤ r
V₆₀-bound r ρ = bt-sound ω₆₀ (Pos 3) (Out 3) T₆₀ fzero cov₆₀ tree₆₀ r (rank-ix B₆₀ ρ)
