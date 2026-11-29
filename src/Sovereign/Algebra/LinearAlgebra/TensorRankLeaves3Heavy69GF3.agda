{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy69GF3
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 69, 界 11）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: 243 片叶子（直线 0、平面 243）、128 个内部节点、13 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 0 个）;
--   树里有叶子只选路径的一部分（一般 mask）; mask 的格数分布 {1: 116, 2: 127}; 9 个块用共用的正交性表, 其余逐片写。
--   目标平面: 轨道 10（flatten, 9）; 轨道 14（backtracking, 10）; 轨道 15（flatten, 9）。
--   模块的组织: 243 片叶子, 不超过 1000, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V₆₉-bound 都在这里。
--   理由是编译的峰值内存: 叶子少的条目一个模块就够了, 峰值不大（读数见 PROVEN §三十九）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V₆₉-bound: 轨道 69 上的张量至少 11 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（2664 行）, 不打算手读; 要读的话从 V₆₉-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy69GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₅; V₁₅-bound)

--------------------------------------------------------------------------------
-- §1 轨道 69: 020100000; 002000100; 000001010, 界 11
--------------------------------------------------------------------------------

B₆₉ : Fin 3 → Mat₃
B₆₉ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₆₉ (fsuc fzero) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₆₉ (fsuc (fsuc fzero)) i j = ((T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

T₆₉ : Fin 3 → Pos 3 → Out 3 → Trit
T₆₉ = ix B₆₉

-- 十三条候选限制到 V 上的泛函
ω₆₉ : Fin 13 → Fin 3 → Trit
ω₆₉ fzero = vec₃ T₂ T₀ T₀
ω₆₉ (fsuc fzero) = vec₃ T₀ T₂ T₀
ω₆₉ (fsuc (fsuc fzero)) = vec₃ T₂ T₂ T₀
ω₆₉ (fsuc (fsuc (fsuc fzero))) = vec₃ T₁ T₂ T₀
ω₆₉ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₀ T₀ T₁
ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₂ T₀ T₁
ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₁ T₀ T₁
ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₀ T₂ T₁
ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₂ T₂ T₁
ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₁ T₂ T₁
ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₀ T₁ T₁
ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₂ T₁ T₁
ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₁ T₁ T₁

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₆₉ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₆₉ i k))))
go₆₉ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₆₉ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₁ (ω₆₉ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₆₉ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₂ (ω₆₉ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₆₉ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₂ (ω₆₉ (fsuc fzero)) refl refl refl k))
go₆₉ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₁ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₆₉ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₂ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₆₉ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₁ (ω₆₉ (fsuc fzero)) refl refl refl k))
go₆₉ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₁ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₆₉ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₂ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₆₉ T₁ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₂ (ω₆₉ fzero) refl refl refl k))
go₆₉ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₁ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₆₉ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₂ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₆₉ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₂ (ω₆₉ (fsuc (fsuc fzero))) refl refl refl k))
go₆₉ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₁ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₆₉ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₂ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₆₉ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₁ (ω₆₉ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₆₉ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₁ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₆₉ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₂ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₆₉ T₂ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₁ (ω₆₉ fzero) refl refl refl k))
go₆₉ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₁ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₆₉ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₂ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₆₉ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₂ (ω₆₉ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₆₉ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₁ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₆₉ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₂ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₆₉ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₁ (ω₆₉ (fsuc (fsuc fzero))) refl refl refl k))
go₆₉ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₁ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₆₉ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₂ (ω₆₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))

cov₆₉ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₆₉ i k))))
cov₆₉ a (k , hk) = go₆₉ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 10（flatten, 界 9）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200010002（无转置）
L₆₉ₚ0 : Mat₃
L₆₉ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₉ₚ0 : Mat₃
R₆₉ₚ0 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₉ₚ0 : Mat₃
L̂₆₉ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₉ₚ0 : Mat₃
R̂₆₉ₚ0 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₉ₚ0 : Fin 2 → Mat₃
C₆₉ₚ0 k = (mm₃ L₆₉ₚ0 (mm₃ (B₁₀ k) R₆₉ₚ0))
A₆₉ₚ0 : Fin 2 → Fin 3 → Trit
A₆₉ₚ0 fzero = vec₃ T₀ T₂ T₀
A₆₉ₚ0 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₆₉ₚ0 : ∀ k i j → sumFin (λ l → (A₆₉ₚ0 k l) ⊗ (B₆₉ l i j)) ≡ (C₆₉ₚ0 k i j)
eqA₆₉ₚ0 fzero fzero fzero = refl
eqA₆₉ₚ0 fzero fzero (fsuc fzero) = refl
eqA₆₉ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ0 fzero (fsuc fzero) fzero = refl
eqA₆₉ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ0 (fsuc fzero) fzero fzero = refl
eqA₆₉ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₉ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₉ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₆₉ₚ0 (C₆₉ₚ0 k)) R̂₆₉ₚ0) i j ≡ (B₁₀ k i j)
eqB₆₉ₚ0 fzero fzero fzero = refl
eqB₆₉ₚ0 fzero fzero (fsuc fzero) = refl
eqB₆₉ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ0 fzero (fsuc fzero) fzero = refl
eqB₆₉ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ0 (fsuc fzero) fzero fzero = refl
eqB₆₉ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₉ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₉ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₉ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₉ₚ0 c k) ⊗ (T₆₉ k y z))) r → 9 ≤ r
hyp₆₉ₚ0 {r} ρ = V₁₀-bound r (transport-mat C₆₉ₚ0 L̂₆₉ₚ0 R̂₆₉ₚ0 B₁₀ eqB₆₉ₚ0 (to-basis C₆₉ₚ0 (leaf-coef B₆₉ A₆₉ₚ0 C₆₉ₚ0 eqA₆₉ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 64 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₉ₚ0 : Fin 1 → Fin 13
Sel₆₉ₚ0 fzero = fzero
o₆₉ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₉ₚ0 q ≡ i)) → sumFin (λ k → (A₆₉ₚ0 c k) ⊗ (ω₆₉ i k)) ≡ T₀
o₆₉ₚ0 fzero .(Sel₆₉ₚ0 fzero) (fzero , refl) = refl
o₆₉ₚ0 (fsuc fzero) .(Sel₆₉ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₉ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₉ₚ0 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₆₉ (Pos 3) (Out 3) T₆₉ (suc j) p b
lf₆₉ₚ0 pos pos-inj s pick h =
  leaf′ A₆₉ₚ0 pos pos-inj (λ q → Sel₆₉ₚ0 (s q)) pick (λ c q → o₆₉ₚ0 c (Sel₆₉ₚ0 (s q)) (s q , refl)) 9 hyp₆₉ₚ0 h

--   块 1: 目标轨道 10（flatten, 界 9）, 见证 q_l = 001100010, q_t = 000000000, s_r = 001200020（无转置）
L₆₉ₚ1 : Mat₃
L₆₉ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₆₉ₚ1 : Mat₃
R₆₉ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₆₉ₚ1 : Mat₃
L̂₆₉ₚ1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₆₉ₚ1 : Mat₃
R̂₆₉ₚ1 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₆₉ₚ1 : Fin 2 → Mat₃
C₆₉ₚ1 k = (mm₃ L₆₉ₚ1 (mm₃ (B₁₀ k) R₆₉ₚ1))
A₆₉ₚ1 : Fin 2 → Fin 3 → Trit
A₆₉ₚ1 fzero = vec₃ T₀ T₀ T₁
A₆₉ₚ1 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₆₉ₚ1 : ∀ k i j → sumFin (λ l → (A₆₉ₚ1 k l) ⊗ (B₆₉ l i j)) ≡ (C₆₉ₚ1 k i j)
eqA₆₉ₚ1 fzero fzero fzero = refl
eqA₆₉ₚ1 fzero fzero (fsuc fzero) = refl
eqA₆₉ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ1 fzero (fsuc fzero) fzero = refl
eqA₆₉ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ1 (fsuc fzero) fzero fzero = refl
eqA₆₉ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₉ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₉ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₆₉ₚ1 (C₆₉ₚ1 k)) R̂₆₉ₚ1) i j ≡ (B₁₀ k i j)
eqB₆₉ₚ1 fzero fzero fzero = refl
eqB₆₉ₚ1 fzero fzero (fsuc fzero) = refl
eqB₆₉ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ1 fzero (fsuc fzero) fzero = refl
eqB₆₉ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ1 (fsuc fzero) fzero fzero = refl
eqB₆₉ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₉ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₉ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₉ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₉ₚ1 c k) ⊗ (T₆₉ k y z))) r → 9 ≤ r
hyp₆₉ₚ1 {r} ρ = V₁₀-bound r (transport-mat C₆₉ₚ1 L̂₆₉ₚ1 R̂₆₉ₚ1 B₁₀ eqB₆₉ₚ1 (to-basis C₆₉ₚ1 (leaf-coef B₆₉ A₆₉ₚ1 C₆₉ₚ1 eqA₆₉ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 32 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₉ₚ1 : Fin 1 → Fin 13
Sel₆₉ₚ1 fzero = (fsuc fzero)
o₆₉ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₉ₚ1 q ≡ i)) → sumFin (λ k → (A₆₉ₚ1 c k) ⊗ (ω₆₉ i k)) ≡ T₀
o₆₉ₚ1 fzero .(Sel₆₉ₚ1 fzero) (fzero , refl) = refl
o₆₉ₚ1 (fsuc fzero) .(Sel₆₉ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₉ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₉ₚ1 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₆₉ (Pos 3) (Out 3) T₆₉ (suc j) p b
lf₆₉ₚ1 pos pos-inj s pick h =
  leaf′ A₆₉ₚ1 pos pos-inj (λ q → Sel₆₉ₚ1 (s q)) pick (λ c q → o₆₉ₚ1 c (Sel₆₉ₚ1 (s q)) (s q , refl)) 9 hyp₆₉ₚ1 h

--   块 2: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100021011, q_t = 000000000, s_r = 022100012（无转置）
L₆₉ₚ2 : Mat₃
L₆₉ₚ2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₉ₚ2 : Mat₃
R₆₉ₚ2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₉ₚ2 : Mat₃
L̂₆₉ₚ2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₉ₚ2 : Mat₃
R̂₆₉ₚ2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₉ₚ2 : Fin 2 → Mat₃
C₆₉ₚ2 k = (mm₃ L₆₉ₚ2 (mm₃ (B₁₄ k) R₆₉ₚ2))
A₆₉ₚ2 : Fin 2 → Fin 3 → Trit
A₆₉ₚ2 fzero = vec₃ T₂ T₁ T₀
A₆₉ₚ2 (fsuc fzero) = vec₃ T₀ T₀ T₂
eqA₆₉ₚ2 : ∀ k i j → sumFin (λ l → (A₆₉ₚ2 k l) ⊗ (B₆₉ l i j)) ≡ (C₆₉ₚ2 k i j)
eqA₆₉ₚ2 fzero fzero fzero = refl
eqA₆₉ₚ2 fzero fzero (fsuc fzero) = refl
eqA₆₉ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ2 fzero (fsuc fzero) fzero = refl
eqA₆₉ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ2 (fsuc fzero) fzero fzero = refl
eqA₆₉ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₉ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₉ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₆₉ₚ2 (C₆₉ₚ2 k)) R̂₆₉ₚ2) i j ≡ (B₁₄ k i j)
eqB₆₉ₚ2 fzero fzero fzero = refl
eqB₆₉ₚ2 fzero fzero (fsuc fzero) = refl
eqB₆₉ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ2 fzero (fsuc fzero) fzero = refl
eqB₆₉ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ2 (fsuc fzero) fzero fzero = refl
eqB₆₉ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₉ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₉ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₉ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₉ₚ2 c k) ⊗ (T₆₉ k y z))) r → 10 ≤ r
hyp₆₉ₚ2 {r} ρ = V₁₄-bound r (transport-mat C₆₉ₚ2 L̂₆₉ₚ2 R̂₆₉ₚ2 B₁₄ eqB₆₉ₚ2 (to-basis C₆₉ₚ2 (leaf-coef B₆₉ A₆₉ₚ2 C₆₉ₚ2 eqA₆₉ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 32 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₉ₚ2 : Fin 1 → Fin 13
Sel₆₉ₚ2 fzero = (fsuc (fsuc fzero))
o₆₉ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₉ₚ2 q ≡ i)) → sumFin (λ k → (A₆₉ₚ2 c k) ⊗ (ω₆₉ i k)) ≡ T₀
o₆₉ₚ2 fzero .(Sel₆₉ₚ2 fzero) (fzero , refl) = refl
o₆₉ₚ2 (fsuc fzero) .(Sel₆₉ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₉ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₉ₚ2 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₆₉ (Pos 3) (Out 3) T₆₉ (suc j) p b
lf₆₉ₚ2 pos pos-inj s pick h =
  leaf′ A₆₉ₚ2 pos pos-inj (λ q → Sel₆₉ₚ2 (s q)) pick (λ c q → o₆₉ₚ2 c (Sel₆₉ₚ2 (s q)) (s q , refl)) 10 hyp₆₉ₚ2 h

--   块 3: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100011021, q_t = 000000000, s_r = 012100022（无转置）
L₆₉ₚ3 : Mat₃
L₆₉ₚ3 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₉ₚ3 : Mat₃
R₆₉ₚ3 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₉ₚ3 : Mat₃
L̂₆₉ₚ3 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₉ₚ3 : Mat₃
R̂₆₉ₚ3 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₉ₚ3 : Fin 2 → Mat₃
C₆₉ₚ3 k = (mm₃ L₆₉ₚ3 (mm₃ (B₁₄ k) R₆₉ₚ3))
A₆₉ₚ3 : Fin 2 → Fin 3 → Trit
A₆₉ₚ3 fzero = vec₃ T₁ T₁ T₀
A₆₉ₚ3 (fsuc fzero) = vec₃ T₀ T₀ T₁
eqA₆₉ₚ3 : ∀ k i j → sumFin (λ l → (A₆₉ₚ3 k l) ⊗ (B₆₉ l i j)) ≡ (C₆₉ₚ3 k i j)
eqA₆₉ₚ3 fzero fzero fzero = refl
eqA₆₉ₚ3 fzero fzero (fsuc fzero) = refl
eqA₆₉ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ3 fzero (fsuc fzero) fzero = refl
eqA₆₉ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ3 (fsuc fzero) fzero fzero = refl
eqA₆₉ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₉ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₉ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₆₉ₚ3 (C₆₉ₚ3 k)) R̂₆₉ₚ3) i j ≡ (B₁₄ k i j)
eqB₆₉ₚ3 fzero fzero fzero = refl
eqB₆₉ₚ3 fzero fzero (fsuc fzero) = refl
eqB₆₉ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ3 fzero (fsuc fzero) fzero = refl
eqB₆₉ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ3 (fsuc fzero) fzero fzero = refl
eqB₆₉ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₉ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₉ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₉ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₉ₚ3 c k) ⊗ (T₆₉ k y z))) r → 10 ≤ r
hyp₆₉ₚ3 {r} ρ = V₁₄-bound r (transport-mat C₆₉ₚ3 L̂₆₉ₚ3 R̂₆₉ₚ3 B₁₄ eqB₆₉ₚ3 (to-basis C₆₉ₚ3 (leaf-coef B₆₉ A₆₉ₚ3 C₆₉ₚ3 eqA₆₉ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 32 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₉ₚ3 : Fin 1 → Fin 13
Sel₆₉ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₆₉ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₉ₚ3 q ≡ i)) → sumFin (λ k → (A₆₉ₚ3 c k) ⊗ (ω₆₉ i k)) ≡ T₀
o₆₉ₚ3 fzero .(Sel₆₉ₚ3 fzero) (fzero , refl) = refl
o₆₉ₚ3 (fsuc fzero) .(Sel₆₉ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₉ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₉ₚ3 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₆₉ (Pos 3) (Out 3) T₆₉ (suc j) p b
lf₆₉ₚ3 pos pos-inj s pick h =
  leaf′ A₆₉ₚ3 pos pos-inj (λ q → Sel₆₉ₚ3 (s q)) pick (λ c q → o₆₉ₚ3 c (Sel₆₉ₚ3 (s q)) (s q , refl)) 10 hyp₆₉ₚ3 h

--   块 4: 目标轨道 10（flatten, 界 9）, 见证 q_l = 001010100, q_t = 000000000, s_r = 002020200（无转置）
L₆₉ₚ4 : Mat₃
L₆₉ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₆₉ₚ4 : Mat₃
R₆₉ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₆₉ₚ4 : Mat₃
L̂₆₉ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₆₉ₚ4 : Mat₃
R̂₆₉ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₆₉ₚ4 : Fin 2 → Mat₃
C₆₉ₚ4 k = (mm₃ L₆₉ₚ4 (mm₃ (B₁₀ k) R₆₉ₚ4))
A₆₉ₚ4 : Fin 2 → Fin 3 → Trit
A₆₉ₚ4 fzero = vec₃ T₀ T₁ T₀
A₆₉ₚ4 (fsuc fzero) = vec₃ T₁ T₀ T₀
eqA₆₉ₚ4 : ∀ k i j → sumFin (λ l → (A₆₉ₚ4 k l) ⊗ (B₆₉ l i j)) ≡ (C₆₉ₚ4 k i j)
eqA₆₉ₚ4 fzero fzero fzero = refl
eqA₆₉ₚ4 fzero fzero (fsuc fzero) = refl
eqA₆₉ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ4 fzero (fsuc fzero) fzero = refl
eqA₆₉ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ4 (fsuc fzero) fzero fzero = refl
eqA₆₉ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₉ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₉ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₆₉ₚ4 (C₆₉ₚ4 k)) R̂₆₉ₚ4) i j ≡ (B₁₀ k i j)
eqB₆₉ₚ4 fzero fzero fzero = refl
eqB₆₉ₚ4 fzero fzero (fsuc fzero) = refl
eqB₆₉ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ4 fzero (fsuc fzero) fzero = refl
eqB₆₉ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ4 (fsuc fzero) fzero fzero = refl
eqB₆₉ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₉ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₉ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₉ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₉ₚ4 c k) ⊗ (T₆₉ k y z))) r → 9 ≤ r
hyp₆₉ₚ4 {r} ρ = V₁₀-bound r (transport-mat C₆₉ₚ4 L̂₆₉ₚ4 R̂₆₉ₚ4 B₁₀ eqB₆₉ₚ4 (to-basis C₆₉ₚ4 (leaf-coef B₆₉ A₆₉ₚ4 C₆₉ₚ4 eqA₆₉ₚ4 ρ)))

--   这一块的叶子用到的候选编号（升序）[4], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₉ₚ4 : Fin 1 → Fin 13
Sel₆₉ₚ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
o₆₉ₚ4 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₉ₚ4 q ≡ i)) → sumFin (λ k → (A₆₉ₚ4 c k) ⊗ (ω₆₉ i k)) ≡ T₀
o₆₉ₚ4 fzero .(Sel₆₉ₚ4 fzero) (fzero , refl) = refl
o₆₉ₚ4 (fsuc fzero) .(Sel₆₉ₚ4 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₉ₚ4 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₉ₚ4 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₆₉ (Pos 3) (Out 3) T₆₉ (suc j) p b
lf₆₉ₚ4 pos pos-inj s pick h =
  leaf′ A₆₉ₚ4 pos pos-inj (λ q → Sel₆₉ₚ4 (s q)) pick (λ c q → o₆₉ₚ4 c (Sel₆₉ₚ4 (s q)) (s q , refl)) 9 hyp₆₉ₚ4 h

--   块 5: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010201101, q_t = 000000000, s_r = 102020202（无转置）
L₆₉ₚ5 : Mat₃
L₆₉ₚ5 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₉ₚ5 : Mat₃
R₆₉ₚ5 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₉ₚ5 : Mat₃
L̂₆₉ₚ5 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₉ₚ5 : Mat₃
R̂₆₉ₚ5 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₉ₚ5 : Fin 2 → Mat₃
C₆₉ₚ5 k = (mm₃ L₆₉ₚ5 (mm₃ (B₁₄ k) R₆₉ₚ5))
A₆₉ₚ5 : Fin 2 → Fin 3 → Trit
A₆₉ₚ5 fzero = vec₃ T₂ T₀ T₂
A₆₉ₚ5 (fsuc fzero) = vec₃ T₀ T₁ T₀
eqA₆₉ₚ5 : ∀ k i j → sumFin (λ l → (A₆₉ₚ5 k l) ⊗ (B₆₉ l i j)) ≡ (C₆₉ₚ5 k i j)
eqA₆₉ₚ5 fzero fzero fzero = refl
eqA₆₉ₚ5 fzero fzero (fsuc fzero) = refl
eqA₆₉ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ5 fzero (fsuc fzero) fzero = refl
eqA₆₉ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ5 (fsuc fzero) fzero fzero = refl
eqA₆₉ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₉ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₉ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₆₉ₚ5 (C₆₉ₚ5 k)) R̂₆₉ₚ5) i j ≡ (B₁₄ k i j)
eqB₆₉ₚ5 fzero fzero fzero = refl
eqB₆₉ₚ5 fzero fzero (fsuc fzero) = refl
eqB₆₉ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ5 fzero (fsuc fzero) fzero = refl
eqB₆₉ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ5 (fsuc fzero) fzero fzero = refl
eqB₆₉ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₉ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₉ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₉ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₉ₚ5 c k) ⊗ (T₆₉ k y z))) r → 10 ≤ r
hyp₆₉ₚ5 {r} ρ = V₁₄-bound r (transport-mat C₆₉ₚ5 L̂₆₉ₚ5 R̂₆₉ₚ5 B₁₄ eqB₆₉ₚ5 (to-basis C₆₉ₚ5 (leaf-coef B₆₉ A₆₉ₚ5 C₆₉ₚ5 eqA₆₉ₚ5 ρ)))

--   这一块的叶子用到的候选编号（升序）[5], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₉ₚ5 : Fin 1 → Fin 13
Sel₆₉ₚ5 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
o₆₉ₚ5 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₉ₚ5 q ≡ i)) → sumFin (λ k → (A₆₉ₚ5 c k) ⊗ (ω₆₉ i k)) ≡ T₀
o₆₉ₚ5 fzero .(Sel₆₉ₚ5 fzero) (fzero , refl) = refl
o₆₉ₚ5 (fsuc fzero) .(Sel₆₉ₚ5 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₉ₚ5 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₉ₚ5 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₆₉ (Pos 3) (Out 3) T₆₉ (suc j) p b
lf₆₉ₚ5 pos pos-inj s pick h =
  leaf′ A₆₉ₚ5 pos pos-inj (λ q → Sel₆₉ₚ5 (s q)) pick (λ c q → o₆₉ₚ5 c (Sel₆₉ₚ5 (s q)) (s q , refl)) 10 hyp₆₉ₚ5 h

--   块 6: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 010101201, q_t = 000000000, s_r = 202020102（无转置）
L₆₉ₚ6 : Mat₃
L₆₉ₚ6 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₉ₚ6 : Mat₃
R₆₉ₚ6 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₉ₚ6 : Mat₃
L̂₆₉ₚ6 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₉ₚ6 : Mat₃
R̂₆₉ₚ6 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₉ₚ6 : Fin 2 → Mat₃
C₆₉ₚ6 k = (mm₃ L₆₉ₚ6 (mm₃ (B₁₄ k) R₆₉ₚ6))
A₆₉ₚ6 : Fin 2 → Fin 3 → Trit
A₆₉ₚ6 fzero = vec₃ T₁ T₀ T₂
A₆₉ₚ6 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₆₉ₚ6 : ∀ k i j → sumFin (λ l → (A₆₉ₚ6 k l) ⊗ (B₆₉ l i j)) ≡ (C₆₉ₚ6 k i j)
eqA₆₉ₚ6 fzero fzero fzero = refl
eqA₆₉ₚ6 fzero fzero (fsuc fzero) = refl
eqA₆₉ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ6 fzero (fsuc fzero) fzero = refl
eqA₆₉ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ6 (fsuc fzero) fzero fzero = refl
eqA₆₉ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₉ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₉ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₆₉ₚ6 (C₆₉ₚ6 k)) R̂₆₉ₚ6) i j ≡ (B₁₄ k i j)
eqB₆₉ₚ6 fzero fzero fzero = refl
eqB₆₉ₚ6 fzero fzero (fsuc fzero) = refl
eqB₆₉ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ6 fzero (fsuc fzero) fzero = refl
eqB₆₉ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ6 (fsuc fzero) fzero fzero = refl
eqB₆₉ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₉ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₉ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₉ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₉ₚ6 c k) ⊗ (T₆₉ k y z))) r → 10 ≤ r
hyp₆₉ₚ6 {r} ρ = V₁₄-bound r (transport-mat C₆₉ₚ6 L̂₆₉ₚ6 R̂₆₉ₚ6 B₁₄ eqB₆₉ₚ6 (to-basis C₆₉ₚ6 (leaf-coef B₆₉ A₆₉ₚ6 C₆₉ₚ6 eqA₆₉ₚ6 ρ)))

--   这一块的叶子用到的候选编号（升序）[6], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₉ₚ6 : Fin 1 → Fin 13
Sel₆₉ₚ6 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
o₆₉ₚ6 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₉ₚ6 q ≡ i)) → sumFin (λ k → (A₆₉ₚ6 c k) ⊗ (ω₆₉ i k)) ≡ T₀
o₆₉ₚ6 fzero .(Sel₆₉ₚ6 fzero) (fzero , refl) = refl
o₆₉ₚ6 (fsuc fzero) .(Sel₆₉ₚ6 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₉ₚ6 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₉ₚ6 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₆₉ (Pos 3) (Out 3) T₆₉ (suc j) p b
lf₆₉ₚ6 pos pos-inj s pick h =
  leaf′ A₆₉ₚ6 pos pos-inj (λ q → Sel₆₉ₚ6 (s q)) pick (λ c q → o₆₉ₚ6 c (Sel₆₉ₚ6 (s q)) (s q , refl)) 10 hyp₆₉ₚ6 h

--   块 7: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 001210110, q_t = 000000000, s_r = 120002220（无转置）
L₆₉ₚ7 : Mat₃
L₆₉ₚ7 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₆₉ₚ7 : Mat₃
R₆₉ₚ7 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₆₉ₚ7 : Mat₃
L̂₆₉ₚ7 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₆₉ₚ7 : Mat₃
R̂₆₉ₚ7 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₆₉ₚ7 : Fin 2 → Mat₃
C₆₉ₚ7 k = (mm₃ L₆₉ₚ7 (mm₃ (B₁₄ k) R₆₉ₚ7))
A₆₉ₚ7 : Fin 2 → Fin 3 → Trit
A₆₉ₚ7 fzero = vec₃ T₀ T₂ T₂
A₆₉ₚ7 (fsuc fzero) = vec₃ T₁ T₀ T₀
eqA₆₉ₚ7 : ∀ k i j → sumFin (λ l → (A₆₉ₚ7 k l) ⊗ (B₆₉ l i j)) ≡ (C₆₉ₚ7 k i j)
eqA₆₉ₚ7 fzero fzero fzero = refl
eqA₆₉ₚ7 fzero fzero (fsuc fzero) = refl
eqA₆₉ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ7 fzero (fsuc fzero) fzero = refl
eqA₆₉ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ7 (fsuc fzero) fzero fzero = refl
eqA₆₉ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₉ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₉ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₆₉ₚ7 (C₆₉ₚ7 k)) R̂₆₉ₚ7) i j ≡ (B₁₄ k i j)
eqB₆₉ₚ7 fzero fzero fzero = refl
eqB₆₉ₚ7 fzero fzero (fsuc fzero) = refl
eqB₆₉ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ7 fzero (fsuc fzero) fzero = refl
eqB₆₉ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ7 (fsuc fzero) fzero fzero = refl
eqB₆₉ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₉ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₉ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₉ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₉ₚ7 c k) ⊗ (T₆₉ k y z))) r → 10 ≤ r
hyp₆₉ₚ7 {r} ρ = V₁₄-bound r (transport-mat C₆₉ₚ7 L̂₆₉ₚ7 R̂₆₉ₚ7 B₁₄ eqB₆₉ₚ7 (to-basis C₆₉ₚ7 (leaf-coef B₆₉ A₆₉ₚ7 C₆₉ₚ7 eqA₆₉ₚ7 ρ)))

--   这一块的叶子用到的候选编号（升序）[7], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₉ₚ7 : Fin 1 → Fin 13
Sel₆₉ₚ7 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
o₆₉ₚ7 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₉ₚ7 q ≡ i)) → sumFin (λ k → (A₆₉ₚ7 c k) ⊗ (ω₆₉ i k)) ≡ T₀
o₆₉ₚ7 fzero .(Sel₆₉ₚ7 fzero) (fzero , refl) = refl
o₆₉ₚ7 (fsuc fzero) .(Sel₆₉ₚ7 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₉ₚ7 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₉ₚ7 (s q)) → 11 ≤ m + 10 → BT 13 11 3 ω₆₉ (Pos 3) (Out 3) T₆₉ (suc j) p b
lf₆₉ₚ7 pos pos-inj s pick h =
  leaf′ A₆₉ₚ7 pos pos-inj (λ q → Sel₆₉ₚ7 (s q)) pick (λ c q → o₆₉ₚ7 c (Sel₆₉ₚ7 (s q)) (s q , refl)) 10 hyp₆₉ₚ7 h

--   块 8: 目标轨道 15（flatten, 界 9）, 见证 q_l = 221121211, q_t = 000000000, s_r = 011201120（无转置）
L₆₉ₚ8 : Mat₃
L₆₉ₚ8 i j = (((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₉ₚ8 : Mat₃
R₆₉ₚ8 i j = (((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₉ₚ8 : Mat₃
L̂₆₉ₚ8 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₉ₚ8 : Mat₃
R̂₆₉ₚ8 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₆₉ₚ8 : Fin 2 → Mat₃
C₆₉ₚ8 k = (mm₃ L₆₉ₚ8 (mm₃ (B₁₅ k) R₆₉ₚ8))
A₆₉ₚ8 : Fin 2 → Fin 3 → Trit
A₆₉ₚ8 fzero = vec₃ T₁ T₂ T₀
A₆₉ₚ8 (fsuc fzero) = vec₃ T₁ T₀ T₁
eqA₆₉ₚ8 : ∀ k i j → sumFin (λ l → (A₆₉ₚ8 k l) ⊗ (B₆₉ l i j)) ≡ (C₆₉ₚ8 k i j)
eqA₆₉ₚ8 fzero fzero fzero = refl
eqA₆₉ₚ8 fzero fzero (fsuc fzero) = refl
eqA₆₉ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ8 fzero (fsuc fzero) fzero = refl
eqA₆₉ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ8 (fsuc fzero) fzero fzero = refl
eqA₆₉ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₉ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₉ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₆₉ₚ8 (C₆₉ₚ8 k)) R̂₆₉ₚ8) i j ≡ (B₁₅ k i j)
eqB₆₉ₚ8 fzero fzero fzero = refl
eqB₆₉ₚ8 fzero fzero (fsuc fzero) = refl
eqB₆₉ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ8 fzero (fsuc fzero) fzero = refl
eqB₆₉ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ8 (fsuc fzero) fzero fzero = refl
eqB₆₉ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₉ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₉ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₉ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₉ₚ8 c k) ⊗ (T₆₉ k y z))) r → 9 ≤ r
hyp₆₉ₚ8 {r} ρ = V₁₅-bound r (transport-mat C₆₉ₚ8 L̂₆₉ₚ8 R̂₆₉ₚ8 B₁₅ eqB₆₉ₚ8 (to-basis C₆₉ₚ8 (leaf-coef B₆₉ A₆₉ₚ8 C₆₉ₚ8 eqA₆₉ₚ8 ρ)))

--   这一块的叶子用到的候选编号（升序）[8], 叶子 8 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₆₉ₚ8 : Fin 1 → Fin 13
Sel₆₉ₚ8 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
o₆₉ₚ8 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₆₉ₚ8 q ≡ i)) → sumFin (λ k → (A₆₉ₚ8 c k) ⊗ (ω₆₉ i k)) ≡ T₀
o₆₉ₚ8 fzero .(Sel₆₉ₚ8 fzero) (fzero , refl) = refl
o₆₉ₚ8 (fsuc fzero) .(Sel₆₉ₚ8 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₆₉ₚ8 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₆₉ₚ8 (s q)) → 11 ≤ m + 9 → BT 13 11 3 ω₆₉ (Pos 3) (Out 3) T₆₉ (suc j) p b
lf₆₉ₚ8 pos pos-inj s pick h =
  leaf′ A₆₉ₚ8 pos pos-inj (λ q → Sel₆₉ₚ8 (s q)) pick (λ c q → o₆₉ₚ8 c (Sel₆₉ₚ8 (s q)) (s q , refl)) 9 hyp₆₉ₚ8 h

--   块 9: 目标轨道 15（flatten, 界 9）, 见证 q_l = 121211111, q_t = 000000000, s_r = 120202012（无转置）
L₆₉ₚ9 : Mat₃
L₆₉ₚ9 i j = (((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₉ₚ9 : Mat₃
R₆₉ₚ9 i j = (((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₉ₚ9 : Mat₃
L̂₆₉ₚ9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₆₉ₚ9 : Mat₃
R̂₆₉ₚ9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₉ₚ9 : Fin 2 → Mat₃
C₆₉ₚ9 k = (mm₃ L₆₉ₚ9 (mm₃ (B₁₅ k) R₆₉ₚ9))
A₆₉ₚ9 : Fin 2 → Fin 3 → Trit
A₆₉ₚ9 fzero = vec₃ T₀ T₂ T₂
A₆₉ₚ9 (fsuc fzero) = vec₃ T₁ T₀ T₂
eqA₆₉ₚ9 : ∀ k i j → sumFin (λ l → (A₆₉ₚ9 k l) ⊗ (B₆₉ l i j)) ≡ (C₆₉ₚ9 k i j)
eqA₆₉ₚ9 fzero fzero fzero = refl
eqA₆₉ₚ9 fzero fzero (fsuc fzero) = refl
eqA₆₉ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ9 fzero (fsuc fzero) fzero = refl
eqA₆₉ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ9 (fsuc fzero) fzero fzero = refl
eqA₆₉ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₉ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₉ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₆₉ₚ9 (C₆₉ₚ9 k)) R̂₆₉ₚ9) i j ≡ (B₁₅ k i j)
eqB₆₉ₚ9 fzero fzero fzero = refl
eqB₆₉ₚ9 fzero fzero (fsuc fzero) = refl
eqB₆₉ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ9 fzero (fsuc fzero) fzero = refl
eqB₆₉ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ9 (fsuc fzero) fzero fzero = refl
eqB₆₉ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₉ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₉ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₉ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₉ₚ9 c k) ⊗ (T₆₉ k y z))) r → 9 ≤ r
hyp₆₉ₚ9 {r} ρ = V₁₅-bound r (transport-mat C₆₉ₚ9 L̂₆₉ₚ9 R̂₆₉ₚ9 B₁₅ eqB₆₉ₚ9 (to-basis C₆₉ₚ9 (leaf-coef B₆₉ A₆₉ₚ9 C₆₉ₚ9 eqA₆₉ₚ9 ρ)))


--   块 10: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 001110210, q_t = 000000000, s_r = 220002120（无转置）
L₆₉ₚ10 : Mat₃
L₆₉ₚ10 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₆₉ₚ10 : Mat₃
R₆₉ₚ10 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₆₉ₚ10 : Mat₃
L̂₆₉ₚ10 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₆₉ₚ10 : Mat₃
R̂₆₉ₚ10 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₆₉ₚ10 : Fin 2 → Mat₃
C₆₉ₚ10 k = (mm₃ L₆₉ₚ10 (mm₃ (B₁₄ k) R₆₉ₚ10))
A₆₉ₚ10 : Fin 2 → Fin 3 → Trit
A₆₉ₚ10 fzero = vec₃ T₀ T₁ T₂
A₆₉ₚ10 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₆₉ₚ10 : ∀ k i j → sumFin (λ l → (A₆₉ₚ10 k l) ⊗ (B₆₉ l i j)) ≡ (C₆₉ₚ10 k i j)
eqA₆₉ₚ10 fzero fzero fzero = refl
eqA₆₉ₚ10 fzero fzero (fsuc fzero) = refl
eqA₆₉ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ10 fzero (fsuc fzero) fzero = refl
eqA₆₉ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ10 (fsuc fzero) fzero fzero = refl
eqA₆₉ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₉ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₉ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₆₉ₚ10 (C₆₉ₚ10 k)) R̂₆₉ₚ10) i j ≡ (B₁₄ k i j)
eqB₆₉ₚ10 fzero fzero fzero = refl
eqB₆₉ₚ10 fzero fzero (fsuc fzero) = refl
eqB₆₉ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ10 fzero (fsuc fzero) fzero = refl
eqB₆₉ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ10 (fsuc fzero) fzero fzero = refl
eqB₆₉ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₉ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₉ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₉ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₉ₚ10 c k) ⊗ (T₆₉ k y z))) r → 10 ≤ r
hyp₆₉ₚ10 {r} ρ = V₁₄-bound r (transport-mat C₆₉ₚ10 L̂₆₉ₚ10 R̂₆₉ₚ10 B₁₄ eqB₆₉ₚ10 (to-basis C₆₉ₚ10 (leaf-coef B₆₉ A₆₉ₚ10 C₆₉ₚ10 eqA₆₉ₚ10 ρ)))


--   块 11: 目标轨道 15（flatten, 界 9）, 见证 q_l = 221211111, q_t = 000000000, s_r = 102220012（无转置）
L₆₉ₚ11 : Mat₃
L₆₉ₚ11 i j = (((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₉ₚ11 : Mat₃
R₆₉ₚ11 i j = (((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₉ₚ11 : Mat₃
L̂₆₉ₚ11 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₉ₚ11 : Mat₃
R̂₆₉ₚ11 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₉ₚ11 : Fin 2 → Mat₃
C₆₉ₚ11 k = (mm₃ L₆₉ₚ11 (mm₃ (B₁₅ k) R₆₉ₚ11))
A₆₉ₚ11 : Fin 2 → Fin 3 → Trit
A₆₉ₚ11 fzero = vec₃ T₂ T₀ T₂
A₆₉ₚ11 (fsuc fzero) = vec₃ T₀ T₁ T₂
eqA₆₉ₚ11 : ∀ k i j → sumFin (λ l → (A₆₉ₚ11 k l) ⊗ (B₆₉ l i j)) ≡ (C₆₉ₚ11 k i j)
eqA₆₉ₚ11 fzero fzero fzero = refl
eqA₆₉ₚ11 fzero fzero (fsuc fzero) = refl
eqA₆₉ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ11 fzero (fsuc fzero) fzero = refl
eqA₆₉ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ11 (fsuc fzero) fzero fzero = refl
eqA₆₉ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₉ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₉ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₆₉ₚ11 (C₆₉ₚ11 k)) R̂₆₉ₚ11) i j ≡ (B₁₅ k i j)
eqB₆₉ₚ11 fzero fzero fzero = refl
eqB₆₉ₚ11 fzero fzero (fsuc fzero) = refl
eqB₆₉ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ11 fzero (fsuc fzero) fzero = refl
eqB₆₉ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ11 (fsuc fzero) fzero fzero = refl
eqB₆₉ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₉ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₉ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₉ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₉ₚ11 c k) ⊗ (T₆₉ k y z))) r → 9 ≤ r
hyp₆₉ₚ11 {r} ρ = V₁₅-bound r (transport-mat C₆₉ₚ11 L̂₆₉ₚ11 R̂₆₉ₚ11 B₁₅ eqB₆₉ₚ11 (to-basis C₆₉ₚ11 (leaf-coef B₆₉ A₆₉ₚ11 C₆₉ₚ11 eqA₆₉ₚ11 ρ)))


--   块 12: 目标轨道 15（flatten, 界 9）, 见证 q_l = 221121111, q_t = 000000000, s_r = 022110202（无转置）
L₆₉ₚ12 : Mat₃
L₆₉ₚ12 i j = (((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₆₉ₚ12 : Mat₃
R₆₉ₚ12 i j = (((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₉ₚ12 : Mat₃
L̂₆₉ₚ12 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₉ₚ12 : Mat₃
R̂₆₉ₚ12 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₉ₚ12 : Fin 2 → Mat₃
C₆₉ₚ12 k = (mm₃ L₆₉ₚ12 (mm₃ (B₁₅ k) R₆₉ₚ12))
A₆₉ₚ12 : Fin 2 → Fin 3 → Trit
A₆₉ₚ12 fzero = vec₃ T₂ T₁ T₀
A₆₉ₚ12 (fsuc fzero) = vec₃ T₀ T₁ T₂
eqA₆₉ₚ12 : ∀ k i j → sumFin (λ l → (A₆₉ₚ12 k l) ⊗ (B₆₉ l i j)) ≡ (C₆₉ₚ12 k i j)
eqA₆₉ₚ12 fzero fzero fzero = refl
eqA₆₉ₚ12 fzero fzero (fsuc fzero) = refl
eqA₆₉ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ12 fzero (fsuc fzero) fzero = refl
eqA₆₉ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ12 (fsuc fzero) fzero fzero = refl
eqA₆₉ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₉ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₉ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₉ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₆₉ₚ12 (C₆₉ₚ12 k)) R̂₆₉ₚ12) i j ≡ (B₁₅ k i j)
eqB₆₉ₚ12 fzero fzero fzero = refl
eqB₆₉ₚ12 fzero fzero (fsuc fzero) = refl
eqB₆₉ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ12 fzero (fsuc fzero) fzero = refl
eqB₆₉ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ12 (fsuc fzero) fzero fzero = refl
eqB₆₉ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₉ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₉ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₉ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₉ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₆₉ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₉ₚ12 c k) ⊗ (T₆₉ k y z))) r → 9 ≤ r
hyp₆₉ₚ12 {r} ρ = V₁₅-bound r (transport-mat C₆₉ₚ12 L̂₆₉ₚ12 R̂₆₉ₚ12 B₁₅ eqB₆₉ₚ12 (to-basis C₆₉ₚ12 (leaf-coef B₆₉ A₆₉ₚ12 C₆₉ₚ12 eqA₆₉ₚ12 ρ)))


-- 叶子（243 片: 直线 0、平面 243）: 路径、mask 选中的格（证书从最早的一格数起; 内核的 path-nth 从最新数起, 所以格取 n−1−格）
--   叶 0: 路径 (0, 0), 选格 [0, 1], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ0 : Fin 2 → Fin 1
s₆₉ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1: 路径 (1, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ1 : Fin 2 → Fin 1
s₆₉ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2: 路径 (1, 1), 选格 [0, 1], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ2 : Fin 2 → Fin 1
s₆₉ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 3: 路径 (2), 选格 [0], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ3 : Fin 1 → Fin 1
s₆₉ₗ3 = (λ { fzero → fzero })

--   叶 4: 路径 (3), 选格 [0], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ4 : Fin 1 → Fin 1
s₆₉ₗ4 = (λ { fzero → fzero })

--   叶 5: 路径 (4, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ5 : Fin 2 → Fin 1
s₆₉ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 6: 路径 (4, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ6 : Fin 2 → Fin 1
s₆₉ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 7: 路径 (4, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ7 : Fin 2 → Fin 1
s₆₉ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 8: 路径 (4, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ8 : Fin 1 → Fin 1
s₆₉ₗ8 = (λ { fzero → fzero })

--   叶 9: 路径 (4, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ9 : Fin 1 → Fin 1
s₆₉ₗ9 = (λ { fzero → fzero })

--   叶 10: 路径 (4, 4), 选格 [0, 1], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ10 : Fin 2 → Fin 1
s₆₉ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 11: 路径 (5), 选格 [0], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ11 : Fin 1 → Fin 1
s₆₉ₗ11 = (λ { fzero → fzero })

--   叶 12: 路径 (6), 选格 [0], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ12 : Fin 1 → Fin 1
s₆₉ₗ12 = (λ { fzero → fzero })

--   叶 13: 路径 (7), 选格 [0], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ13 : Fin 1 → Fin 1
s₆₉ₗ13 = (λ { fzero → fzero })

--   叶 14: 路径 (8, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ14 : Fin 2 → Fin 1
s₆₉ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 15: 路径 (8, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ15 : Fin 2 → Fin 1
s₆₉ₗ15 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 16: 路径 (8, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ16 : Fin 2 → Fin 1
s₆₉ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 17: 路径 (8, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ17 : Fin 1 → Fin 1
s₆₉ₗ17 = (λ { fzero → fzero })

--   叶 18: 路径 (8, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ18 : Fin 1 → Fin 1
s₆₉ₗ18 = (λ { fzero → fzero })

--   叶 19: 路径 (8, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ19 : Fin 2 → Fin 1
s₆₉ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 20: 路径 (8, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ20 : Fin 2 → Fin 1
s₆₉ₗ20 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 21: 路径 (8, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ21 : Fin 2 → Fin 1
s₆₉ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 22: 路径 (8, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ22 : Fin 1 → Fin 1
s₆₉ₗ22 = (λ { fzero → fzero })

--   叶 23: 路径 (8, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ23 : Fin 1 → Fin 1
s₆₉ₗ23 = (λ { fzero → fzero })

--   叶 24: 路径 (8, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ24 : Fin 2 → Fin 1
s₆₉ₗ24 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 25: 路径 (8, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ25 : Fin 1 → Fin 1
s₆₉ₗ25 = (λ { fzero → fzero })

--   叶 26: 路径 (8, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ26 : Fin 1 → Fin 1
s₆₉ₗ26 = (λ { fzero → fzero })

--   叶 27: 路径 (8, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ27 : Fin 1 → Fin 1
s₆₉ₗ27 = (λ { fzero → fzero })

--   叶 28: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ28 : Fin 2 → Fin 1
s₆₉ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 29: 路径 (9, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ29 : Fin 2 → Fin 1
s₆₉ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 30: 路径 (9, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ30 : Fin 2 → Fin 1
s₆₉ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 31: 路径 (9, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ31 : Fin 2 → Fin 1
s₆₉ₗ31 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 32: 路径 (9, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ32 : Fin 1 → Fin 1
s₆₉ₗ32 = (λ { fzero → fzero })

--   叶 33: 路径 (9, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ33 : Fin 1 → Fin 1
s₆₉ₗ33 = (λ { fzero → fzero })

--   叶 34: 路径 (9, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ34 : Fin 2 → Fin 1
s₆₉ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 35: 路径 (9, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ35 : Fin 2 → Fin 1
s₆₉ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 36: 路径 (9, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ36 : Fin 2 → Fin 1
s₆₉ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 37: 路径 (9, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ37 : Fin 1 → Fin 1
s₆₉ₗ37 = (λ { fzero → fzero })

--   叶 38: 路径 (9, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ38 : Fin 1 → Fin 1
s₆₉ₗ38 = (λ { fzero → fzero })

--   叶 39: 路径 (9, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ39 : Fin 2 → Fin 1
s₆₉ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 40: 路径 (9, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ40 : Fin 1 → Fin 1
s₆₉ₗ40 = (λ { fzero → fzero })

--   叶 41: 路径 (9, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ41 : Fin 1 → Fin 1
s₆₉ₗ41 = (λ { fzero → fzero })

--   叶 42: 路径 (9, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ42 : Fin 1 → Fin 1
s₆₉ₗ42 = (λ { fzero → fzero })

--   叶 43: 路径 (9, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ43 : Fin 2 → Fin 1
s₆₉ₗ43 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 44: 路径 (9, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ44 : Fin 2 → Fin 1
s₆₉ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 45: 路径 (9, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ45 : Fin 2 → Fin 1
s₆₉ₗ45 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 46: 路径 (9, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ46 : Fin 1 → Fin 1
s₆₉ₗ46 = (λ { fzero → fzero })

--   叶 47: 路径 (9, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ47 : Fin 1 → Fin 1
s₆₉ₗ47 = (λ { fzero → fzero })

--   叶 48: 路径 (9, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ48 : Fin 2 → Fin 1
s₆₉ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 49: 路径 (9, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ49 : Fin 2 → Fin 1
s₆₉ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 50: 路径 (9, 8, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ50 : Fin 2 → Fin 1
s₆₉ₗ50 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 51: 路径 (9, 8, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ51 : Fin 1 → Fin 1
s₆₉ₗ51 = (λ { fzero → fzero })

--   叶 52: 路径 (9, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ52 : Fin 1 → Fin 1
s₆₉ₗ52 = (λ { fzero → fzero })

--   叶 53: 路径 (9, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ53 : Fin 2 → Fin 1
s₆₉ₗ53 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 54: 路径 (9, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ54 : Fin 1 → Fin 1
s₆₉ₗ54 = (λ { fzero → fzero })

--   叶 55: 路径 (9, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ55 : Fin 1 → Fin 1
s₆₉ₗ55 = (λ { fzero → fzero })

--   叶 56: 路径 (9, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ56 : Fin 1 → Fin 1
s₆₉ₗ56 = (λ { fzero → fzero })

--   叶 57: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ57 : Fin 2 → Fin 1
s₆₉ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 58: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₆₉ₗ58 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₆₉ₚ9 c k) ⊗ (ω₆₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₉ₗ58 fzero fzero = refl
orth₆₉ₗ58 fzero (fsuc fzero) = refl
orth₆₉ₗ58 (fsuc fzero) fzero = refl
orth₆₉ₗ58 (fsuc fzero) (fsuc fzero) = refl

--   叶 59: 路径 (10), 选格 [0], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₆₉ₗ59 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₉ₚ10 c k) ⊗ (ω₆₉ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₉ₗ59 fzero fzero = refl
orth₆₉ₗ59 (fsuc fzero) fzero = refl

--   叶 60: 路径 (11, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ60 : Fin 2 → Fin 1
s₆₉ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 61: 路径 (11, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ61 : Fin 2 → Fin 1
s₆₉ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 62: 路径 (11, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ62 : Fin 2 → Fin 1
s₆₉ₗ62 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 63: 路径 (11, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ63 : Fin 1 → Fin 1
s₆₉ₗ63 = (λ { fzero → fzero })

--   叶 64: 路径 (11, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ64 : Fin 1 → Fin 1
s₆₉ₗ64 = (λ { fzero → fzero })

--   叶 65: 路径 (11, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ65 : Fin 2 → Fin 1
s₆₉ₗ65 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 66: 路径 (11, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ66 : Fin 2 → Fin 1
s₆₉ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 67: 路径 (11, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ67 : Fin 2 → Fin 1
s₆₉ₗ67 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 68: 路径 (11, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ68 : Fin 1 → Fin 1
s₆₉ₗ68 = (λ { fzero → fzero })

--   叶 69: 路径 (11, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ69 : Fin 1 → Fin 1
s₆₉ₗ69 = (λ { fzero → fzero })

--   叶 70: 路径 (11, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ70 : Fin 2 → Fin 1
s₆₉ₗ70 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 71: 路径 (11, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ71 : Fin 1 → Fin 1
s₆₉ₗ71 = (λ { fzero → fzero })

--   叶 72: 路径 (11, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ72 : Fin 1 → Fin 1
s₆₉ₗ72 = (λ { fzero → fzero })

--   叶 73: 路径 (11, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ73 : Fin 1 → Fin 1
s₆₉ₗ73 = (λ { fzero → fzero })

--   叶 74: 路径 (11, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ74 : Fin 2 → Fin 1
s₆₉ₗ74 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 75: 路径 (11, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ75 : Fin 2 → Fin 1
s₆₉ₗ75 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 76: 路径 (11, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ76 : Fin 2 → Fin 1
s₆₉ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 77: 路径 (11, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ77 : Fin 1 → Fin 1
s₆₉ₗ77 = (λ { fzero → fzero })

--   叶 78: 路径 (11, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ78 : Fin 1 → Fin 1
s₆₉ₗ78 = (λ { fzero → fzero })

--   叶 79: 路径 (11, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ79 : Fin 2 → Fin 1
s₆₉ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 80: 路径 (11, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ80 : Fin 2 → Fin 1
s₆₉ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 81: 路径 (11, 8, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ81 : Fin 2 → Fin 1
s₆₉ₗ81 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 82: 路径 (11, 8, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ82 : Fin 1 → Fin 1
s₆₉ₗ82 = (λ { fzero → fzero })

--   叶 83: 路径 (11, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ83 : Fin 1 → Fin 1
s₆₉ₗ83 = (λ { fzero → fzero })

--   叶 84: 路径 (11, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ84 : Fin 2 → Fin 1
s₆₉ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 85: 路径 (11, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ85 : Fin 1 → Fin 1
s₆₉ₗ85 = (λ { fzero → fzero })

--   叶 86: 路径 (11, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ86 : Fin 1 → Fin 1
s₆₉ₗ86 = (λ { fzero → fzero })

--   叶 87: 路径 (11, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ87 : Fin 1 → Fin 1
s₆₉ₗ87 = (λ { fzero → fzero })

--   叶 88: 路径 (11, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ88 : Fin 2 → Fin 1
s₆₉ₗ88 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 89: 路径 (11, 9, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ89 : Fin 2 → Fin 1
s₆₉ₗ89 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 90: 路径 (11, 9, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ90 : Fin 2 → Fin 1
s₆₉ₗ90 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 91: 路径 (11, 9, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ91 : Fin 2 → Fin 1
s₆₉ₗ91 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 92: 路径 (11, 9, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ92 : Fin 1 → Fin 1
s₆₉ₗ92 = (λ { fzero → fzero })

--   叶 93: 路径 (11, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ93 : Fin 1 → Fin 1
s₆₉ₗ93 = (λ { fzero → fzero })

--   叶 94: 路径 (11, 9, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ94 : Fin 2 → Fin 1
s₆₉ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 95: 路径 (11, 9, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ95 : Fin 2 → Fin 1
s₆₉ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 96: 路径 (11, 9, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ96 : Fin 2 → Fin 1
s₆₉ₗ96 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 97: 路径 (11, 9, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ97 : Fin 1 → Fin 1
s₆₉ₗ97 = (λ { fzero → fzero })

--   叶 98: 路径 (11, 9, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ98 : Fin 1 → Fin 1
s₆₉ₗ98 = (λ { fzero → fzero })

--   叶 99: 路径 (11, 9, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ99 : Fin 2 → Fin 1
s₆₉ₗ99 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 100: 路径 (11, 9, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ100 : Fin 1 → Fin 1
s₆₉ₗ100 = (λ { fzero → fzero })

--   叶 101: 路径 (11, 9, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ101 : Fin 1 → Fin 1
s₆₉ₗ101 = (λ { fzero → fzero })

--   叶 102: 路径 (11, 9, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ102 : Fin 1 → Fin 1
s₆₉ₗ102 = (λ { fzero → fzero })

--   叶 103: 路径 (11, 9, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ103 : Fin 2 → Fin 1
s₆₉ₗ103 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 104: 路径 (11, 9, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ104 : Fin 2 → Fin 1
s₆₉ₗ104 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 105: 路径 (11, 9, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ105 : Fin 2 → Fin 1
s₆₉ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 106: 路径 (11, 9, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ106 : Fin 1 → Fin 1
s₆₉ₗ106 = (λ { fzero → fzero })

--   叶 107: 路径 (11, 9, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ107 : Fin 1 → Fin 1
s₆₉ₗ107 = (λ { fzero → fzero })

--   叶 108: 路径 (11, 9, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ108 : Fin 2 → Fin 1
s₆₉ₗ108 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 109: 路径 (11, 9, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ109 : Fin 2 → Fin 1
s₆₉ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 110: 路径 (11, 9, 8, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ110 : Fin 2 → Fin 1
s₆₉ₗ110 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 111: 路径 (11, 9, 8, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ111 : Fin 1 → Fin 1
s₆₉ₗ111 = (λ { fzero → fzero })

--   叶 112: 路径 (11, 9, 8, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ112 : Fin 1 → Fin 1
s₆₉ₗ112 = (λ { fzero → fzero })

--   叶 113: 路径 (11, 9, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ113 : Fin 2 → Fin 1
s₆₉ₗ113 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 114: 路径 (11, 9, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ114 : Fin 1 → Fin 1
s₆₉ₗ114 = (λ { fzero → fzero })

--   叶 115: 路径 (11, 9, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ115 : Fin 1 → Fin 1
s₆₉ₗ115 = (λ { fzero → fzero })

--   叶 116: 路径 (11, 9, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ116 : Fin 1 → Fin 1
s₆₉ₗ116 = (λ { fzero → fzero })

--   叶 117: 路径 (11, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ117 : Fin 2 → Fin 1
s₆₉ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 118: 路径 (11, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₆₉ₗ118 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₆₉ₚ9 c k) ⊗ (ω₆₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₉ₗ118 fzero fzero = refl
orth₆₉ₗ118 fzero (fsuc fzero) = refl
orth₆₉ₗ118 (fsuc fzero) fzero = refl
orth₆₉ₗ118 (fsuc fzero) (fsuc fzero) = refl

--   叶 119: 路径 (11, 10), 选格 [1], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₆₉ₗ119 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₉ₚ10 c k) ⊗ (ω₆₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₉ₗ119 fzero fzero = refl
orth₆₉ₗ119 (fsuc fzero) fzero = refl

--   叶 120: 路径 (11, 11), 选格 [0, 1], 平面, 块 11; 证书: 轨道 15（flatten, 9）
orth₆₉ₗ120 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₆₉ₚ11 c k) ⊗ (ω₆₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₉ₗ120 fzero fzero = refl
orth₆₉ₗ120 fzero (fsuc fzero) = refl
orth₆₉ₗ120 (fsuc fzero) fzero = refl
orth₆₉ₗ120 (fsuc fzero) (fsuc fzero) = refl

--   叶 121: 路径 (12, 0, 0), 选格 [1, 2], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ121 : Fin 2 → Fin 1
s₆₉ₗ121 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 122: 路径 (12, 1, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ122 : Fin 2 → Fin 1
s₆₉ₗ122 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 123: 路径 (12, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ123 : Fin 2 → Fin 1
s₆₉ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 124: 路径 (12, 2), 选格 [1], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ124 : Fin 1 → Fin 1
s₆₉ₗ124 = (λ { fzero → fzero })

--   叶 125: 路径 (12, 3), 选格 [1], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ125 : Fin 1 → Fin 1
s₆₉ₗ125 = (λ { fzero → fzero })

--   叶 126: 路径 (12, 4, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ126 : Fin 2 → Fin 1
s₆₉ₗ126 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 127: 路径 (12, 4, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ127 : Fin 2 → Fin 1
s₆₉ₗ127 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 128: 路径 (12, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ128 : Fin 2 → Fin 1
s₆₉ₗ128 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 129: 路径 (12, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ129 : Fin 1 → Fin 1
s₆₉ₗ129 = (λ { fzero → fzero })

--   叶 130: 路径 (12, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ130 : Fin 1 → Fin 1
s₆₉ₗ130 = (λ { fzero → fzero })

--   叶 131: 路径 (12, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ131 : Fin 2 → Fin 1
s₆₉ₗ131 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 132: 路径 (12, 5), 选格 [1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ132 : Fin 1 → Fin 1
s₆₉ₗ132 = (λ { fzero → fzero })

--   叶 133: 路径 (12, 6), 选格 [1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ133 : Fin 1 → Fin 1
s₆₉ₗ133 = (λ { fzero → fzero })

--   叶 134: 路径 (12, 7), 选格 [1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ134 : Fin 1 → Fin 1
s₆₉ₗ134 = (λ { fzero → fzero })

--   叶 135: 路径 (12, 8, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ135 : Fin 2 → Fin 1
s₆₉ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 136: 路径 (12, 8, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ136 : Fin 2 → Fin 1
s₆₉ₗ136 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 137: 路径 (12, 8, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ137 : Fin 2 → Fin 1
s₆₉ₗ137 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 138: 路径 (12, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ138 : Fin 1 → Fin 1
s₆₉ₗ138 = (λ { fzero → fzero })

--   叶 139: 路径 (12, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ139 : Fin 1 → Fin 1
s₆₉ₗ139 = (λ { fzero → fzero })

--   叶 140: 路径 (12, 8, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ140 : Fin 2 → Fin 1
s₆₉ₗ140 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 141: 路径 (12, 8, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ141 : Fin 2 → Fin 1
s₆₉ₗ141 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 142: 路径 (12, 8, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ142 : Fin 2 → Fin 1
s₆₉ₗ142 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 143: 路径 (12, 8, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ143 : Fin 1 → Fin 1
s₆₉ₗ143 = (λ { fzero → fzero })

--   叶 144: 路径 (12, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ144 : Fin 1 → Fin 1
s₆₉ₗ144 = (λ { fzero → fzero })

--   叶 145: 路径 (12, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ145 : Fin 2 → Fin 1
s₆₉ₗ145 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 146: 路径 (12, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ146 : Fin 1 → Fin 1
s₆₉ₗ146 = (λ { fzero → fzero })

--   叶 147: 路径 (12, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ147 : Fin 1 → Fin 1
s₆₉ₗ147 = (λ { fzero → fzero })

--   叶 148: 路径 (12, 8, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ148 : Fin 1 → Fin 1
s₆₉ₗ148 = (λ { fzero → fzero })

--   叶 149: 路径 (12, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ149 : Fin 2 → Fin 1
s₆₉ₗ149 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 150: 路径 (12, 9, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ150 : Fin 2 → Fin 1
s₆₉ₗ150 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 151: 路径 (12, 9, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ151 : Fin 2 → Fin 1
s₆₉ₗ151 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 152: 路径 (12, 9, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ152 : Fin 2 → Fin 1
s₆₉ₗ152 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 153: 路径 (12, 9, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ153 : Fin 1 → Fin 1
s₆₉ₗ153 = (λ { fzero → fzero })

--   叶 154: 路径 (12, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ154 : Fin 1 → Fin 1
s₆₉ₗ154 = (λ { fzero → fzero })

--   叶 155: 路径 (12, 9, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ155 : Fin 2 → Fin 1
s₆₉ₗ155 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 156: 路径 (12, 9, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ156 : Fin 2 → Fin 1
s₆₉ₗ156 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 157: 路径 (12, 9, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ157 : Fin 2 → Fin 1
s₆₉ₗ157 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 158: 路径 (12, 9, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ158 : Fin 1 → Fin 1
s₆₉ₗ158 = (λ { fzero → fzero })

--   叶 159: 路径 (12, 9, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ159 : Fin 1 → Fin 1
s₆₉ₗ159 = (λ { fzero → fzero })

--   叶 160: 路径 (12, 9, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ160 : Fin 2 → Fin 1
s₆₉ₗ160 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 161: 路径 (12, 9, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ161 : Fin 1 → Fin 1
s₆₉ₗ161 = (λ { fzero → fzero })

--   叶 162: 路径 (12, 9, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ162 : Fin 1 → Fin 1
s₆₉ₗ162 = (λ { fzero → fzero })

--   叶 163: 路径 (12, 9, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ163 : Fin 1 → Fin 1
s₆₉ₗ163 = (λ { fzero → fzero })

--   叶 164: 路径 (12, 9, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ164 : Fin 2 → Fin 1
s₆₉ₗ164 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 165: 路径 (12, 9, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ165 : Fin 2 → Fin 1
s₆₉ₗ165 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 166: 路径 (12, 9, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ166 : Fin 2 → Fin 1
s₆₉ₗ166 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 167: 路径 (12, 9, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ167 : Fin 1 → Fin 1
s₆₉ₗ167 = (λ { fzero → fzero })

--   叶 168: 路径 (12, 9, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ168 : Fin 1 → Fin 1
s₆₉ₗ168 = (λ { fzero → fzero })

--   叶 169: 路径 (12, 9, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ169 : Fin 2 → Fin 1
s₆₉ₗ169 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 170: 路径 (12, 9, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ170 : Fin 2 → Fin 1
s₆₉ₗ170 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 171: 路径 (12, 9, 8, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ171 : Fin 2 → Fin 1
s₆₉ₗ171 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 172: 路径 (12, 9, 8, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ172 : Fin 1 → Fin 1
s₆₉ₗ172 = (λ { fzero → fzero })

--   叶 173: 路径 (12, 9, 8, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ173 : Fin 1 → Fin 1
s₆₉ₗ173 = (λ { fzero → fzero })

--   叶 174: 路径 (12, 9, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ174 : Fin 2 → Fin 1
s₆₉ₗ174 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 175: 路径 (12, 9, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ175 : Fin 1 → Fin 1
s₆₉ₗ175 = (λ { fzero → fzero })

--   叶 176: 路径 (12, 9, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ176 : Fin 1 → Fin 1
s₆₉ₗ176 = (λ { fzero → fzero })

--   叶 177: 路径 (12, 9, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ177 : Fin 1 → Fin 1
s₆₉ₗ177 = (λ { fzero → fzero })

--   叶 178: 路径 (12, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ178 : Fin 2 → Fin 1
s₆₉ₗ178 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 179: 路径 (12, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₆₉ₗ179 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₆₉ₚ9 c k) ⊗ (ω₆₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₉ₗ179 fzero fzero = refl
orth₆₉ₗ179 fzero (fsuc fzero) = refl
orth₆₉ₗ179 (fsuc fzero) fzero = refl
orth₆₉ₗ179 (fsuc fzero) (fsuc fzero) = refl

--   叶 180: 路径 (12, 10), 选格 [1], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₆₉ₗ180 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₉ₚ10 c k) ⊗ (ω₆₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₉ₗ180 fzero fzero = refl
orth₆₉ₗ180 (fsuc fzero) fzero = refl

--   叶 181: 路径 (12, 11, 0, 0), 选格 [2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ181 : Fin 2 → Fin 1
s₆₉ₗ181 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 182: 路径 (12, 11, 1, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ182 : Fin 2 → Fin 1
s₆₉ₗ182 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 183: 路径 (12, 11, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ183 : Fin 2 → Fin 1
s₆₉ₗ183 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 184: 路径 (12, 11, 2), 选格 [2], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ184 : Fin 1 → Fin 1
s₆₉ₗ184 = (λ { fzero → fzero })

--   叶 185: 路径 (12, 11, 3), 选格 [2], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ185 : Fin 1 → Fin 1
s₆₉ₗ185 = (λ { fzero → fzero })

--   叶 186: 路径 (12, 11, 4, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ186 : Fin 2 → Fin 1
s₆₉ₗ186 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 187: 路径 (12, 11, 4, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ187 : Fin 2 → Fin 1
s₆₉ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 188: 路径 (12, 11, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ188 : Fin 2 → Fin 1
s₆₉ₗ188 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 189: 路径 (12, 11, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ189 : Fin 1 → Fin 1
s₆₉ₗ189 = (λ { fzero → fzero })

--   叶 190: 路径 (12, 11, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ190 : Fin 1 → Fin 1
s₆₉ₗ190 = (λ { fzero → fzero })

--   叶 191: 路径 (12, 11, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ191 : Fin 2 → Fin 1
s₆₉ₗ191 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 192: 路径 (12, 11, 5), 选格 [2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ192 : Fin 1 → Fin 1
s₆₉ₗ192 = (λ { fzero → fzero })

--   叶 193: 路径 (12, 11, 6), 选格 [2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ193 : Fin 1 → Fin 1
s₆₉ₗ193 = (λ { fzero → fzero })

--   叶 194: 路径 (12, 11, 7), 选格 [2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ194 : Fin 1 → Fin 1
s₆₉ₗ194 = (λ { fzero → fzero })

--   叶 195: 路径 (12, 11, 8, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ195 : Fin 2 → Fin 1
s₆₉ₗ195 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 196: 路径 (12, 11, 8, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ196 : Fin 2 → Fin 1
s₆₉ₗ196 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 197: 路径 (12, 11, 8, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ197 : Fin 2 → Fin 1
s₆₉ₗ197 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 198: 路径 (12, 11, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ198 : Fin 1 → Fin 1
s₆₉ₗ198 = (λ { fzero → fzero })

--   叶 199: 路径 (12, 11, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ199 : Fin 1 → Fin 1
s₆₉ₗ199 = (λ { fzero → fzero })

--   叶 200: 路径 (12, 11, 8, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ200 : Fin 2 → Fin 1
s₆₉ₗ200 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 201: 路径 (12, 11, 8, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ201 : Fin 2 → Fin 1
s₆₉ₗ201 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 202: 路径 (12, 11, 8, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ202 : Fin 2 → Fin 1
s₆₉ₗ202 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 203: 路径 (12, 11, 8, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ203 : Fin 1 → Fin 1
s₆₉ₗ203 = (λ { fzero → fzero })

--   叶 204: 路径 (12, 11, 8, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ204 : Fin 1 → Fin 1
s₆₉ₗ204 = (λ { fzero → fzero })

--   叶 205: 路径 (12, 11, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ205 : Fin 2 → Fin 1
s₆₉ₗ205 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 206: 路径 (12, 11, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ206 : Fin 1 → Fin 1
s₆₉ₗ206 = (λ { fzero → fzero })

--   叶 207: 路径 (12, 11, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ207 : Fin 1 → Fin 1
s₆₉ₗ207 = (λ { fzero → fzero })

--   叶 208: 路径 (12, 11, 8, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ208 : Fin 1 → Fin 1
s₆₉ₗ208 = (λ { fzero → fzero })

--   叶 209: 路径 (12, 11, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ209 : Fin 2 → Fin 1
s₆₉ₗ209 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 210: 路径 (12, 11, 9, 0, 0), 选格 [3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ210 : Fin 2 → Fin 1
s₆₉ₗ210 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 211: 路径 (12, 11, 9, 1, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ211 : Fin 2 → Fin 1
s₆₉ₗ211 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 212: 路径 (12, 11, 9, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ212 : Fin 2 → Fin 1
s₆₉ₗ212 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 213: 路径 (12, 11, 9, 2), 选格 [3], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ213 : Fin 1 → Fin 1
s₆₉ₗ213 = (λ { fzero → fzero })

--   叶 214: 路径 (12, 11, 9, 3), 选格 [3], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ214 : Fin 1 → Fin 1
s₆₉ₗ214 = (λ { fzero → fzero })

--   叶 215: 路径 (12, 11, 9, 4, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ215 : Fin 2 → Fin 1
s₆₉ₗ215 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 216: 路径 (12, 11, 9, 4, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ216 : Fin 2 → Fin 1
s₆₉ₗ216 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 217: 路径 (12, 11, 9, 4, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ217 : Fin 2 → Fin 1
s₆₉ₗ217 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 218: 路径 (12, 11, 9, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ218 : Fin 1 → Fin 1
s₆₉ₗ218 = (λ { fzero → fzero })

--   叶 219: 路径 (12, 11, 9, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ219 : Fin 1 → Fin 1
s₆₉ₗ219 = (λ { fzero → fzero })

--   叶 220: 路径 (12, 11, 9, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ220 : Fin 2 → Fin 1
s₆₉ₗ220 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 221: 路径 (12, 11, 9, 5), 选格 [3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ221 : Fin 1 → Fin 1
s₆₉ₗ221 = (λ { fzero → fzero })

--   叶 222: 路径 (12, 11, 9, 6), 选格 [3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ222 : Fin 1 → Fin 1
s₆₉ₗ222 = (λ { fzero → fzero })

--   叶 223: 路径 (12, 11, 9, 7), 选格 [3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ223 : Fin 1 → Fin 1
s₆₉ₗ223 = (λ { fzero → fzero })

--   叶 224: 路径 (12, 11, 9, 8, 0, 0), 选格 [4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ224 : Fin 2 → Fin 1
s₆₉ₗ224 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 225: 路径 (12, 11, 9, 8, 1, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ225 : Fin 2 → Fin 1
s₆₉ₗ225 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 226: 路径 (12, 11, 9, 8, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ226 : Fin 2 → Fin 1
s₆₉ₗ226 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 227: 路径 (12, 11, 9, 8, 2), 选格 [4], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ227 : Fin 1 → Fin 1
s₆₉ₗ227 = (λ { fzero → fzero })

--   叶 228: 路径 (12, 11, 9, 8, 3), 选格 [4], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ228 : Fin 1 → Fin 1
s₆₉ₗ228 = (λ { fzero → fzero })

--   叶 229: 路径 (12, 11, 9, 8, 4, 0, 0), 选格 [5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ229 : Fin 2 → Fin 1
s₆₉ₗ229 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 230: 路径 (12, 11, 9, 8, 4, 1, 0, 0), 选格 [6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ230 : Fin 2 → Fin 1
s₆₉ₗ230 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 231: 路径 (12, 11, 9, 8, 4, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ231 : Fin 2 → Fin 1
s₆₉ₗ231 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 232: 路径 (12, 11, 9, 8, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ232 : Fin 1 → Fin 1
s₆₉ₗ232 = (λ { fzero → fzero })

--   叶 233: 路径 (12, 11, 9, 8, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ233 : Fin 1 → Fin 1
s₆₉ₗ233 = (λ { fzero → fzero })

--   叶 234: 路径 (12, 11, 9, 8, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ234 : Fin 2 → Fin 1
s₆₉ₗ234 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 235: 路径 (12, 11, 9, 8, 5), 选格 [4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ235 : Fin 1 → Fin 1
s₆₉ₗ235 = (λ { fzero → fzero })

--   叶 236: 路径 (12, 11, 9, 8, 6), 选格 [4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ236 : Fin 1 → Fin 1
s₆₉ₗ236 = (λ { fzero → fzero })

--   叶 237: 路径 (12, 11, 9, 8, 7), 选格 [4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0]
s₆₉ₗ237 : Fin 1 → Fin 1
s₆₉ₗ237 = (λ { fzero → fzero })

--   叶 238: 路径 (12, 11, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 15（flatten, 9）
--   格 → 编号: [0, 0]
s₆₉ₗ238 : Fin 2 → Fin 1
s₆₉ₗ238 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 239: 路径 (12, 11, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 15（flatten, 9）
orth₆₉ₗ239 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₆₉ₚ9 c k) ⊗ (ω₆₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₉ₗ239 fzero fzero = refl
orth₆₉ₗ239 fzero (fsuc fzero) = refl
orth₆₉ₗ239 (fsuc fzero) fzero = refl
orth₆₉ₗ239 (fsuc fzero) (fsuc fzero) = refl

--   叶 240: 路径 (12, 11, 10), 选格 [2], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₆₉ₗ240 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₆₉ₚ10 c k) ⊗ (ω₆₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₆₉ₗ240 fzero fzero = refl
orth₆₉ₗ240 (fsuc fzero) fzero = refl

--   叶 241: 路径 (12, 11, 11), 选格 [1, 2], 平面, 块 11; 证书: 轨道 15（flatten, 9）
orth₆₉ₗ241 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₆₉ₚ11 c k) ⊗ (ω₆₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₉ₗ241 fzero fzero = refl
orth₆₉ₗ241 fzero (fsuc fzero) = refl
orth₆₉ₗ241 (fsuc fzero) fzero = refl
orth₆₉ₗ241 (fsuc fzero) (fsuc fzero) = refl

--   叶 242: 路径 (12, 12), 选格 [0, 1], 平面, 块 12; 证书: 轨道 15（flatten, 9）
orth₆₉ₗ242 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₆₉ₚ12 c k) ⊗ (ω₆₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₉ₗ242 fzero fzero = refl
orth₆₉ₗ242 fzero (fsuc fzero) = refl
orth₆₉ₗ242 (fsuc fzero) fzero = refl
orth₆₉ₗ242 (fsuc fzero) (fsuc fzero) = refl

-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）
tree₆₉ : BT 13 11 3 ω₆₉ (Pos 3) (Out 3) T₆₉ zero ε 13
tree₆₉ = node (s≤s (s≤s z≤n))
  (λ {
    fzero h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
      )
  ; (fsuc fzero) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc fzero)) h → (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ3 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc fzero))) h → (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ4 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ9 (λ { fzero → refl }) ≤-refl)
       , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ8 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) h → (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ11 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) h → (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ12 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) h → (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ13 (λ { fzero → refl }) ≤-refl)
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₆₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ27 (λ { fzero → refl }) ≤-refl)
       , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ26 (λ { fzero → refl }) ≤-refl)
       , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ25 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ24 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ23 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ22 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ20 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ18 (λ { fzero → refl }) ≤-refl)
       , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ17 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ15 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₆₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₆₉ₗ58 9 hyp₆₉ₚ9 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ56 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ55 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ54 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ53 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ52 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ51 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ50 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ47 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ46 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ45 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ43 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ42 (λ { fzero → refl }) ≤-refl)
       , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ41 (λ { fzero → refl }) ≤-refl)
       , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ40 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ38 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ37 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ33 (λ { fzero → refl }) ≤-refl)
       , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ32 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ31 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) h → leaf 2 1 A₆₉ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₆₉ₗ59 10 hyp₆₉ₚ10 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₆₉ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₆₉ₗ120 9 hyp₆₉ₚ11 ≤-refl
       , leaf 2 1 A₆₉ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₆₉ₗ119 10 hyp₆₉ₚ10 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₆₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₆₉ₗ118 9 hyp₆₉ₚ9 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ116 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ115 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ114 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ113 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ112 (λ { fzero → refl }) ≤-refl)
                , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ111 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ110 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ108 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ107 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ106 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ104 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ103 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ102 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ101 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ100 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ99 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ98 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ97 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ96 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ93 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ92 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ91 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ90 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ89 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ88 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ87 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ86 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ85 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ83 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ82 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ81 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ78 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ77 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ75 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ74 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ73 (λ { fzero → refl }) ≤-refl)
       , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ72 (λ { fzero → refl }) ≤-refl)
       , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ71 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ70 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ69 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ68 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ67 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ65 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ64 (λ { fzero → refl }) ≤-refl)
       , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ63 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ62 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₆₉ₚ12 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₆₉ₗ242 9 hyp₆₉ₚ12 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₆₉ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₆₉ₗ241 9 hyp₆₉ₚ11 ≤-refl
          , leaf 2 1 A₆₉ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₆₉ₗ240 10 hyp₆₉ₚ10 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₆₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₆₉ₗ239 9 hyp₆₉ₚ9 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ238 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ237 (λ { fzero → refl }) ≤-refl)
                , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ236 (λ { fzero → refl }) ≤-refl)
                , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ235 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ234 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ233 (λ { fzero → refl }) ≤-refl)
                   , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ232 (λ { fzero → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ231 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ230 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ229 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ228 (λ { fzero → refl }) ≤-refl)
                , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ227 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ226 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ225 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ224 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ223 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ222 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ221 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ220 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ219 (λ { fzero → refl }) ≤-refl)
                , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ218 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ217 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ216 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ215 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ214 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ213 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ212 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ211 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ210 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ209 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ208 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ207 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ206 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ205 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ204 (λ { fzero → refl }) ≤-refl)
                , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ203 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ202 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ201 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ200 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ199 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ198 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ197 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ196 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ195 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ194 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ193 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ192 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ191 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ190 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ189 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ188 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ186 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ185 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ184 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ183 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ182 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ181 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , leaf 2 1 A₆₉ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₆₉ₗ180 10 hyp₆₉ₚ10 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₆₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₆₉ₗ179 9 hyp₆₉ₚ9 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ178 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ177 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ176 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ175 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ174 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ173 (λ { fzero → refl }) ≤-refl)
                , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ172 (λ { fzero → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ171 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ170 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ169 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ168 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ167 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ166 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ165 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ164 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ163 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ162 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ161 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ160 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ159 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ158 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ157 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ156 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ155 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ154 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ153 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ152 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ151 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ150 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ149 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ148 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ147 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ146 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ145 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ144 (λ { fzero → refl }) ≤-refl)
             , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ143 (λ { fzero → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ142 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ141 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ140 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ139 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ138 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ137 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ136 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₆₉ₚ7 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ134 (λ { fzero → refl }) ≤-refl)
       , (lf₆₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ133 (λ { fzero → refl }) ≤-refl)
       , (lf₆₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ132 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ131 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ130 (λ { fzero → refl }) ≤-refl)
          , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ129 (λ { fzero → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ128 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ127 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ126 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , (lf₆₉ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ125 (λ { fzero → refl }) ≤-refl)
       , (lf₆₉ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₉ₗ124 (λ { fzero → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ122 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₆₉ₚ0 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₉ₗ121 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
         )
      )
  })

-- ★★ 轨道 69 上的张量至少 11 项
V₆₉-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₉) r → 11 ≤ r
V₆₉-bound r ρ = bt-sound ω₆₉ (Pos 3) (Out 3) T₆₉ fzero cov₆₉ tree₆₉ r (rank-ix B₆₉ ρ)
