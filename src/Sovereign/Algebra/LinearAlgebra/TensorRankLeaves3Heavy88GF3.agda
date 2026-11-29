{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy88GF3
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 88, 界 13）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: 133 片叶子（直线 0、平面 133）、192 个内部节点、13 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 0 个）;
--   树里有叶子只选路径的一部分（一般 mask）; mask 的格数分布 {1: 6, 2: 63, 3: 64}; 4 个块用共用的正交性表, 其余逐片写。
--   目标平面: 轨道 13（backtracking, 11）; 轨道 14（backtracking, 10）; 轨道 16（backtracking, 11）; 轨道 17（backtracking, 12）。
--   模块的组织: 133 片叶子, 不超过 1000, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V₈₈-bound 都在这里。
--   理由是编译的峰值内存: 叶子少的条目一个模块就够了, 峰值不大（读数见 PROVEN §三十九）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V₈₈-bound: 轨道 88 上的张量至少 13 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（2073 行）, 不打算手读; 要读的话从 V₈₈-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy88GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₃; V₁₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₆; V₁₆-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₇; V₁₇-bound)

--------------------------------------------------------------------------------
-- §1 轨道 88: 002010000; 020102100; 010200001, 界 13
--------------------------------------------------------------------------------

B₈₈ : Fin 3 → Mat₃
B₈₈ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₈₈ (fsuc fzero) i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₈₈ (fsuc (fsuc fzero)) i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

T₈₈ : Fin 3 → Pos 3 → Out 3 → Trit
T₈₈ = ix B₈₈

-- 十三条候选限制到 V 上的泛函
ω₈₈ : Fin 13 → Fin 3 → Trit
ω₈₈ fzero = vec₃ T₀ T₂ T₁
ω₈₈ (fsuc fzero) = vec₃ T₂ T₀ T₀
ω₈₈ (fsuc (fsuc fzero)) = vec₃ T₂ T₂ T₁
ω₈₈ (fsuc (fsuc (fsuc fzero))) = vec₃ T₂ T₁ T₂
ω₈₈ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₀ T₂ T₀
ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₀ T₁ T₁
ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₀ T₀ T₂
ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₂ T₂ T₀
ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₂ T₁ T₁
ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₂ T₀ T₂
ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₁ T₂ T₀
ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₁ T₁ T₁
ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₁ T₀ T₂

-- 覆盖表: 26 个非零向量各自与哪条候选成比例
go₈₈ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₈₈ i k))))
go₈₈ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₈₈ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₂ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₈₈ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₁ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₈₈ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₂ (ω₈₈ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₈₈ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₁ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₈₈ T₀ T₁ T₂ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₂ (ω₈₈ fzero) refl refl refl k))
go₈₈ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₁ (ω₈₈ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₈₈ T₀ T₂ T₁ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₁ (ω₈₈ fzero) refl refl refl k))
go₈₈ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₂ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₈₈ T₁ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₂ (ω₈₈ (fsuc fzero)) refl refl refl k))
go₈₈ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₂ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₈₈ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₁ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₈₈ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₂ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₈₈ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₁ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₈₈ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₂ (ω₈₈ (fsuc (fsuc fzero))) refl refl refl k))
go₈₈ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₁ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₈₈ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₂ (ω₈₈ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₈₈ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₂ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₈₈ T₂ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₁ (ω₈₈ (fsuc fzero)) refl refl refl k))
go₈₈ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₂ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₈₈ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₁ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₈₈ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₂ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₈₈ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₁ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₈₈ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₁ (ω₈₈ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₈₈ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₁ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₈₈ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₁ (ω₈₈ (fsuc (fsuc fzero))) refl refl refl k))
go₈₈ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₂ (ω₈₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))

cov₈₈ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₈₈ i k))))
cov₈₈ a (k , hk) = go₈₈ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- 平面块（13 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标
--   块 0: 目标轨道 14（backtracking, 界 10）, 见证 q_l = 100010001, q_t = 000000000, s_r = 200020102（无转置）
L₈₈ₚ0 : Mat₃
L₈₈ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₈₈ₚ0 : Mat₃
R₈₈ₚ0 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₈ₚ0 : Mat₃
L̂₈₈ₚ0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₈₈ₚ0 : Mat₃
R̂₈₈ₚ0 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₈₈ₚ0 : Fin 2 → Mat₃
C₈₈ₚ0 k = (mm₃ L₈₈ₚ0 (mm₃ (B₁₄ k) R₈₈ₚ0))
A₈₈ₚ0 : Fin 2 → Fin 3 → Trit
A₈₈ₚ0 fzero = vec₃ T₂ T₀ T₀
A₈₈ₚ0 (fsuc fzero) = vec₃ T₀ T₂ T₂
eqA₈₈ₚ0 : ∀ k i j → sumFin (λ l → (A₈₈ₚ0 k l) ⊗ (B₈₈ l i j)) ≡ (C₈₈ₚ0 k i j)
eqA₈₈ₚ0 fzero fzero fzero = refl
eqA₈₈ₚ0 fzero fzero (fsuc fzero) = refl
eqA₈₈ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ0 fzero (fsuc fzero) fzero = refl
eqA₈₈ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ0 (fsuc fzero) fzero fzero = refl
eqA₈₈ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₈ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₈ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ0 : ∀ k i j → (mm₃ (mm₃ L̂₈₈ₚ0 (C₈₈ₚ0 k)) R̂₈₈ₚ0) i j ≡ (B₁₄ k i j)
eqB₈₈ₚ0 fzero fzero fzero = refl
eqB₈₈ₚ0 fzero fzero (fsuc fzero) = refl
eqB₈₈ₚ0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ0 fzero (fsuc fzero) fzero = refl
eqB₈₈ₚ0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ0 (fsuc fzero) fzero fzero = refl
eqB₈₈ₚ0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₈ₚ0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₈ₚ0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₈₈ₚ0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈₈ₚ0 c k) ⊗ (T₈₈ k y z))) r → 10 ≤ r
hyp₈₈ₚ0 {r} ρ = V₁₄-bound r (transport-mat C₈₈ₚ0 L̂₈₈ₚ0 R̂₈₈ₚ0 B₁₄ eqB₈₈ₚ0 (to-basis C₈₈ₚ0 (leaf-coef B₈₈ A₈₈ₚ0 C₈₈ₚ0 eqA₈₈ₚ0 ρ)))

--   这一块的叶子用到的候选编号（升序）[0], 叶子 64 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₈₈ₚ0 : Fin 1 → Fin 13
Sel₈₈ₚ0 fzero = fzero
o₈₈ₚ0 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₈₈ₚ0 q ≡ i)) → sumFin (λ k → (A₈₈ₚ0 c k) ⊗ (ω₈₈ i k)) ≡ T₀
o₈₈ₚ0 fzero .(Sel₈₈ₚ0 fzero) (fzero , refl) = refl
o₈₈ₚ0 (fsuc fzero) .(Sel₈₈ₚ0 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₈₈ₚ0 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₈₈ₚ0 (s q)) → 13 ≤ m + 10 → BT 13 13 3 ω₈₈ (Pos 3) (Out 3) T₈₈ (suc j) p b
lf₈₈ₚ0 pos pos-inj s pick h =
  leaf′ A₈₈ₚ0 pos pos-inj (λ q → Sel₈₈ₚ0 (s q)) pick (λ c q → o₈₈ₚ0 c (Sel₈₈ₚ0 (s q)) (s q , refl)) 10 hyp₈₈ₚ0 h

--   块 1: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 100021010, q_t = 000000000, s_r = 201001020（无转置）
L₈₈ₚ1 : Mat₃
L₈₈ₚ1 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₈₈ₚ1 : Mat₃
R₈₈ₚ1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₈₈ₚ1 : Mat₃
L̂₈₈ₚ1 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₈₈ₚ1 : Mat₃
R̂₈₈ₚ1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₈₈ₚ1 : Fin 2 → Mat₃
C₈₈ₚ1 k = (mm₃ L₈₈ₚ1 (mm₃ (B₁₆ k) R₈₈ₚ1))
A₈₈ₚ1 : Fin 2 → Fin 3 → Trit
A₈₈ₚ1 fzero = vec₃ T₀ T₂ T₂
A₈₈ₚ1 (fsuc fzero) = vec₃ T₀ T₂ T₀
eqA₈₈ₚ1 : ∀ k i j → sumFin (λ l → (A₈₈ₚ1 k l) ⊗ (B₈₈ l i j)) ≡ (C₈₈ₚ1 k i j)
eqA₈₈ₚ1 fzero fzero fzero = refl
eqA₈₈ₚ1 fzero fzero (fsuc fzero) = refl
eqA₈₈ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ1 fzero (fsuc fzero) fzero = refl
eqA₈₈ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ1 (fsuc fzero) fzero fzero = refl
eqA₈₈ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₈ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₈ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ1 : ∀ k i j → (mm₃ (mm₃ L̂₈₈ₚ1 (C₈₈ₚ1 k)) R̂₈₈ₚ1) i j ≡ (B₁₆ k i j)
eqB₈₈ₚ1 fzero fzero fzero = refl
eqB₈₈ₚ1 fzero fzero (fsuc fzero) = refl
eqB₈₈ₚ1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ1 fzero (fsuc fzero) fzero = refl
eqB₈₈ₚ1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ1 (fsuc fzero) fzero fzero = refl
eqB₈₈ₚ1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₈ₚ1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₈ₚ1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₈₈ₚ1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈₈ₚ1 c k) ⊗ (T₈₈ k y z))) r → 11 ≤ r
hyp₈₈ₚ1 {r} ρ = V₁₆-bound r (transport-mat C₈₈ₚ1 L̂₈₈ₚ1 R̂₈₈ₚ1 B₁₆ eqB₈₈ₚ1 (to-basis C₈₈ₚ1 (leaf-coef B₈₈ A₈₈ₚ1 C₈₈ₚ1 eqA₈₈ₚ1 ρ)))

--   这一块的叶子用到的候选编号（升序）[1], 叶子 32 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₈₈ₚ1 : Fin 1 → Fin 13
Sel₈₈ₚ1 fzero = (fsuc fzero)
o₈₈ₚ1 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₈₈ₚ1 q ≡ i)) → sumFin (λ k → (A₈₈ₚ1 c k) ⊗ (ω₈₈ i k)) ≡ T₀
o₈₈ₚ1 fzero .(Sel₈₈ₚ1 fzero) (fzero , refl) = refl
o₈₈ₚ1 (fsuc fzero) .(Sel₈₈ₚ1 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₈₈ₚ1 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₈₈ₚ1 (s q)) → 13 ≤ m + 11 → BT 13 13 3 ω₈₈ (Pos 3) (Out 3) T₈₈ (suc j) p b
lf₈₈ₚ1 pos pos-inj s pick h =
  leaf′ A₈₈ₚ1 pos pos-inj (λ q → Sel₈₈ₚ1 (s q)) pick (λ c q → o₈₈ₚ1 c (Sel₈₈ₚ1 (s q)) (s q , refl)) 11 hyp₈₈ₚ1 h

--   块 2: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 110011010, q_t = 000000000, s_r = 211222020（无转置）
L₈₈ₚ2 : Mat₃
L₈₈ₚ2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₈₈ₚ2 : Mat₃
R₈₈ₚ2 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₈ₚ2 : Mat₃
L̂₈₈ₚ2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₈₈ₚ2 : Mat₃
R̂₈₈ₚ2 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₈₈ₚ2 : Fin 2 → Mat₃
C₈₈ₚ2 k = (mm₃ L₈₈ₚ2 (mm₃ (B₁₆ k) R₈₈ₚ2))
A₈₈ₚ2 : Fin 2 → Fin 3 → Trit
A₈₈ₚ2 fzero = vec₃ T₀ T₂ T₂
A₈₈ₚ2 (fsuc fzero) = vec₃ T₁ T₁ T₂
eqA₈₈ₚ2 : ∀ k i j → sumFin (λ l → (A₈₈ₚ2 k l) ⊗ (B₈₈ l i j)) ≡ (C₈₈ₚ2 k i j)
eqA₈₈ₚ2 fzero fzero fzero = refl
eqA₈₈ₚ2 fzero fzero (fsuc fzero) = refl
eqA₈₈ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ2 fzero (fsuc fzero) fzero = refl
eqA₈₈ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ2 (fsuc fzero) fzero fzero = refl
eqA₈₈ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₈ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₈ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ2 : ∀ k i j → (mm₃ (mm₃ L̂₈₈ₚ2 (C₈₈ₚ2 k)) R̂₈₈ₚ2) i j ≡ (B₁₆ k i j)
eqB₈₈ₚ2 fzero fzero fzero = refl
eqB₈₈ₚ2 fzero fzero (fsuc fzero) = refl
eqB₈₈ₚ2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ2 fzero (fsuc fzero) fzero = refl
eqB₈₈ₚ2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ2 (fsuc fzero) fzero fzero = refl
eqB₈₈ₚ2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₈ₚ2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₈ₚ2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₈₈ₚ2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈₈ₚ2 c k) ⊗ (T₈₈ k y z))) r → 11 ≤ r
hyp₈₈ₚ2 {r} ρ = V₁₆-bound r (transport-mat C₈₈ₚ2 L̂₈₈ₚ2 R̂₈₈ₚ2 B₁₆ eqB₈₈ₚ2 (to-basis C₈₈ₚ2 (leaf-coef B₈₈ A₈₈ₚ2 C₈₈ₚ2 eqA₈₈ₚ2 ρ)))

--   这一块的叶子用到的候选编号（升序）[2], 叶子 16 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₈₈ₚ2 : Fin 1 → Fin 13
Sel₈₈ₚ2 fzero = (fsuc (fsuc fzero))
o₈₈ₚ2 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₈₈ₚ2 q ≡ i)) → sumFin (λ k → (A₈₈ₚ2 c k) ⊗ (ω₈₈ i k)) ≡ T₀
o₈₈ₚ2 fzero .(Sel₈₈ₚ2 fzero) (fzero , refl) = refl
o₈₈ₚ2 (fsuc fzero) .(Sel₈₈ₚ2 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₈₈ₚ2 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₈₈ₚ2 (s q)) → 13 ≤ m + 11 → BT 13 13 3 ω₈₈ (Pos 3) (Out 3) T₈₈ (suc j) p b
lf₈₈ₚ2 pos pos-inj s pick h =
  leaf′ A₈₈ₚ2 pos pos-inj (λ q → Sel₈₈ₚ2 (s q)) pick (λ c q → o₈₈ₚ2 c (Sel₈₈ₚ2 (s q)) (s q , refl)) 11 hyp₈₈ₚ2 h

--   块 3: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 210011010, q_t = 000000000, s_r = 112121020（无转置）
L₈₈ₚ3 : Mat₃
L₈₈ₚ3 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₈₈ₚ3 : Mat₃
R₈₈ₚ3 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₈ₚ3 : Mat₃
L̂₈₈ₚ3 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₈₈ₚ3 : Mat₃
R̂₈₈ₚ3 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₈₈ₚ3 : Fin 2 → Mat₃
C₈₈ₚ3 k = (mm₃ L₈₈ₚ3 (mm₃ (B₁₆ k) R₈₈ₚ3))
A₈₈ₚ3 : Fin 2 → Fin 3 → Trit
A₈₈ₚ3 fzero = vec₃ T₀ T₁ T₁
A₈₈ₚ3 (fsuc fzero) = vec₃ T₁ T₂ T₁
eqA₈₈ₚ3 : ∀ k i j → sumFin (λ l → (A₈₈ₚ3 k l) ⊗ (B₈₈ l i j)) ≡ (C₈₈ₚ3 k i j)
eqA₈₈ₚ3 fzero fzero fzero = refl
eqA₈₈ₚ3 fzero fzero (fsuc fzero) = refl
eqA₈₈ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ3 fzero (fsuc fzero) fzero = refl
eqA₈₈ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ3 (fsuc fzero) fzero fzero = refl
eqA₈₈ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₈ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₈ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ3 : ∀ k i j → (mm₃ (mm₃ L̂₈₈ₚ3 (C₈₈ₚ3 k)) R̂₈₈ₚ3) i j ≡ (B₁₆ k i j)
eqB₈₈ₚ3 fzero fzero fzero = refl
eqB₈₈ₚ3 fzero fzero (fsuc fzero) = refl
eqB₈₈ₚ3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ3 fzero (fsuc fzero) fzero = refl
eqB₈₈ₚ3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ3 (fsuc fzero) fzero fzero = refl
eqB₈₈ₚ3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₈ₚ3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₈ₚ3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₈₈ₚ3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈₈ₚ3 c k) ⊗ (T₈₈ k y z))) r → 11 ≤ r
hyp₈₈ₚ3 {r} ρ = V₁₆-bound r (transport-mat C₈₈ₚ3 L̂₈₈ₚ3 R̂₈₈ₚ3 B₁₆ eqB₈₈ₚ3 (to-basis C₈₈ₚ3 (leaf-coef B₈₈ A₈₈ₚ3 C₈₈ₚ3 eqA₈₈ₚ3 ρ)))

--   这一块的叶子用到的候选编号（升序）[3], 叶子 8 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」
Sel₈₈ₚ3 : Fin 1 → Fin 13
Sel₈₈ₚ3 fzero = (fsuc (fsuc (fsuc fzero)))
o₈₈ₚ3 : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin 1) (λ q → Sel₈₈ₚ3 q ≡ i)) → sumFin (λ k → (A₈₈ₚ3 c k) ⊗ (ω₈₈ i k)) ≡ T₀
o₈₈ₚ3 fzero .(Sel₈₈ₚ3 fzero) (fzero , refl) = refl
o₈₈ₚ3 (fsuc fzero) .(Sel₈₈ₚ3 fzero) (fzero , refl) = refl

-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定
lf₈₈ₚ3 : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →
  (s : Fin m → Fin 1) → (∀ q → path-nth p (pos q) ≡ Sel₈₈ₚ3 (s q)) → 13 ≤ m + 11 → BT 13 13 3 ω₈₈ (Pos 3) (Out 3) T₈₈ (suc j) p b
lf₈₈ₚ3 pos pos-inj s pick h =
  leaf′ A₈₈ₚ3 pos pos-inj (λ q → Sel₈₈ₚ3 (s q)) pick (λ c q → o₈₈ₚ3 c (Sel₈₈ₚ3 (s q)) (s q , refl)) 11 hyp₈₈ₚ3 h

--   块 4: 目标轨道 13（backtracking, 界 11）, 见证 q_l = 002100010, q_t = 000000000, s_r = 100020002（无转置）
L₈₈ₚ4 : Mat₃
L₈₈ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₈₈ₚ4 : Mat₃
R₈₈ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₈ₚ4 : Mat₃
L̂₈₈ₚ4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₈₈ₚ4 : Mat₃
R̂₈₈ₚ4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₈₈ₚ4 : Fin 2 → Mat₃
C₈₈ₚ4 k = (mm₃ L₈₈ₚ4 (mm₃ (B₁₃ k) R₈₈ₚ4))
A₈₈ₚ4 : Fin 2 → Fin 3 → Trit
A₈₈ₚ4 fzero = vec₃ T₀ T₀ T₂
A₈₈ₚ4 (fsuc fzero) = vec₃ T₂ T₀ T₀
eqA₈₈ₚ4 : ∀ k i j → sumFin (λ l → (A₈₈ₚ4 k l) ⊗ (B₈₈ l i j)) ≡ (C₈₈ₚ4 k i j)
eqA₈₈ₚ4 fzero fzero fzero = refl
eqA₈₈ₚ4 fzero fzero (fsuc fzero) = refl
eqA₈₈ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ4 fzero (fsuc fzero) fzero = refl
eqA₈₈ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ4 (fsuc fzero) fzero fzero = refl
eqA₈₈ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₈ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₈ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ4 : ∀ k i j → (mm₃ (mm₃ L̂₈₈ₚ4 (C₈₈ₚ4 k)) R̂₈₈ₚ4) i j ≡ (B₁₃ k i j)
eqB₈₈ₚ4 fzero fzero fzero = refl
eqB₈₈ₚ4 fzero fzero (fsuc fzero) = refl
eqB₈₈ₚ4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ4 fzero (fsuc fzero) fzero = refl
eqB₈₈ₚ4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ4 (fsuc fzero) fzero fzero = refl
eqB₈₈ₚ4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₈ₚ4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₈ₚ4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₈₈ₚ4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈₈ₚ4 c k) ⊗ (T₈₈ k y z))) r → 11 ≤ r
hyp₈₈ₚ4 {r} ρ = V₁₃-bound r (transport-mat C₈₈ₚ4 L̂₈₈ₚ4 R̂₈₈ₚ4 B₁₃ eqB₈₈ₚ4 (to-basis C₈₈ₚ4 (leaf-coef B₈₈ A₈₈ₚ4 C₈₈ₚ4 eqA₈₈ₚ4 ρ)))


--   块 5: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 021010100, q_t = 000000000, s_r = 101010200（无转置）
L₈₈ₚ5 : Mat₃
L₈₈ₚ5 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₈₈ₚ5 : Mat₃
R₈₈ₚ5 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₈ₚ5 : Mat₃
L̂₈₈ₚ5 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₈₈ₚ5 : Mat₃
R̂₈₈ₚ5 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₈₈ₚ5 : Fin 2 → Mat₃
C₈₈ₚ5 k = (mm₃ L₈₈ₚ5 (mm₃ (B₁₆ k) R₈₈ₚ5))
A₈₈ₚ5 : Fin 2 → Fin 3 → Trit
A₈₈ₚ5 fzero = vec₃ T₂ T₀ T₀
A₈₈ₚ5 (fsuc fzero) = vec₃ T₀ T₁ T₂
eqA₈₈ₚ5 : ∀ k i j → sumFin (λ l → (A₈₈ₚ5 k l) ⊗ (B₈₈ l i j)) ≡ (C₈₈ₚ5 k i j)
eqA₈₈ₚ5 fzero fzero fzero = refl
eqA₈₈ₚ5 fzero fzero (fsuc fzero) = refl
eqA₈₈ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ5 fzero (fsuc fzero) fzero = refl
eqA₈₈ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ5 (fsuc fzero) fzero fzero = refl
eqA₈₈ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₈ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₈ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ5 : ∀ k i j → (mm₃ (mm₃ L̂₈₈ₚ5 (C₈₈ₚ5 k)) R̂₈₈ₚ5) i j ≡ (B₁₆ k i j)
eqB₈₈ₚ5 fzero fzero fzero = refl
eqB₈₈ₚ5 fzero fzero (fsuc fzero) = refl
eqB₈₈ₚ5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ5 fzero (fsuc fzero) fzero = refl
eqB₈₈ₚ5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ5 (fsuc fzero) fzero fzero = refl
eqB₈₈ₚ5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₈ₚ5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₈ₚ5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₈₈ₚ5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈₈ₚ5 c k) ⊗ (T₈₈ k y z))) r → 11 ≤ r
hyp₈₈ₚ5 {r} ρ = V₁₆-bound r (transport-mat C₈₈ₚ5 L̂₈₈ₚ5 R̂₈₈ₚ5 B₁₆ eqB₈₈ₚ5 (to-basis C₈₈ₚ5 (leaf-coef B₈₈ A₈₈ₚ5 C₈₈ₚ5 eqA₈₈ₚ5 ρ)))


--   块 6: 目标轨道 16（backtracking, 界 11）, 见证 q_l = 011010100, q_t = 000000000, s_r = 002020200（无转置）
L₈₈ₚ6 : Mat₃
L₈₈ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₈₈ₚ6 : Mat₃
R₈₈ₚ6 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₈₈ₚ6 : Mat₃
L̂₈₈ₚ6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₈₈ₚ6 : Mat₃
R̂₈₈ₚ6 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₈₈ₚ6 : Fin 2 → Mat₃
C₈₈ₚ6 k = (mm₃ L₈₈ₚ6 (mm₃ (B₁₆ k) R₈₈ₚ6))
A₈₈ₚ6 : Fin 2 → Fin 3 → Trit
A₈₈ₚ6 fzero = vec₃ T₁ T₀ T₀
A₈₈ₚ6 (fsuc fzero) = vec₃ T₀ T₁ T₀
eqA₈₈ₚ6 : ∀ k i j → sumFin (λ l → (A₈₈ₚ6 k l) ⊗ (B₈₈ l i j)) ≡ (C₈₈ₚ6 k i j)
eqA₈₈ₚ6 fzero fzero fzero = refl
eqA₈₈ₚ6 fzero fzero (fsuc fzero) = refl
eqA₈₈ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ6 fzero (fsuc fzero) fzero = refl
eqA₈₈ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ6 (fsuc fzero) fzero fzero = refl
eqA₈₈ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₈ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₈ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ6 : ∀ k i j → (mm₃ (mm₃ L̂₈₈ₚ6 (C₈₈ₚ6 k)) R̂₈₈ₚ6) i j ≡ (B₁₆ k i j)
eqB₈₈ₚ6 fzero fzero fzero = refl
eqB₈₈ₚ6 fzero fzero (fsuc fzero) = refl
eqB₈₈ₚ6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ6 fzero (fsuc fzero) fzero = refl
eqB₈₈ₚ6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ6 (fsuc fzero) fzero fzero = refl
eqB₈₈ₚ6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₈ₚ6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₈ₚ6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₈₈ₚ6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈₈ₚ6 c k) ⊗ (T₈₈ k y z))) r → 11 ≤ r
hyp₈₈ₚ6 {r} ρ = V₁₆-bound r (transport-mat C₈₈ₚ6 L̂₈₈ₚ6 R̂₈₈ₚ6 B₁₆ eqB₈₈ₚ6 (to-basis C₈₈ₚ6 (leaf-coef B₈₈ A₈₈ₚ6 C₈₈ₚ6 eqA₈₈ₚ6 ρ)))


--   块 7: 目标轨道 17（backtracking, 界 12）, 见证 q_l = 221001100, q_t = 000000000, s_r = 012122222（无转置）
L₈₈ₚ7 : Mat₃
L₈₈ₚ7 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₈₈ₚ7 : Mat₃
R₈₈ₚ7 i j = ((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₈ₚ7 : Mat₃
L̂₈₈ₚ7 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₈₈ₚ7 : Mat₃
R̂₈₈ₚ7 i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₈₈ₚ7 : Fin 2 → Mat₃
C₈₈ₚ7 k = (mm₃ L₈₈ₚ7 (mm₃ (B₁₇ k) R₈₈ₚ7))
A₈₈ₚ7 : Fin 2 → Fin 3 → Trit
A₈₈ₚ7 fzero = vec₃ T₁ T₂ T₂
A₈₈ₚ7 (fsuc fzero) = vec₃ T₂ T₁ T₂
eqA₈₈ₚ7 : ∀ k i j → sumFin (λ l → (A₈₈ₚ7 k l) ⊗ (B₈₈ l i j)) ≡ (C₈₈ₚ7 k i j)
eqA₈₈ₚ7 fzero fzero fzero = refl
eqA₈₈ₚ7 fzero fzero (fsuc fzero) = refl
eqA₈₈ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ7 fzero (fsuc fzero) fzero = refl
eqA₈₈ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ7 (fsuc fzero) fzero fzero = refl
eqA₈₈ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₈ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₈ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ7 : ∀ k i j → (mm₃ (mm₃ L̂₈₈ₚ7 (C₈₈ₚ7 k)) R̂₈₈ₚ7) i j ≡ (B₁₇ k i j)
eqB₈₈ₚ7 fzero fzero fzero = refl
eqB₈₈ₚ7 fzero fzero (fsuc fzero) = refl
eqB₈₈ₚ7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ7 fzero (fsuc fzero) fzero = refl
eqB₈₈ₚ7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ7 (fsuc fzero) fzero fzero = refl
eqB₈₈ₚ7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₈ₚ7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₈ₚ7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₈₈ₚ7 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈₈ₚ7 c k) ⊗ (T₈₈ k y z))) r → 12 ≤ r
hyp₈₈ₚ7 {r} ρ = V₁₇-bound r (transport-mat C₈₈ₚ7 L̂₈₈ₚ7 R̂₈₈ₚ7 B₁₇ eqB₈₈ₚ7 (to-basis C₈₈ₚ7 (leaf-coef B₈₈ A₈₈ₚ7 C₈₈ₚ7 eqA₈₈ₚ7 ρ)))


--   块 8: 目标轨道 17（backtracking, 界 12）, 见证 q_l = 011001100, q_t = 000000000, s_r = 221100022（无转置）
L₈₈ₚ8 : Mat₃
L₈₈ₚ8 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₈₈ₚ8 : Mat₃
R₈₈ₚ8 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₈ₚ8 : Mat₃
L̂₈₈ₚ8 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₈₈ₚ8 : Mat₃
R̂₈₈ₚ8 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₈₈ₚ8 : Fin 2 → Mat₃
C₈₈ₚ8 k = (mm₃ L₈₈ₚ8 (mm₃ (B₁₇ k) R₈₈ₚ8))
A₈₈ₚ8 : Fin 2 → Fin 3 → Trit
A₈₈ₚ8 fzero = vec₃ T₁ T₀ T₁
A₈₈ₚ8 (fsuc fzero) = vec₃ T₂ T₂ T₀
eqA₈₈ₚ8 : ∀ k i j → sumFin (λ l → (A₈₈ₚ8 k l) ⊗ (B₈₈ l i j)) ≡ (C₈₈ₚ8 k i j)
eqA₈₈ₚ8 fzero fzero fzero = refl
eqA₈₈ₚ8 fzero fzero (fsuc fzero) = refl
eqA₈₈ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ8 fzero (fsuc fzero) fzero = refl
eqA₈₈ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ8 (fsuc fzero) fzero fzero = refl
eqA₈₈ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₈ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₈ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ8 : ∀ k i j → (mm₃ (mm₃ L̂₈₈ₚ8 (C₈₈ₚ8 k)) R̂₈₈ₚ8) i j ≡ (B₁₇ k i j)
eqB₈₈ₚ8 fzero fzero fzero = refl
eqB₈₈ₚ8 fzero fzero (fsuc fzero) = refl
eqB₈₈ₚ8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ8 fzero (fsuc fzero) fzero = refl
eqB₈₈ₚ8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ8 (fsuc fzero) fzero fzero = refl
eqB₈₈ₚ8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₈ₚ8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₈ₚ8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₈₈ₚ8 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈₈ₚ8 c k) ⊗ (T₈₈ k y z))) r → 12 ≤ r
hyp₈₈ₚ8 {r} ρ = V₁₇-bound r (transport-mat C₈₈ₚ8 L̂₈₈ₚ8 R̂₈₈ₚ8 B₁₇ eqB₈₈ₚ8 (to-basis C₈₈ₚ8 (leaf-coef B₈₈ A₈₈ₚ8 C₈₈ₚ8 eqA₈₈ₚ8 ρ)))


--   块 9: 目标轨道 17（backtracking, 界 12）, 见证 q_l = 121010100, q_t = 000000000, s_r = 010001112（无转置）
L₈₈ₚ9 : Mat₃
L₈₈ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₈₈ₚ9 : Mat₃
R₈₈ₚ9 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₈₈ₚ9 : Mat₃
L̂₈₈ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₈₈ₚ9 : Mat₃
R̂₈₈ₚ9 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₈₈ₚ9 : Fin 2 → Mat₃
C₈₈ₚ9 k = (mm₃ L₈₈ₚ9 (mm₃ (B₁₇ k) R₈₈ₚ9))
A₈₈ₚ9 : Fin 2 → Fin 3 → Trit
A₈₈ₚ9 fzero = vec₃ T₁ T₁ T₂
A₈₈ₚ9 (fsuc fzero) = vec₃ T₁ T₂ T₂
eqA₈₈ₚ9 : ∀ k i j → sumFin (λ l → (A₈₈ₚ9 k l) ⊗ (B₈₈ l i j)) ≡ (C₈₈ₚ9 k i j)
eqA₈₈ₚ9 fzero fzero fzero = refl
eqA₈₈ₚ9 fzero fzero (fsuc fzero) = refl
eqA₈₈ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ9 fzero (fsuc fzero) fzero = refl
eqA₈₈ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ9 (fsuc fzero) fzero fzero = refl
eqA₈₈ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₈ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₈ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ9 : ∀ k i j → (mm₃ (mm₃ L̂₈₈ₚ9 (C₈₈ₚ9 k)) R̂₈₈ₚ9) i j ≡ (B₁₇ k i j)
eqB₈₈ₚ9 fzero fzero fzero = refl
eqB₈₈ₚ9 fzero fzero (fsuc fzero) = refl
eqB₈₈ₚ9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ9 fzero (fsuc fzero) fzero = refl
eqB₈₈ₚ9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ9 (fsuc fzero) fzero fzero = refl
eqB₈₈ₚ9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₈ₚ9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₈ₚ9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₈₈ₚ9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈₈ₚ9 c k) ⊗ (T₈₈ k y z))) r → 12 ≤ r
hyp₈₈ₚ9 {r} ρ = V₁₇-bound r (transport-mat C₈₈ₚ9 L̂₈₈ₚ9 R̂₈₈ₚ9 B₁₇ eqB₈₈ₚ9 (to-basis C₈₈ₚ9 (leaf-coef B₈₈ A₈₈ₚ9 C₈₈ₚ9 eqA₈₈ₚ9 ρ)))


--   块 10: 目标轨道 17（backtracking, 界 12）, 见证 q_l = 212002100, q_t = 000000000, s_r = 022112212（无转置）
L₈₈ₚ10 : Mat₃
L₈₈ₚ10 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₈₈ₚ10 : Mat₃
R₈₈ₚ10 i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₈ₚ10 : Mat₃
L̂₈₈ₚ10 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₈₈ₚ10 : Mat₃
R̂₈₈ₚ10 i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₈₈ₚ10 : Fin 2 → Mat₃
C₈₈ₚ10 k = (mm₃ L₈₈ₚ10 (mm₃ (B₁₇ k) R₈₈ₚ10))
A₈₈ₚ10 : Fin 2 → Fin 3 → Trit
A₈₈ₚ10 fzero = vec₃ T₁ T₁ T₁
A₈₈ₚ10 (fsuc fzero) = vec₃ T₂ T₂ T₁
eqA₈₈ₚ10 : ∀ k i j → sumFin (λ l → (A₈₈ₚ10 k l) ⊗ (B₈₈ l i j)) ≡ (C₈₈ₚ10 k i j)
eqA₈₈ₚ10 fzero fzero fzero = refl
eqA₈₈ₚ10 fzero fzero (fsuc fzero) = refl
eqA₈₈ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ10 fzero (fsuc fzero) fzero = refl
eqA₈₈ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ10 (fsuc fzero) fzero fzero = refl
eqA₈₈ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₈ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₈ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ10 : ∀ k i j → (mm₃ (mm₃ L̂₈₈ₚ10 (C₈₈ₚ10 k)) R̂₈₈ₚ10) i j ≡ (B₁₇ k i j)
eqB₈₈ₚ10 fzero fzero fzero = refl
eqB₈₈ₚ10 fzero fzero (fsuc fzero) = refl
eqB₈₈ₚ10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ10 fzero (fsuc fzero) fzero = refl
eqB₈₈ₚ10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ10 (fsuc fzero) fzero fzero = refl
eqB₈₈ₚ10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₈ₚ10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₈ₚ10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₈₈ₚ10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈₈ₚ10 c k) ⊗ (T₈₈ k y z))) r → 12 ≤ r
hyp₈₈ₚ10 {r} ρ = V₁₇-bound r (transport-mat C₈₈ₚ10 L̂₈₈ₚ10 R̂₈₈ₚ10 B₁₇ eqB₈₈ₚ10 (to-basis C₈₈ₚ10 (leaf-coef B₈₈ A₈₈ₚ10 C₈₈ₚ10 eqA₈₈ₚ10 ρ)))


--   块 11: 目标轨道 17（backtracking, 界 12）, 见证 q_l = 022002100, q_t = 000000000, s_r = 211100012（无转置）
L₈₈ₚ11 : Mat₃
L₈₈ₚ11 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₈₈ₚ11 : Mat₃
R₈₈ₚ11 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₈ₚ11 : Mat₃
L̂₈₈ₚ11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₈₈ₚ11 : Mat₃
R̂₈₈ₚ11 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₈₈ₚ11 : Fin 2 → Mat₃
C₈₈ₚ11 k = (mm₃ L₈₈ₚ11 (mm₃ (B₁₇ k) R₈₈ₚ11))
A₈₈ₚ11 : Fin 2 → Fin 3 → Trit
A₈₈ₚ11 fzero = vec₃ T₁ T₀ T₂
A₈₈ₚ11 (fsuc fzero) = vec₃ T₂ T₁ T₀
eqA₈₈ₚ11 : ∀ k i j → sumFin (λ l → (A₈₈ₚ11 k l) ⊗ (B₈₈ l i j)) ≡ (C₈₈ₚ11 k i j)
eqA₈₈ₚ11 fzero fzero fzero = refl
eqA₈₈ₚ11 fzero fzero (fsuc fzero) = refl
eqA₈₈ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ11 fzero (fsuc fzero) fzero = refl
eqA₈₈ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ11 (fsuc fzero) fzero fzero = refl
eqA₈₈ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₈ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₈ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ11 : ∀ k i j → (mm₃ (mm₃ L̂₈₈ₚ11 (C₈₈ₚ11 k)) R̂₈₈ₚ11) i j ≡ (B₁₇ k i j)
eqB₈₈ₚ11 fzero fzero fzero = refl
eqB₈₈ₚ11 fzero fzero (fsuc fzero) = refl
eqB₈₈ₚ11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ11 fzero (fsuc fzero) fzero = refl
eqB₈₈ₚ11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ11 (fsuc fzero) fzero fzero = refl
eqB₈₈ₚ11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₈ₚ11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₈ₚ11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₈₈ₚ11 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈₈ₚ11 c k) ⊗ (T₈₈ k y z))) r → 12 ≤ r
hyp₈₈ₚ11 {r} ρ = V₁₇-bound r (transport-mat C₈₈ₚ11 L̂₈₈ₚ11 R̂₈₈ₚ11 B₁₇ eqB₈₈ₚ11 (to-basis C₈₈ₚ11 (leaf-coef B₈₈ A₈₈ₚ11 C₈₈ₚ11 eqA₈₈ₚ11 ρ)))


--   块 12: 目标轨道 17（backtracking, 界 12）, 见证 q_l = 112020100, q_t = 000000000, s_r = 020001122（无转置）
L₈₈ₚ12 : Mat₃
L₈₈ₚ12 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₈₈ₚ12 : Mat₃
R₈₈ₚ12 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₈₈ₚ12 : Mat₃
L̂₈₈ₚ12 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₈₈ₚ12 : Mat₃
R̂₈₈ₚ12 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₈₈ₚ12 : Fin 2 → Mat₃
C₈₈ₚ12 k = (mm₃ L₈₈ₚ12 (mm₃ (B₁₇ k) R₈₈ₚ12))
A₈₈ₚ12 : Fin 2 → Fin 3 → Trit
A₈₈ₚ12 fzero = vec₃ T₁ T₂ T₁
A₈₈ₚ12 (fsuc fzero) = vec₃ T₁ T₁ T₁
eqA₈₈ₚ12 : ∀ k i j → sumFin (λ l → (A₈₈ₚ12 k l) ⊗ (B₈₈ l i j)) ≡ (C₈₈ₚ12 k i j)
eqA₈₈ₚ12 fzero fzero fzero = refl
eqA₈₈ₚ12 fzero fzero (fsuc fzero) = refl
eqA₈₈ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ12 fzero (fsuc fzero) fzero = refl
eqA₈₈ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ12 (fsuc fzero) fzero fzero = refl
eqA₈₈ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₈ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₈ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₈ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₈ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₈ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₈ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ12 : ∀ k i j → (mm₃ (mm₃ L̂₈₈ₚ12 (C₈₈ₚ12 k)) R̂₈₈ₚ12) i j ≡ (B₁₇ k i j)
eqB₈₈ₚ12 fzero fzero fzero = refl
eqB₈₈ₚ12 fzero fzero (fsuc fzero) = refl
eqB₈₈ₚ12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ12 fzero (fsuc fzero) fzero = refl
eqB₈₈ₚ12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ12 (fsuc fzero) fzero fzero = refl
eqB₈₈ₚ12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₈ₚ12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₈ₚ12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₈ₚ12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₈ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₈ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₈ₚ12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₈₈ₚ12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈₈ₚ12 c k) ⊗ (T₈₈ k y z))) r → 12 ≤ r
hyp₈₈ₚ12 {r} ρ = V₁₇-bound r (transport-mat C₈₈ₚ12 L̂₈₈ₚ12 R̂₈₈ₚ12 B₁₇ eqB₈₈ₚ12 (to-basis C₈₈ₚ12 (leaf-coef B₈₈ A₈₈ₚ12 C₈₈ₚ12 eqA₈₈ₚ12 ρ)))


-- 叶子（133 片: 直线 0、平面 133）: 路径、mask 选中的格（证书从最早的一格数起; 内核的 path-nth 从最新数起, 所以格取 n−1−格）
--   叶 0: 路径 (0, 0, 0), 选格 [0, 1, 2], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ0 : Fin 3 → Fin 1
s₈₈ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1: 路径 (1, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ1 : Fin 3 → Fin 1
s₈₈ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2: 路径 (1, 1), 选格 [0, 1], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ2 : Fin 2 → Fin 1
s₈₈ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 3: 路径 (2, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ3 : Fin 3 → Fin 1
s₈₈ₗ3 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 4: 路径 (2, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ4 : Fin 3 → Fin 1
s₈₈ₗ4 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 5: 路径 (2, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ5 : Fin 2 → Fin 1
s₈₈ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 6: 路径 (2, 2), 选格 [0, 1], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ6 : Fin 2 → Fin 1
s₈₈ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 7: 路径 (3, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ7 : Fin 3 → Fin 1
s₈₈ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 8: 路径 (3, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ8 : Fin 3 → Fin 1
s₈₈ₗ8 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 9: 路径 (3, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ9 : Fin 2 → Fin 1
s₈₈ₗ9 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 10: 路径 (3, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ10 : Fin 3 → Fin 1
s₈₈ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 11: 路径 (3, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ11 : Fin 3 → Fin 1
s₈₈ₗ11 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 12: 路径 (3, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ12 : Fin 2 → Fin 1
s₈₈ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 13: 路径 (3, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ13 : Fin 2 → Fin 1
s₈₈ₗ13 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 14: 路径 (3, 3), 选格 [0, 1], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ14 : Fin 2 → Fin 1
s₈₈ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 15: 路径 (4, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ15 : Fin 3 → Fin 1
s₈₈ₗ15 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 16: 路径 (4, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ16 : Fin 3 → Fin 1
s₈₈ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 17: 路径 (4, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ17 : Fin 2 → Fin 1
s₈₈ₗ17 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 18: 路径 (4, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ18 : Fin 3 → Fin 1
s₈₈ₗ18 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 19: 路径 (4, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ19 : Fin 3 → Fin 1
s₈₈ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 20: 路径 (4, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ20 : Fin 2 → Fin 1
s₈₈ₗ20 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 21: 路径 (4, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ21 : Fin 2 → Fin 1
s₈₈ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 22: 路径 (4, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ22 : Fin 3 → Fin 1
s₈₈ₗ22 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 23: 路径 (4, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ23 : Fin 3 → Fin 1
s₈₈ₗ23 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 24: 路径 (4, 3, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ24 : Fin 2 → Fin 1
s₈₈ₗ24 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 25: 路径 (4, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ25 : Fin 3 → Fin 1
s₈₈ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 26: 路径 (4, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ26 : Fin 3 → Fin 1
s₈₈ₗ26 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 27: 路径 (4, 3, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ27 : Fin 2 → Fin 1
s₈₈ₗ27 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 28: 路径 (4, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ28 : Fin 2 → Fin 1
s₈₈ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 29: 路径 (4, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ29 : Fin 2 → Fin 1
s₈₈ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 30: 路径 (4, 4), 选格 [0, 1], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
orth₈₈ₗ30 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₈₈ₚ4 c k) ⊗ (ω₈₈ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₈₈ₗ30 fzero fzero = refl
orth₈₈ₗ30 fzero (fsuc fzero) = refl
orth₈₈ₗ30 (fsuc fzero) fzero = refl
orth₈₈ₗ30 (fsuc fzero) (fsuc fzero) = refl

--   叶 31: 路径 (5, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ31 : Fin 3 → Fin 1
s₈₈ₗ31 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 32: 路径 (5, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ32 : Fin 3 → Fin 1
s₈₈ₗ32 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 33: 路径 (5, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ33 : Fin 2 → Fin 1
s₈₈ₗ33 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 34: 路径 (5, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ34 : Fin 3 → Fin 1
s₈₈ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 35: 路径 (5, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ35 : Fin 3 → Fin 1
s₈₈ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 36: 路径 (5, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ36 : Fin 2 → Fin 1
s₈₈ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 37: 路径 (5, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ37 : Fin 2 → Fin 1
s₈₈ₗ37 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 38: 路径 (5, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ38 : Fin 3 → Fin 1
s₈₈ₗ38 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 39: 路径 (5, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ39 : Fin 3 → Fin 1
s₈₈ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 40: 路径 (5, 3, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ40 : Fin 2 → Fin 1
s₈₈ₗ40 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 41: 路径 (5, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ41 : Fin 3 → Fin 1
s₈₈ₗ41 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 42: 路径 (5, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ42 : Fin 3 → Fin 1
s₈₈ₗ42 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 43: 路径 (5, 3, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ43 : Fin 2 → Fin 1
s₈₈ₗ43 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 44: 路径 (5, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ44 : Fin 2 → Fin 1
s₈₈ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 45: 路径 (5, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ45 : Fin 2 → Fin 1
s₈₈ₗ45 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 46: 路径 (5, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ46 : Fin 3 → Fin 1
s₈₈ₗ46 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 47: 路径 (5, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ47 : Fin 3 → Fin 1
s₈₈ₗ47 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 48: 路径 (5, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ48 : Fin 2 → Fin 1
s₈₈ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 49: 路径 (5, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ49 : Fin 3 → Fin 1
s₈₈ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 50: 路径 (5, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ50 : Fin 3 → Fin 1
s₈₈ₗ50 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 51: 路径 (5, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ51 : Fin 2 → Fin 1
s₈₈ₗ51 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 52: 路径 (5, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ52 : Fin 2 → Fin 1
s₈₈ₗ52 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 53: 路径 (5, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ53 : Fin 3 → Fin 1
s₈₈ₗ53 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 54: 路径 (5, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ54 : Fin 3 → Fin 1
s₈₈ₗ54 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 55: 路径 (5, 4, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ55 : Fin 2 → Fin 1
s₈₈ₗ55 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 56: 路径 (5, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ56 : Fin 3 → Fin 1
s₈₈ₗ56 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 57: 路径 (5, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ57 : Fin 3 → Fin 1
s₈₈ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 58: 路径 (5, 4, 3, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ58 : Fin 2 → Fin 1
s₈₈ₗ58 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 59: 路径 (5, 4, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ59 : Fin 2 → Fin 1
s₈₈ₗ59 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 60: 路径 (5, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ60 : Fin 2 → Fin 1
s₈₈ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 61: 路径 (5, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
orth₈₈ₗ61 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₈₈ₚ4 c k) ⊗ (ω₈₈ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₈₈ₗ61 fzero fzero = refl
orth₈₈ₗ61 fzero (fsuc fzero) = refl
orth₈₈ₗ61 (fsuc fzero) fzero = refl
orth₈₈ₗ61 (fsuc fzero) (fsuc fzero) = refl

--   叶 62: 路径 (5, 5), 选格 [0, 1], 平面, 块 5; 证书: 轨道 16（backtracking, 11）
orth₈₈ₗ62 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₈₈ₚ5 c k) ⊗ (ω₈₈ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₈₈ₗ62 fzero fzero = refl
orth₈₈ₗ62 fzero (fsuc fzero) = refl
orth₈₈ₗ62 (fsuc fzero) fzero = refl
orth₈₈ₗ62 (fsuc fzero) (fsuc fzero) = refl

--   叶 63: 路径 (6, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ63 : Fin 3 → Fin 1
s₈₈ₗ63 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 64: 路径 (6, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ64 : Fin 3 → Fin 1
s₈₈ₗ64 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 65: 路径 (6, 1, 1), 选格 [1, 2], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ65 : Fin 2 → Fin 1
s₈₈ₗ65 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 66: 路径 (6, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ66 : Fin 3 → Fin 1
s₈₈ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 67: 路径 (6, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ67 : Fin 3 → Fin 1
s₈₈ₗ67 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 68: 路径 (6, 2, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ68 : Fin 2 → Fin 1
s₈₈ₗ68 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 69: 路径 (6, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ69 : Fin 2 → Fin 1
s₈₈ₗ69 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 70: 路径 (6, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ70 : Fin 3 → Fin 1
s₈₈ₗ70 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 71: 路径 (6, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ71 : Fin 3 → Fin 1
s₈₈ₗ71 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 72: 路径 (6, 3, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ72 : Fin 2 → Fin 1
s₈₈ₗ72 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 73: 路径 (6, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ73 : Fin 3 → Fin 1
s₈₈ₗ73 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 74: 路径 (6, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ74 : Fin 3 → Fin 1
s₈₈ₗ74 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 75: 路径 (6, 3, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ75 : Fin 2 → Fin 1
s₈₈ₗ75 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 76: 路径 (6, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ76 : Fin 2 → Fin 1
s₈₈ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 77: 路径 (6, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ77 : Fin 2 → Fin 1
s₈₈ₗ77 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 78: 路径 (6, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ78 : Fin 3 → Fin 1
s₈₈ₗ78 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 79: 路径 (6, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ79 : Fin 3 → Fin 1
s₈₈ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 80: 路径 (6, 4, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ80 : Fin 2 → Fin 1
s₈₈ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 81: 路径 (6, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ81 : Fin 3 → Fin 1
s₈₈ₗ81 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 82: 路径 (6, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ82 : Fin 3 → Fin 1
s₈₈ₗ82 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 83: 路径 (6, 4, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ83 : Fin 2 → Fin 1
s₈₈ₗ83 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 84: 路径 (6, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ84 : Fin 2 → Fin 1
s₈₈ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 85: 路径 (6, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ85 : Fin 3 → Fin 1
s₈₈ₗ85 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 86: 路径 (6, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ86 : Fin 3 → Fin 1
s₈₈ₗ86 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 87: 路径 (6, 4, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ87 : Fin 2 → Fin 1
s₈₈ₗ87 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 88: 路径 (6, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ88 : Fin 3 → Fin 1
s₈₈ₗ88 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 89: 路径 (6, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ89 : Fin 3 → Fin 1
s₈₈ₗ89 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 90: 路径 (6, 4, 3, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ90 : Fin 2 → Fin 1
s₈₈ₗ90 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 91: 路径 (6, 4, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ91 : Fin 2 → Fin 1
s₈₈ₗ91 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 92: 路径 (6, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ92 : Fin 2 → Fin 1
s₈₈ₗ92 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 93: 路径 (6, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
orth₈₈ₗ93 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₈₈ₚ4 c k) ⊗ (ω₈₈ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₈₈ₗ93 fzero fzero = refl
orth₈₈ₗ93 fzero (fsuc fzero) = refl
orth₈₈ₗ93 (fsuc fzero) fzero = refl
orth₈₈ₗ93 (fsuc fzero) (fsuc fzero) = refl

--   叶 94: 路径 (6, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ94 : Fin 3 → Fin 1
s₈₈ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 95: 路径 (6, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ95 : Fin 3 → Fin 1
s₈₈ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 96: 路径 (6, 5, 1, 1), 选格 [2, 3], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ96 : Fin 2 → Fin 1
s₈₈ₗ96 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 97: 路径 (6, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ97 : Fin 3 → Fin 1
s₈₈ₗ97 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 98: 路径 (6, 5, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ98 : Fin 3 → Fin 1
s₈₈ₗ98 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 99: 路径 (6, 5, 2, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ99 : Fin 2 → Fin 1
s₈₈ₗ99 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 100: 路径 (6, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ100 : Fin 2 → Fin 1
s₈₈ₗ100 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 101: 路径 (6, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ101 : Fin 3 → Fin 1
s₈₈ₗ101 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 102: 路径 (6, 5, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ102 : Fin 3 → Fin 1
s₈₈ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 103: 路径 (6, 5, 3, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ103 : Fin 2 → Fin 1
s₈₈ₗ103 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 104: 路径 (6, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ104 : Fin 3 → Fin 1
s₈₈ₗ104 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 105: 路径 (6, 5, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ105 : Fin 3 → Fin 1
s₈₈ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 106: 路径 (6, 5, 3, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ106 : Fin 2 → Fin 1
s₈₈ₗ106 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 107: 路径 (6, 5, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ107 : Fin 2 → Fin 1
s₈₈ₗ107 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 108: 路径 (6, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ108 : Fin 2 → Fin 1
s₈₈ₗ108 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 109: 路径 (6, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ109 : Fin 3 → Fin 1
s₈₈ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 110: 路径 (6, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ110 : Fin 3 → Fin 1
s₈₈ₗ110 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 111: 路径 (6, 5, 4, 1, 1), 选格 [3, 4], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ111 : Fin 2 → Fin 1
s₈₈ₗ111 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 112: 路径 (6, 5, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ112 : Fin 3 → Fin 1
s₈₈ₗ112 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 113: 路径 (6, 5, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ113 : Fin 3 → Fin 1
s₈₈ₗ113 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 114: 路径 (6, 5, 4, 2, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ114 : Fin 2 → Fin 1
s₈₈ₗ114 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 115: 路径 (6, 5, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ115 : Fin 2 → Fin 1
s₈₈ₗ115 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 116: 路径 (6, 5, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ116 : Fin 3 → Fin 1
s₈₈ₗ116 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 117: 路径 (6, 5, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ117 : Fin 3 → Fin 1
s₈₈ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 118: 路径 (6, 5, 4, 3, 1, 1), 选格 [4, 5], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ118 : Fin 2 → Fin 1
s₈₈ₗ118 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 119: 路径 (6, 5, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ119 : Fin 3 → Fin 1
s₈₈ₗ119 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 120: 路径 (6, 5, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0, 0]
s₈₈ₗ120 : Fin 3 → Fin 1
s₈₈ₗ120 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 121: 路径 (6, 5, 4, 3, 2, 1, 1), 选格 [5, 6], 平面, 块 1; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ121 : Fin 2 → Fin 1
s₈₈ₗ121 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 122: 路径 (6, 5, 4, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ122 : Fin 2 → Fin 1
s₈₈ₗ122 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 123: 路径 (6, 5, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 16（backtracking, 11）
--   格 → 编号: [0, 0]
s₈₈ₗ123 : Fin 2 → Fin 1
s₈₈ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 124: 路径 (6, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 13（backtracking, 11）
orth₈₈ₗ124 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₈₈ₚ4 c k) ⊗ (ω₈₈ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₈₈ₗ124 fzero fzero = refl
orth₈₈ₗ124 fzero (fsuc fzero) = refl
orth₈₈ₗ124 (fsuc fzero) fzero = refl
orth₈₈ₗ124 (fsuc fzero) (fsuc fzero) = refl

--   叶 125: 路径 (6, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 16（backtracking, 11）
orth₈₈ₗ125 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₈₈ₚ5 c k) ⊗ (ω₈₈ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₈₈ₗ125 fzero fzero = refl
orth₈₈ₗ125 fzero (fsuc fzero) = refl
orth₈₈ₗ125 (fsuc fzero) fzero = refl
orth₈₈ₗ125 (fsuc fzero) (fsuc fzero) = refl

--   叶 126: 路径 (6, 6), 选格 [0, 1], 平面, 块 6; 证书: 轨道 16（backtracking, 11）
orth₈₈ₗ126 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₈₈ₚ6 c k) ⊗ (ω₈₈ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₈₈ₗ126 fzero fzero = refl
orth₈₈ₗ126 fzero (fsuc fzero) = refl
orth₈₈ₗ126 (fsuc fzero) fzero = refl
orth₈₈ₗ126 (fsuc fzero) (fsuc fzero) = refl

--   叶 127: 路径 (7), 选格 [0], 平面, 块 7; 证书: 轨道 17（backtracking, 12）
orth₈₈ₗ127 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₈₈ₚ7 c k) ⊗ (ω₈₈ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₈₈ₗ127 fzero fzero = refl
orth₈₈ₗ127 (fsuc fzero) fzero = refl

--   叶 128: 路径 (8), 选格 [0], 平面, 块 8; 证书: 轨道 17（backtracking, 12）
orth₈₈ₗ128 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₈₈ₚ8 c k) ⊗ (ω₈₈ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₈₈ₗ128 fzero fzero = refl
orth₈₈ₗ128 (fsuc fzero) fzero = refl

--   叶 129: 路径 (9), 选格 [0], 平面, 块 9; 证书: 轨道 17（backtracking, 12）
orth₈₈ₗ129 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₈₈ₚ9 c k) ⊗ (ω₈₈ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₈₈ₗ129 fzero fzero = refl
orth₈₈ₗ129 (fsuc fzero) fzero = refl

--   叶 130: 路径 (10), 选格 [0], 平面, 块 10; 证书: 轨道 17（backtracking, 12）
orth₈₈ₗ130 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₈₈ₚ10 c k) ⊗ (ω₈₈ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₈₈ₗ130 fzero fzero = refl
orth₈₈ₗ130 (fsuc fzero) fzero = refl

--   叶 131: 路径 (11), 选格 [0], 平面, 块 11; 证书: 轨道 17（backtracking, 12）
orth₈₈ₗ131 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₈₈ₚ11 c k) ⊗ (ω₈₈ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₈₈ₗ131 fzero fzero = refl
orth₈₈ₗ131 (fsuc fzero) fzero = refl

--   叶 132: 路径 (12), 选格 [0], 平面, 块 12; 证书: 轨道 17（backtracking, 12）
orth₈₈ₗ132 : ∀ (c : Fin 2) (q : Fin 1) → sumFin (λ k → (A₈₈ₚ12 c k) ⊗ (ω₈₈ (path-nth (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₁ fzero q)) k)) ≡ T₀
orth₈₈ₗ132 fzero fzero = refl
orth₈₈ₗ132 (fsuc fzero) fzero = refl

-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）
tree₈₈ : BT 13 13 3 ω₈₈ (Pos 3) (Out 3) T₈₈ zero ε 13
tree₈₈ = node (s≤s (s≤s z≤n))
  (λ {
    fzero h → upto (s≤s (s≤s (s≤s z≤n)))
      (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
         )
      )
  ; (fsuc fzero) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc fzero)) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ4 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ3 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc fzero))) h → upto (s≤s (s≤s (s≤s z≤n)))
      ((lf₈₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ13 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ11 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ9 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ8 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₈₈ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₈₈ₗ30 11 hyp₈₈ₚ4 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₈₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ27 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ26 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ24 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ23 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ22 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ20 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ18 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ17 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ15 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₈₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₈₈ₗ62 11 hyp₈₈ₚ5 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₈₈ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₈₈ₗ61 11 hyp₈₈ₚ4 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ59 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ58 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ56 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ55 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ54 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ53 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ52 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ51 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ50 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ47 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ46 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₈₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ45 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ43 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ42 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ41 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ40 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ38 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ37 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ33 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ32 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ31 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) h → upto (s≤s (s≤s (s≤s z≤n)))
      (leaf 2 2 A₈₈ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₈₈ₗ126 11 hyp₈₈ₚ6 ≤-refl
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₈₈ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₈₈ₗ125 11 hyp₈₈ₚ5 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (leaf 2 2 A₈₈ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₈₈ₗ124 11 hyp₈₈ₚ4 ≤-refl
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ122 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ121 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                      , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                           ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ120 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                           )
                        )
                     )
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ119 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ118 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ116 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ115 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ114 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ113 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ112 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ111 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ110 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ108 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ107 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ106 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ104 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ103 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ101 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ100 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ99 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ98 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ97 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ96 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (leaf 2 2 A₈₈ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₈₈ₗ93 11 hyp₈₈ₚ4 ≤-refl
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ92 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ91 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ90 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                   , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                        ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ89 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                        )
                     )
                  )
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ88 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ87 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ86 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ85 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ83 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ82 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ81 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ78 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₈₈ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ77 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ75 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ74 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                     )
                  )
               )
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ73 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ72 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ71 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ70 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₈₈ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ69 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ68 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
             , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                  ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ67 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                  )
               )
            )
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         ((lf₈₈ₚ1 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₈₈ₗ65 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
          , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
               ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ64 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
               )
            )
         )
       , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
         (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
            ((lf₈₈ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₈₈ₗ63 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
            )
         )
      )
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) h → leaf 2 1 A₈₈ₚ7 (tab₁ fzero) (tab₁-inj fzero) orth₈₈ₗ127 12 hyp₈₈ₚ7 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) h → leaf 2 1 A₈₈ₚ8 (tab₁ fzero) (tab₁-inj fzero) orth₈₈ₗ128 12 hyp₈₈ₚ8 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) h → leaf 2 1 A₈₈ₚ9 (tab₁ fzero) (tab₁-inj fzero) orth₈₈ₗ129 12 hyp₈₈ₚ9 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) h → leaf 2 1 A₈₈ₚ10 (tab₁ fzero) (tab₁-inj fzero) orth₈₈ₗ130 12 hyp₈₈ₚ10 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) h → leaf 2 1 A₈₈ₚ11 (tab₁ fzero) (tab₁-inj fzero) orth₈₈ₗ131 12 hyp₈₈ₚ11 ≤-refl
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) h → leaf 2 1 A₈₈ₚ12 (tab₁ fzero) (tab₁-inj fzero) orth₈₈ₗ132 12 hyp₈₈ₚ12 ≤-refl
  })

-- ★★ 轨道 88 上的张量至少 13 项
V₈₈-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₈) r → 13 ≤ r
V₈₈-bound r ρ = bt-sound ω₈₈ (Pos 3) (Out 3) T₈₈ fzero cov₈₈ tree₈₈ r (rank-ix B₈₈ ρ)
