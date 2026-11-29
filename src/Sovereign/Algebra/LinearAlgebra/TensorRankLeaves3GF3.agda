{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3GF3
-- M46: Wang 框架证书里 degenerate 与 backtracking（深度 1）两类叶子的前四个实例（2026-11-29 登记）。
--
-- 数学背景
--   工程证书（engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt, 736 个轨道）的条目按技术分
--   flatten 15 / forced 2 / degenerate 380 / backtracking 339。本件把后两类里不级联的最小实例做进内核:
--   · degenerate（§1、§2）: 轨道 19、22 的超平面逐字等于 V₅, 所以「限制单调 + M41 的 V₅-bound」就是全部证明。
--     380 条 degenerate 条目全部是这种继承（目标界 = 本条界）, 其中 10 条指向 forced 轨道 5 / 20, 其余指向
--     backtracking 或 degenerate 轨道（要级联）。
--   · backtracking 深度 1（§3、§4）: 轨道 28、63 是 3 维子空间, 13 个超平面都是 2 维、展平界都是 9。
--     框架的树是 13 个叶子（每个候选一个）, 可靠性由 M45 的 ★ bt₁ 一次给出。
--     339 条 backtracking 条目里有 32 条是深度 1 的树, 包括最顶上的 17 ≥ 1 + 16、16 ≥ 1 + 15、15 ≥ 1 + 14。
--   展平界 9 的叶子用 M45 的 ★ module FlattenRows: 对每个超平面给 3 行 (x, k′) 与 C·R = I 的证书。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 B₁₉、s₁₉、eq₁₉、V₁₉-bound′（轨道 19 上的张量至少 9 项）;
--   · §2 B₂₂、s₂₂、eq₂₂、V₂₂-bound′（轨道 22 上的张量至少 9 项）;
--   · §3 轨道 28: B₂₈、T₂₈、ω₂₈、A₂₈、orth₂₈、sel₀₂₈ / sel₂₈、C₀₂₈ / Cm₂₈、TH₂₈、Hm₂₈、read₂₈、cert₂₈、
--     module FR₂₈、hyp₂₈、go₂₈、cov₂₈、★ V₂₈-bound（至少 10 项）;
--   · §4 轨道 63: 同上（★ V₆₃-bound）。
--
-- 诚实边界
--   · 只是四片叶子, 不是证书的内核化: degenerate 380 条做了 2 条, backtracking 339 条做了 2 条（都是深度 1）。
--   · 一般深度的回溯树（339 条里的 307 条）不在本件; 指向 backtracking / degenerate 轨道的 degenerate 条目要级联。
--   · 这些界都是下界, 不是受限制张量的真实秩; 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt₁·FlattenRows·degen·ix·TB-ix·rank-ix·pick₃·vec-ext·all-zero·tab-eq(TensorRankLeafGF3, M45) /
--   vec₃(TensorRankLadermanPiecesGF3) /
--   B₅·V₅-bound(TensorRankForced3GF3, M41) / TB·par(Matrix3SubspaceGF3, M38) / SL-eval(Matrix3HyperplaneGF3, M36) /
--   RankLE(TensorRankIndexGF3, M22) / δc(GF3Dim) / ⊗-comm(Base.Trit)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3GF3 where

open import Data.Nat using (ℕ; _≤_; suc)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊗-comm)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL-eval)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (B₅; V₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)

--------------------------------------------------------------------------------
-- §1 degenerate: 轨道 19
--------------------------------------------------------------------------------

-- 轨道 19（degenerate, 界 9）: V = span{000001000, 000000010, 000000001}（6 条约束的零空间）, 证书的超平面包含 V₅ = span{B₅ 0, B₅ 1}。
--   证书里这一条由群作用的见证指到轨道 5; 这里直接把 V₅ 的基写在 V 的基上, 不需要搬运。
B₁₉ : Fin 3 → Mat₃
B₁₉ fzero i j = (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))
B₁₉ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))
B₁₉ (fsuc (fsuc fzero)) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))

-- V₅ 的基在 V 的基上的坐标: B₅ k = Σₘ (s₁₉ k m)·B₁₉ m
s₁₉ : Fin 2 → Fin 3 → Trit
s₁₉ fzero = vec₃ T₁ T₂ T₀
s₁₉ (fsuc fzero) = vec₃ T₀ T₀ T₁

-- 逐点读法（闭项, 由内核归约核对）
eq₁₉ : ∀ k i j → (par B₁₉ (s₁₉ k)) i j ≡ (B₅ k) i j
eq₁₉ fzero fzero fzero = refl
eq₁₉ fzero fzero (fsuc fzero) = refl
eq₁₉ fzero fzero (fsuc (fsuc fzero)) = refl
eq₁₉ fzero (fsuc fzero) fzero = refl
eq₁₉ fzero (fsuc fzero) (fsuc fzero) = refl
eq₁₉ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eq₁₉ fzero (fsuc (fsuc fzero)) fzero = refl
eq₁₉ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eq₁₉ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eq₁₉ (fsuc fzero) fzero fzero = refl
eq₁₉ (fsuc fzero) fzero (fsuc fzero) = refl
eq₁₉ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eq₁₉ (fsuc fzero) (fsuc fzero) fzero = refl
eq₁₉ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eq₁₉ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eq₁₉ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eq₁₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eq₁₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★ 轨道 19 上的张量至少 9 项: 限制到 V₅（★ degen）, 用 M41 的 ★★ V₅-bound
V₁₉-bound′ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₁₉) r → 9 ≤ r
V₁₉-bound′ r ρ = V₅-bound r (degen B₁₉ B₅ s₁₉ eq₁₉ ρ)
--------------------------------------------------------------------------------
-- §2 degenerate: 轨道 22
--------------------------------------------------------------------------------

-- 轨道 22（degenerate, 界 9）: V = span{000010000, 000002010, 000000001}（6 条约束的零空间）, 证书的超平面包含 V₅ = span{B₅ 0, B₅ 1}。
--   证书里这一条由群作用的见证指到轨道 5; 这里直接把 V₅ 的基写在 V 的基上, 不需要搬运。
B₂₂ : Fin 3 → Mat₃
B₂₂ fzero i j = (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))
B₂₂ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₂₂ (fsuc (fsuc fzero)) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))

-- V₅ 的基在 V 的基上的坐标: B₅ k = Σₘ (s₂₂ k m)·B₂₂ m
s₂₂ : Fin 2 → Fin 3 → Trit
s₂₂ fzero = vec₃ T₀ T₂ T₀
s₂₂ (fsuc fzero) = vec₃ T₀ T₀ T₁

-- 逐点读法（闭项, 由内核归约核对）
eq₂₂ : ∀ k i j → (par B₂₂ (s₂₂ k)) i j ≡ (B₅ k) i j
eq₂₂ fzero fzero fzero = refl
eq₂₂ fzero fzero (fsuc fzero) = refl
eq₂₂ fzero fzero (fsuc (fsuc fzero)) = refl
eq₂₂ fzero (fsuc fzero) fzero = refl
eq₂₂ fzero (fsuc fzero) (fsuc fzero) = refl
eq₂₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eq₂₂ fzero (fsuc (fsuc fzero)) fzero = refl
eq₂₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eq₂₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eq₂₂ (fsuc fzero) fzero fzero = refl
eq₂₂ (fsuc fzero) fzero (fsuc fzero) = refl
eq₂₂ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eq₂₂ (fsuc fzero) (fsuc fzero) fzero = refl
eq₂₂ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eq₂₂ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eq₂₂ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eq₂₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eq₂₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★ 轨道 22 上的张量至少 9 项: 限制到 V₅（★ degen）, 用 M41 的 ★★ V₅-bound
V₂₂-bound′ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₂₂) r → 9 ≤ r
V₂₂-bound′ r ρ = V₅-bound r (degen B₂₂ B₅ s₂₂ eq₂₂ ρ)
--------------------------------------------------------------------------------
-- §3 backtracking（深度 1）: 轨道 28
--------------------------------------------------------------------------------

-- 轨道 28（backtracking, 深度 1 的树, 界 10）: V = span{000120100, 000002010, 000200001}（6 条约束的零空间, 3 维）。
--   证书里是 13 个叶子: 每个超平面（2 维）上的界都是 9（flatten）, 1 + 9 ≥ 10。
B₂₈ : Fin 3 → Mat₃
B₂₈ fzero i j = (((T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₂₈ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₂₈ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

T₂₈ : Fin 3 → Pos 3 → Out 3 → Trit
T₂₈ = ix B₂₈

-- 13 个候选超平面的坐标泛函（规范代表, 按字典序）
ω₂₈ : Fin 13 → Fin 3 → Trit
ω₂₈ fzero = vec₃ T₀ T₀ T₁
ω₂₈ (fsuc fzero) = vec₃ T₀ T₁ T₀
ω₂₈ (fsuc (fsuc fzero)) = vec₃ T₀ T₁ T₁
ω₂₈ (fsuc (fsuc (fsuc fzero))) = vec₃ T₀ T₁ T₂
ω₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₁ T₀ T₀
ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₁ T₀ T₁
ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₁ T₀ T₂
ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₁ T₁ T₀
ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₁ T₁ T₁
ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₁ T₁ T₂
ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₁ T₂ T₀
ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₁ T₂ T₁
ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₁ T₂ T₂

-- 每个超平面的基在 V 的基上的坐标（2 行）
A₂₈ : Fin 13 → Fin 2 → Fin 3 → Trit
A₂₈ fzero fzero = vec₃ T₁ T₀ T₀
A₂₈ fzero (fsuc fzero) = vec₃ T₀ T₁ T₀
A₂₈ (fsuc fzero) fzero = vec₃ T₁ T₀ T₀
A₂₈ (fsuc fzero) (fsuc fzero) = vec₃ T₀ T₀ T₁
A₂₈ (fsuc (fsuc fzero)) fzero = vec₃ T₁ T₀ T₀
A₂₈ (fsuc (fsuc fzero)) (fsuc fzero) = vec₃ T₀ T₂ T₁
A₂₈ (fsuc (fsuc (fsuc fzero))) fzero = vec₃ T₁ T₀ T₀
A₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = vec₃ T₀ T₁ T₁
A₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = vec₃ T₀ T₁ T₀
A₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = vec₃ T₀ T₀ T₁
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = vec₃ T₀ T₁ T₀
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = vec₃ T₂ T₀ T₁
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = vec₃ T₀ T₁ T₀
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = vec₃ T₁ T₀ T₁
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = vec₃ T₂ T₁ T₀
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = vec₃ T₀ T₀ T₁
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = vec₃ T₂ T₁ T₀
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = vec₃ T₂ T₀ T₁
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero = vec₃ T₂ T₁ T₀
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) = vec₃ T₁ T₀ T₁
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero = vec₃ T₁ T₁ T₀
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) = vec₃ T₀ T₀ T₁
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero = vec₃ T₁ T₁ T₀
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) = vec₃ T₂ T₀ T₁
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero = vec₃ T₁ T₁ T₀
A₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) = vec₃ T₁ T₀ T₁

-- 基与泛函正交（闭项）
orth₂₈ : ∀ (i : Fin 13) (j : Fin 2) → sumFin (λ k → (A₂₈ i j k) ⊗ (ω₂₈ i k)) ≡ T₀
orth₂₈ fzero fzero = refl
orth₂₈ fzero (fsuc fzero) = refl
orth₂₈ (fsuc fzero) fzero = refl
orth₂₈ (fsuc fzero) (fsuc fzero) = refl
orth₂₈ (fsuc (fsuc fzero)) fzero = refl
orth₂₈ (fsuc (fsuc fzero)) (fsuc fzero) = refl
orth₂₈ (fsuc (fsuc (fsuc fzero))) fzero = refl
orth₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero = refl
orth₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) = refl

-- 展平 9 的证书: 对每个超平面选 3 行 (x, k′) 与 3×3 矩阵 C, C·(选中的 3 行) = I
-- Fin 2 的两个元素（写明类型, 免得字面量被推成 Fin 1）
x₀₂₈ x₁₂₈ : Fin 2
x₀₂₈ = fzero
x₁₂₈ = fsuc fzero
y₀₂₈ y₁₂₈ y₂₂₈ : Fin 3
y₀₂₈ = fzero
y₁₂₈ = fsuc fzero
y₂₂₈ = fsuc (fsuc fzero)

sel₀₂₈ : Fin 13 → Fin 3 → Fin 2 × Fin 3
sel₀₂₈ fzero = pick₃ (x₀₂₈ , y₁₂₈) (x₀₂₈ , y₂₂₈) (x₁₂₈ , y₁₂₈)
sel₀₂₈ (fsuc fzero) = pick₃ (x₀₂₈ , y₁₂₈) (x₀₂₈ , y₂₂₈) (x₁₂₈ , y₂₂₈)
sel₀₂₈ (fsuc (fsuc fzero)) = pick₃ (x₀₂₈ , y₁₂₈) (x₀₂₈ , y₂₂₈) (x₁₂₈ , y₁₂₈)
sel₀₂₈ (fsuc (fsuc (fsuc fzero))) = pick₃ (x₀₂₈ , y₁₂₈) (x₀₂₈ , y₂₂₈) (x₁₂₈ , y₁₂₈)
sel₀₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) = pick₃ (x₀₂₈ , y₁₂₈) (x₀₂₈ , y₂₂₈) (x₁₂₈ , y₁₂₈)
sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = pick₃ (x₀₂₈ , y₁₂₈) (x₀₂₈ , y₂₂₈) (x₁₂₈ , y₁₂₈)
sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = pick₃ (x₀₂₈ , y₁₂₈) (x₀₂₈ , y₂₂₈) (x₁₂₈ , y₂₂₈)
sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = pick₃ (x₀₂₈ , y₁₂₈) (x₀₂₈ , y₂₂₈) (x₁₂₈ , y₁₂₈)
sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = pick₃ (x₀₂₈ , y₁₂₈) (x₀₂₈ , y₂₂₈) (x₁₂₈ , y₁₂₈)
sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = pick₃ (x₀₂₈ , y₁₂₈) (x₀₂₈ , y₂₂₈) (x₁₂₈ , y₁₂₈)
sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = pick₃ (x₀₂₈ , y₁₂₈) (x₀₂₈ , y₂₂₈) (x₁₂₈ , y₁₂₈)
sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = pick₃ (x₀₂₈ , y₁₂₈) (x₀₂₈ , y₂₂₈) (x₁₂₈ , y₂₂₈)
sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = pick₃ (x₀₂₈ , y₁₂₈) (x₀₂₈ , y₂₂₈) (x₁₂₈ , y₁₂₈)

sel₂₈ : Fin 13 → Fin 3 → Fin 3 → Fin 2 × Fin 3
sel₂₈ fzero k₀ = sel₀₂₈ fzero
sel₂₈ (fsuc fzero) k₀ = sel₀₂₈ (fsuc fzero)
sel₂₈ (fsuc (fsuc fzero)) k₀ = sel₀₂₈ (fsuc (fsuc fzero))
sel₂₈ (fsuc (fsuc (fsuc fzero))) k₀ = sel₀₂₈ (fsuc (fsuc (fsuc fzero)))
sel₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) k₀ = sel₀₂₈ (fsuc (fsuc (fsuc (fsuc fzero))))
sel₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) k₀ = sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
sel₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) k₀ = sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
sel₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) k₀ = sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
sel₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) k₀ = sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
sel₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) k₀ = sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
sel₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) k₀ = sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
sel₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) k₀ = sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
sel₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) k₀ = sel₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))

C₀₂₈ : Fin 13 → Fin 3 → Fin 3 → Trit
C₀₂₈ fzero fzero = vec₃ T₀ T₁ T₀
C₀₂₈ fzero (fsuc fzero) = vec₃ T₂ T₁ T₀
C₀₂₈ fzero (fsuc (fsuc fzero)) = vec₃ T₀ T₀ T₂
C₀₂₈ (fsuc fzero) fzero = vec₃ T₀ T₁ T₀
C₀₂₈ (fsuc fzero) (fsuc fzero) = vec₃ T₂ T₁ T₀
C₀₂₈ (fsuc fzero) (fsuc (fsuc fzero)) = vec₃ T₀ T₀ T₁
C₀₂₈ (fsuc (fsuc fzero)) fzero = vec₃ T₀ T₁ T₀
C₀₂₈ (fsuc (fsuc fzero)) (fsuc fzero) = vec₃ T₂ T₁ T₀
C₀₂₈ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = vec₃ T₀ T₁ T₁
C₀₂₈ (fsuc (fsuc (fsuc fzero))) fzero = vec₃ T₀ T₁ T₀
C₀₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = vec₃ T₂ T₁ T₀
C₀₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = vec₃ T₀ T₂ T₂
C₀₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = vec₃ T₀ T₀ T₂
C₀₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = vec₃ T₀ T₁ T₀
C₀₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₀
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = vec₃ T₀ T₂ T₁
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = vec₃ T₀ T₁ T₀
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₀
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = vec₃ T₁ T₀ T₁
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = vec₃ T₀ T₁ T₀
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₀
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = vec₃ T₀ T₀ T₂
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = vec₃ T₀ T₁ T₂
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = vec₃ T₂ T₁ T₀
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = vec₃ T₀ T₁ T₂
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = vec₃ T₀ T₂ T₂
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = vec₃ T₂ T₁ T₀
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero = vec₃ T₀ T₂ T₂
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) = vec₃ T₀ T₀ T₂
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) = vec₃ T₂ T₁ T₀
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero = vec₃ T₀ T₀ T₂
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) = vec₃ T₀ T₁ T₁
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) = vec₃ T₂ T₂ T₁
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero = vec₃ T₁ T₁ T₁
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) = vec₃ T₂ T₀ T₂
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) = vec₃ T₁ T₁ T₂
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero = vec₃ T₀ T₁ T₁
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) = vec₃ T₀ T₀ T₂
C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) = vec₃ T₂ T₁ T₂

Cm₂₈ : Fin 13 → Fin 3 → Fin 3 → Fin 3 → Trit
Cm₂₈ fzero k₀ = C₀₂₈ fzero
Cm₂₈ (fsuc fzero) k₀ = C₀₂₈ (fsuc fzero)
Cm₂₈ (fsuc (fsuc fzero)) k₀ = C₀₂₈ (fsuc (fsuc fzero))
Cm₂₈ (fsuc (fsuc (fsuc fzero))) k₀ = C₀₂₈ (fsuc (fsuc (fsuc fzero)))
Cm₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) k₀ = C₀₂₈ (fsuc (fsuc (fsuc (fsuc fzero))))
Cm₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) k₀ = C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
Cm₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) k₀ = C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
Cm₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) k₀ = C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
Cm₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) k₀ = C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
Cm₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) k₀ = C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
Cm₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) k₀ = C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
Cm₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) k₀ = C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
Cm₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) k₀ = C₀₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))

TH₂₈ : Fin 13 → Fin 2 → Pos 3 → Out 3 → Trit
TH₂₈ i x y z = sumFin (λ m → (A₂₈ i x m) ⊗ (T₂₈ m y z))

Hm₂₈ : Fin 13 → Fin 2 → Fin 3 → Fin 3 → Trit
Hm₂₈ i x k' a = par B₂₈ (A₂₈ i x) k' a

-- 读法（M45 的 ★ TB-ix + M36 的 SL-eval）
read₂₈ : ∀ (i : Fin 13) (x : Fin 2) (a b k' k : Fin 3) → (TH₂₈ i x (a , b) (k' , k)) ≡ ((δc b k) ⊗ (Hm₂₈ i x k' a))
read₂₈ i x a b k' k =
  trans (sym (TB-ix B₂₈ (A₂₈ i x) (a , b) (k' , k)))
        (trans (SL-eval (par B₂₈ (A₂₈ i x)) a b k' k) (⊗-comm (Hm₂₈ i x k' a) (δc b k)))

-- 证书: C·(选中的 3 行) = I（闭项, 由内核归约核对）
cert₂₈ : ∀ (i : Fin 13) (k₀ q a' : Fin 3) →
  sumFin (λ r → (Cm₂₈ i k₀ q r) ⊗ (Hm₂₈ i (proj₁ (sel₂₈ i k₀ r)) (proj₂ (sel₂₈ i k₀ r)) a')) ≡ (δc q a')
cert₂₈ fzero fzero fzero fzero = refl
cert₂₈ fzero fzero fzero (fsuc fzero) = refl
cert₂₈ fzero fzero fzero (fsuc (fsuc fzero)) = refl
cert₂₈ fzero fzero (fsuc fzero) fzero = refl
cert₂₈ fzero fzero (fsuc fzero) (fsuc fzero) = refl
cert₂₈ fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ fzero fzero (fsuc (fsuc fzero)) fzero = refl
cert₂₈ fzero fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ fzero (fsuc fzero) fzero fzero = refl
cert₂₈ fzero (fsuc fzero) fzero (fsuc fzero) = refl
cert₂₈ fzero (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ fzero (fsuc fzero) (fsuc fzero) fzero = refl
cert₂₈ fzero (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ fzero (fsuc (fsuc fzero)) fzero fzero = refl
cert₂₈ fzero (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₂₈ fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₂₈ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc fzero) fzero fzero fzero = refl
cert₂₈ (fsuc fzero) fzero fzero (fsuc fzero) = refl
cert₂₈ (fsuc fzero) fzero fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc fzero) fzero (fsuc fzero) fzero = refl
cert₂₈ (fsuc fzero) fzero (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc fzero) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc fzero) fzero (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc fzero) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc fzero) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc fzero) (fsuc fzero) fzero fzero = refl
cert₂₈ (fsuc fzero) (fsuc fzero) fzero (fsuc fzero) = refl
cert₂₈ (fsuc fzero) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc fzero) (fsuc fzero) (fsuc fzero) fzero = refl
cert₂₈ (fsuc fzero) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc fzero) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc fzero) (fsuc (fsuc fzero)) fzero fzero = refl
cert₂₈ (fsuc fzero) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₂₈ (fsuc fzero) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₂₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc fzero)) fzero fzero fzero = refl
cert₂₈ (fsuc (fsuc fzero)) fzero fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc fzero)) fzero fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc fzero)) fzero (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc fzero)) fzero (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc fzero)) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc fzero) fzero fzero = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc fzero) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero fzero = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) fzero fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) fzero fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) fzero (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

module FR₂₈ (i : Fin 13) = FlattenRows 2 (TH₂₈ i) (Hm₂₈ i) (read₂₈ i) (sel₂₈ i) (Cm₂₈ i) (cert₂₈ i)

-- 每个超平面上的张量至少 9 项
hyp₂₈ : ∀ (i : Fin 13) {r} → RankLE (Fin 2) (Pos 3) (Out 3) (TH₂₈ i) r → 9 ≤ r
hyp₂₈ i = FR₂₈.bound i

-- 覆盖表: 每个非零向量 a 都与某条候选 ω i 成比例（a 与它的第一个非零分量之比就是 μ）
go₂₈ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₂₈ i k))))
go₂₈ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₂₈ T₀ T₀ T₁ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₁ (ω₂₈ fzero) refl refl refl k))
go₂₈ T₀ T₀ T₂ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₂ (ω₂₈ fzero) refl refl refl k))
go₂₈ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₁ (ω₂₈ (fsuc fzero)) refl refl refl k))
go₂₈ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₁ (ω₂₈ (fsuc (fsuc fzero))) refl refl refl k))
go₂₈ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₁ (ω₂₈ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₂₈ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₂ (ω₂₈ (fsuc fzero)) refl refl refl k))
go₂₈ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₂ (ω₂₈ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₂₈ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₂ (ω₂₈ (fsuc (fsuc fzero))) refl refl refl k))
go₂₈ T₁ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₁ (ω₂₈ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₂₈ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₁ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₂₈ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₁ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₂₈ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₁ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₂₈ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₁ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₂₈ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₁ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₂₈ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₁ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₂₈ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₁ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₂₈ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₁ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₂₈ T₂ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₂ (ω₂₈ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₂₈ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₂ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₂₈ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₂ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₂₈ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₂ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₂₈ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₂ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₂₈ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₂ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₂₈ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₂ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₂₈ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₂ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₂₈ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₂ (ω₂₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))

cov₂₈ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₂₈ i k))))
cov₂₈ a (k , hk) = go₂₈ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- ★ 轨道 28 上的张量至少 10 项: 一级回溯（★ bt₁）, 每个超平面至少 9 项
V₂₈-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₂₈) r → 10 ≤ r
V₂₈-bound r ρ =
  bt₁ T₂₈ ω₂₈ A₂₈ 9 orth₂₈ hyp₂₈ cov₂₈ fzero (fzero , fzero) ((fsuc fzero) , fzero) (λ ()) r (rank-ix B₂₈ ρ)
--------------------------------------------------------------------------------
-- §4 backtracking（深度 1）: 轨道 63
--------------------------------------------------------------------------------

-- 轨道 63（backtracking, 深度 1 的树, 界 10）: V = span{020100000, 002000100, 000002010}（6 条约束的零空间, 3 维）。
--   证书里是 13 个叶子: 每个超平面（2 维）上的界都是 9（flatten）, 1 + 9 ≥ 10。
B₆₃ : Fin 3 → Mat₃
B₆₃ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₆₃ (fsuc fzero) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₆₃ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

T₆₃ : Fin 3 → Pos 3 → Out 3 → Trit
T₆₃ = ix B₆₃

-- 13 个候选超平面的坐标泛函（规范代表, 按字典序）
ω₆₃ : Fin 13 → Fin 3 → Trit
ω₆₃ fzero = vec₃ T₀ T₀ T₁
ω₆₃ (fsuc fzero) = vec₃ T₀ T₁ T₀
ω₆₃ (fsuc (fsuc fzero)) = vec₃ T₀ T₁ T₁
ω₆₃ (fsuc (fsuc (fsuc fzero))) = vec₃ T₀ T₁ T₂
ω₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₁ T₀ T₀
ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₁ T₀ T₁
ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₁ T₀ T₂
ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₁ T₁ T₀
ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₁ T₁ T₁
ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₁ T₁ T₂
ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₁ T₂ T₀
ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₁ T₂ T₁
ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₁ T₂ T₂

-- 每个超平面的基在 V 的基上的坐标（2 行）
A₆₃ : Fin 13 → Fin 2 → Fin 3 → Trit
A₆₃ fzero fzero = vec₃ T₁ T₀ T₀
A₆₃ fzero (fsuc fzero) = vec₃ T₀ T₁ T₀
A₆₃ (fsuc fzero) fzero = vec₃ T₁ T₀ T₀
A₆₃ (fsuc fzero) (fsuc fzero) = vec₃ T₀ T₀ T₁
A₆₃ (fsuc (fsuc fzero)) fzero = vec₃ T₁ T₀ T₀
A₆₃ (fsuc (fsuc fzero)) (fsuc fzero) = vec₃ T₀ T₂ T₁
A₆₃ (fsuc (fsuc (fsuc fzero))) fzero = vec₃ T₁ T₀ T₀
A₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = vec₃ T₀ T₁ T₁
A₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = vec₃ T₀ T₁ T₀
A₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = vec₃ T₀ T₀ T₁
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = vec₃ T₀ T₁ T₀
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = vec₃ T₂ T₀ T₁
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = vec₃ T₀ T₁ T₀
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = vec₃ T₁ T₀ T₁
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = vec₃ T₂ T₁ T₀
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = vec₃ T₀ T₀ T₁
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = vec₃ T₂ T₁ T₀
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = vec₃ T₂ T₀ T₁
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero = vec₃ T₂ T₁ T₀
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) = vec₃ T₁ T₀ T₁
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero = vec₃ T₁ T₁ T₀
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) = vec₃ T₀ T₀ T₁
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero = vec₃ T₁ T₁ T₀
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) = vec₃ T₂ T₀ T₁
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero = vec₃ T₁ T₁ T₀
A₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) = vec₃ T₁ T₀ T₁

-- 基与泛函正交（闭项）
orth₆₃ : ∀ (i : Fin 13) (j : Fin 2) → sumFin (λ k → (A₆₃ i j k) ⊗ (ω₆₃ i k)) ≡ T₀
orth₆₃ fzero fzero = refl
orth₆₃ fzero (fsuc fzero) = refl
orth₆₃ (fsuc fzero) fzero = refl
orth₆₃ (fsuc fzero) (fsuc fzero) = refl
orth₆₃ (fsuc (fsuc fzero)) fzero = refl
orth₆₃ (fsuc (fsuc fzero)) (fsuc fzero) = refl
orth₆₃ (fsuc (fsuc (fsuc fzero))) fzero = refl
orth₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero = refl
orth₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) = refl

-- 展平 9 的证书: 对每个超平面选 3 行 (x, k′) 与 3×3 矩阵 C, C·(选中的 3 行) = I
-- Fin 2 的两个元素（写明类型, 免得字面量被推成 Fin 1）
x₀₆₃ x₁₆₃ : Fin 2
x₀₆₃ = fzero
x₁₆₃ = fsuc fzero
y₀₆₃ y₁₆₃ y₂₆₃ : Fin 3
y₀₆₃ = fzero
y₁₆₃ = fsuc fzero
y₂₆₃ = fsuc (fsuc fzero)

sel₀₆₃ : Fin 13 → Fin 3 → Fin 2 × Fin 3
sel₀₆₃ fzero = pick₃ (x₀₆₃ , y₀₆₃) (x₀₆₃ , y₁₆₃) (x₁₆₃ , y₀₆₃)
sel₀₆₃ (fsuc fzero) = pick₃ (x₀₆₃ , y₀₆₃) (x₀₆₃ , y₁₆₃) (x₁₆₃ , y₁₆₃)
sel₀₆₃ (fsuc (fsuc fzero)) = pick₃ (x₀₆₃ , y₀₆₃) (x₀₆₃ , y₁₆₃) (x₁₆₃ , y₀₆₃)
sel₀₆₃ (fsuc (fsuc (fsuc fzero))) = pick₃ (x₀₆₃ , y₀₆₃) (x₀₆₃ , y₁₆₃) (x₁₆₃ , y₀₆₃)
sel₀₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) = pick₃ (x₀₆₃ , y₀₆₃) (x₀₆₃ , y₂₆₃) (x₁₆₃ , y₂₆₃)
sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = pick₃ (x₀₆₃ , y₀₆₃) (x₀₆₃ , y₂₆₃) (x₁₆₃ , y₀₆₃)
sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = pick₃ (x₀₆₃ , y₀₆₃) (x₀₆₃ , y₂₆₃) (x₁₆₃ , y₀₆₃)
sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = pick₃ (x₀₆₃ , y₀₆₃) (x₀₆₃ , y₁₆₃) (x₁₆₃ , y₁₆₃)
sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = pick₃ (x₀₆₃ , y₀₆₃) (x₀₆₃ , y₁₆₃) (x₁₆₃ , y₀₆₃)
sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = pick₃ (x₀₆₃ , y₀₆₃) (x₀₆₃ , y₁₆₃) (x₁₆₃ , y₀₆₃)
sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = pick₃ (x₀₆₃ , y₀₆₃) (x₀₆₃ , y₁₆₃) (x₁₆₃ , y₁₆₃)
sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = pick₃ (x₀₆₃ , y₀₆₃) (x₀₆₃ , y₁₆₃) (x₁₆₃ , y₀₆₃)
sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = pick₃ (x₀₆₃ , y₀₆₃) (x₀₆₃ , y₁₆₃) (x₁₆₃ , y₀₆₃)

sel₆₃ : Fin 13 → Fin 3 → Fin 3 → Fin 2 × Fin 3
sel₆₃ fzero k₀ = sel₀₆₃ fzero
sel₆₃ (fsuc fzero) k₀ = sel₀₆₃ (fsuc fzero)
sel₆₃ (fsuc (fsuc fzero)) k₀ = sel₀₆₃ (fsuc (fsuc fzero))
sel₆₃ (fsuc (fsuc (fsuc fzero))) k₀ = sel₀₆₃ (fsuc (fsuc (fsuc fzero)))
sel₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) k₀ = sel₀₆₃ (fsuc (fsuc (fsuc (fsuc fzero))))
sel₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) k₀ = sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
sel₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) k₀ = sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
sel₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) k₀ = sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
sel₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) k₀ = sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
sel₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) k₀ = sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
sel₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) k₀ = sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
sel₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) k₀ = sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
sel₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) k₀ = sel₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))

C₀₆₃ : Fin 13 → Fin 3 → Fin 3 → Trit
C₀₆₃ fzero fzero = vec₃ T₀ T₁ T₀
C₀₆₃ fzero (fsuc fzero) = vec₃ T₂ T₀ T₀
C₀₆₃ fzero (fsuc (fsuc fzero)) = vec₃ T₀ T₀ T₂
C₀₆₃ (fsuc fzero) fzero = vec₃ T₀ T₁ T₀
C₀₆₃ (fsuc fzero) (fsuc fzero) = vec₃ T₂ T₀ T₀
C₀₆₃ (fsuc fzero) (fsuc (fsuc fzero)) = vec₃ T₀ T₀ T₂
C₀₆₃ (fsuc (fsuc fzero)) fzero = vec₃ T₀ T₁ T₀
C₀₆₃ (fsuc (fsuc fzero)) (fsuc fzero) = vec₃ T₂ T₀ T₀
C₀₆₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = vec₃ T₀ T₀ T₁
C₀₆₃ (fsuc (fsuc (fsuc fzero))) fzero = vec₃ T₀ T₁ T₀
C₀₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = vec₃ T₂ T₀ T₀
C₀₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = vec₃ T₀ T₀ T₂
C₀₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = vec₃ T₀ T₁ T₀
C₀₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = vec₃ T₀ T₀ T₁
C₀₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₀
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = vec₃ T₀ T₁ T₀
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = vec₃ T₀ T₀ T₁
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₀
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = vec₃ T₀ T₁ T₀
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = vec₃ T₀ T₀ T₂
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₀
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = vec₃ T₀ T₂ T₀
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = vec₃ T₁ T₀ T₂
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = vec₃ T₀ T₀ T₂
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = vec₃ T₀ T₂ T₀
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = vec₃ T₀ T₀ T₁
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₁
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero = vec₃ T₀ T₂ T₀
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) = vec₃ T₀ T₀ T₂
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₂
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero = vec₃ T₀ T₁ T₀
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) = vec₃ T₂ T₀ T₁
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) = vec₃ T₀ T₀ T₂
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero = vec₃ T₀ T₁ T₀
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) = vec₃ T₀ T₀ T₁
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₂
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero = vec₃ T₀ T₁ T₀
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) = vec₃ T₀ T₀ T₂
C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₁

Cm₆₃ : Fin 13 → Fin 3 → Fin 3 → Fin 3 → Trit
Cm₆₃ fzero k₀ = C₀₆₃ fzero
Cm₆₃ (fsuc fzero) k₀ = C₀₆₃ (fsuc fzero)
Cm₆₃ (fsuc (fsuc fzero)) k₀ = C₀₆₃ (fsuc (fsuc fzero))
Cm₆₃ (fsuc (fsuc (fsuc fzero))) k₀ = C₀₆₃ (fsuc (fsuc (fsuc fzero)))
Cm₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) k₀ = C₀₆₃ (fsuc (fsuc (fsuc (fsuc fzero))))
Cm₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) k₀ = C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
Cm₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) k₀ = C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
Cm₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) k₀ = C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
Cm₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) k₀ = C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
Cm₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) k₀ = C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
Cm₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) k₀ = C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
Cm₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) k₀ = C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
Cm₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) k₀ = C₀₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))

TH₆₃ : Fin 13 → Fin 2 → Pos 3 → Out 3 → Trit
TH₆₃ i x y z = sumFin (λ m → (A₆₃ i x m) ⊗ (T₆₃ m y z))

Hm₆₃ : Fin 13 → Fin 2 → Fin 3 → Fin 3 → Trit
Hm₆₃ i x k' a = par B₆₃ (A₆₃ i x) k' a

-- 读法（M45 的 ★ TB-ix + M36 的 SL-eval）
read₆₃ : ∀ (i : Fin 13) (x : Fin 2) (a b k' k : Fin 3) → (TH₆₃ i x (a , b) (k' , k)) ≡ ((δc b k) ⊗ (Hm₆₃ i x k' a))
read₆₃ i x a b k' k =
  trans (sym (TB-ix B₆₃ (A₆₃ i x) (a , b) (k' , k)))
        (trans (SL-eval (par B₆₃ (A₆₃ i x)) a b k' k) (⊗-comm (Hm₆₃ i x k' a) (δc b k)))

-- 证书: C·(选中的 3 行) = I（闭项, 由内核归约核对）
cert₆₃ : ∀ (i : Fin 13) (k₀ q a' : Fin 3) →
  sumFin (λ r → (Cm₆₃ i k₀ q r) ⊗ (Hm₆₃ i (proj₁ (sel₆₃ i k₀ r)) (proj₂ (sel₆₃ i k₀ r)) a')) ≡ (δc q a')
cert₆₃ fzero fzero fzero fzero = refl
cert₆₃ fzero fzero fzero (fsuc fzero) = refl
cert₆₃ fzero fzero fzero (fsuc (fsuc fzero)) = refl
cert₆₃ fzero fzero (fsuc fzero) fzero = refl
cert₆₃ fzero fzero (fsuc fzero) (fsuc fzero) = refl
cert₆₃ fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ fzero fzero (fsuc (fsuc fzero)) fzero = refl
cert₆₃ fzero fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ fzero (fsuc fzero) fzero fzero = refl
cert₆₃ fzero (fsuc fzero) fzero (fsuc fzero) = refl
cert₆₃ fzero (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ fzero (fsuc fzero) (fsuc fzero) fzero = refl
cert₆₃ fzero (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ fzero (fsuc (fsuc fzero)) fzero fzero = refl
cert₆₃ fzero (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₆₃ fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₆₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc fzero) fzero fzero fzero = refl
cert₆₃ (fsuc fzero) fzero fzero (fsuc fzero) = refl
cert₆₃ (fsuc fzero) fzero fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc fzero) fzero (fsuc fzero) fzero = refl
cert₆₃ (fsuc fzero) fzero (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc fzero) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc fzero) fzero (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc fzero) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc fzero) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc fzero) (fsuc fzero) fzero fzero = refl
cert₆₃ (fsuc fzero) (fsuc fzero) fzero (fsuc fzero) = refl
cert₆₃ (fsuc fzero) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc fzero) (fsuc fzero) (fsuc fzero) fzero = refl
cert₆₃ (fsuc fzero) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc fzero) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc fzero) (fsuc (fsuc fzero)) fzero fzero = refl
cert₆₃ (fsuc fzero) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₆₃ (fsuc fzero) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₆₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc fzero)) fzero fzero fzero = refl
cert₆₃ (fsuc (fsuc fzero)) fzero fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc fzero)) fzero fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc fzero)) fzero (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc fzero)) fzero (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc fzero)) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero fzero = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero fzero = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) fzero fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) fzero fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) fzero (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) fzero fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

module FR₆₃ (i : Fin 13) = FlattenRows 2 (TH₆₃ i) (Hm₆₃ i) (read₆₃ i) (sel₆₃ i) (Cm₆₃ i) (cert₆₃ i)

-- 每个超平面上的张量至少 9 项
hyp₆₃ : ∀ (i : Fin 13) {r} → RankLE (Fin 2) (Pos 3) (Out 3) (TH₆₃ i) r → 9 ≤ r
hyp₆₃ i = FR₆₃.bound i

-- 覆盖表: 每个非零向量 a 都与某条候选 ω i 成比例（a 与它的第一个非零分量之比就是 μ）
go₆₃ : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →
  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₆₃ i k))))
go₆₃ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))
go₆₃ T₀ T₀ T₁ a e₀ e₁ e₂ _ = (fzero , T₁ , λ k → trans (vec-ext a T₀ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₁ T₁ (ω₆₃ fzero) refl refl refl k))
go₆₃ T₀ T₀ T₂ a e₀ e₁ e₂ _ = (fzero , T₂ , λ k → trans (vec-ext a T₀ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₀ T₂ T₂ (ω₆₃ fzero) refl refl refl k))
go₆₃ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₀ T₁ (ω₆₃ (fsuc fzero)) refl refl refl k))
go₆₃ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₁ T₁ (ω₆₃ (fsuc (fsuc fzero))) refl refl refl k))
go₆₃ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext a T₀ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₁ T₂ T₁ (ω₆₃ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₆₃ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₀ T₂ (ω₆₃ (fsuc fzero)) refl refl refl k))
go₆₃ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₁ T₂ (ω₆₃ (fsuc (fsuc (fsuc fzero)))) refl refl refl k))
go₆₃ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext a T₀ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₀ T₂ T₂ T₂ (ω₆₃ (fsuc (fsuc fzero))) refl refl refl k))
go₆₃ T₁ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₀ T₁ (ω₆₃ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₆₃ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₁ T₁ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₆₃ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ k → trans (vec-ext a T₁ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₀ T₂ T₁ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₆₃ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₀ T₁ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₆₃ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₁ T₁ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))
go₆₃ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₁ T₂ T₁ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₆₃ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₀ T₁ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₆₃ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₁ T₁ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₆₃ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ k → trans (vec-ext a T₁ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₁ T₂ T₂ T₁ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₆₃ T₂ T₀ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₀ T₂ (ω₆₃ (fsuc (fsuc (fsuc (fsuc fzero))))) refl refl refl k))
go₆₃ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₁ T₂ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) refl refl refl k))
go₆₃ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ k → trans (vec-ext a T₂ T₀ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₀ T₂ T₂ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl refl refl k))
go₆₃ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₀ T₂ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) refl refl refl k))
go₆₃ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₁ T₂ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) refl refl refl k))
go₆₃ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₁ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₁ T₂ T₂ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) refl refl refl k))
go₆₃ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₀ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₀ T₂ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) refl refl refl k))
go₆₃ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₁ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₁ T₂ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) refl refl refl k))
go₆₃ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ k → trans (vec-ext a T₂ T₂ T₂ e₀ e₁ e₂ k) (tab-eq T₂ T₂ T₂ T₂ (ω₆₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) refl refl refl k))

cov₆₃ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₆₃ i k))))
cov₆₃ a (k , hk) = go₆₃ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

-- ★ 轨道 63 上的张量至少 10 项: 一级回溯（★ bt₁）, 每个超平面至少 9 项
V₆₃-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₃) r → 10 ≤ r
V₆₃-bound r ρ =
  bt₁ T₆₃ ω₆₃ A₆₃ 9 orth₆₃ hyp₆₃ cov₆₃ fzero ((fsuc fzero) , fzero) (fzero , fzero) (λ ()) r (rank-ix B₆₃ ρ)
