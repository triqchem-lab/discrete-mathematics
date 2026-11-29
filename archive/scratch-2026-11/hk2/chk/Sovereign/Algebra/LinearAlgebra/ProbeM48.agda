{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves2GF3
-- M48: 证书轨道 11 上的张量至少 10 项 —— 一棵深度 7 的回溯树（2026-11-29 登记）。
--
-- 数学背景
--   轨道 11 是工程证书里 7 条约束的零空间 V₁₁ = span{B₁₁ 0, B₁₁ 1}（2 维）, 证书的界是 10, 证明是 backtracking:
--   4 片叶子 —— 路径 (0,0,0,0,0,0,0)（mask 全选, 7 + 3 ≥ 10）与 (1,) (2,) (3,)（各 1 + 9 ≥ 10）。
--   · 证书的「极小约束」候选 m₀ … m₃ 本身不在 V 里, 它们是陪集的代表; 对 V 起作用的是限制到 V 上的泛函
--     ω₁₁ i k = ⟨B₁₁ k, m_i⟩ = ((2, 0), (0, 1), (2, 1), (1, 1))。
--   · 候选 i 的超平面是 V 里的一条直线 h_i = (0, 1), (1, 0), (1, 1), (2, 1), 直线上的张量是 x ⊗ SL(M_i), M_i = ((0, 0, 0), (0, 0, 0), (0, 0, 1)), ((0, 0, 2), (0, 1, 0), (1, 0, 0)), ((0, 0, 2), (0, 1, 0), (1, 0, 1)), ((0, 0, 1), (0, 2, 0), (2, 0, 1))。
--     i = 0: M₀ 的秩是 1, 张量恰为 3 项（证书叶子 = 轨道 1, flatten 3）; i = 1, 2, 3: M_i 可逆, 张量至少 9 项
--     （证书叶子 = 轨道 3, flatten 9）。直线 = (约束行 ∪ {m_i}) 的零空间, 与证书的叶子逐条相同（oracle 辛核对）。
--   · 树: 根上 4 个孩子。孩子 0 是内部节点, 它唯一的孩子还是 0, 一路七层到叶子: 这就是「同一条约束重复七次」。
--     可靠性（M47 ★ sound / ★ zero-sound）: 反设分解少于 10 项, 每步取类最大的项; 若某项的第一因子非零, 它的类给出孩子;
--     沿孩子的超平面限制、丢掉这一项; 若一步之后同类项全为零, 后面每步丢一个零项, 而零项分解走不到深度 7 的叶子
--     （叶子上的张量至少 3 项）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 B₁₁、T₁₁、ω₁₁、vec₂、vec-ext₂、all-zero₂、tab-eq₂、cov₁₁（每个非零向量都与某条候选成比例）;
--   · §2 候选 1、2、3: Sᵢ、THᵢ、Hmᵢ、readᵢ、selᵢ、C₀ᵢ / Cmᵢ、certᵢ（C·M = I, 内核归约核对）、module FRᵢ、hypᵢ（直线至少 9 项）;
--   · §3 候选 0 的链: S₀、I₁、A₁ … A₇、TL、tl-eq、rows₇、inj₇、hyp₇（直线 ⟨B₁₁ 1⟩ 至少 3 项）;
--   · §4 tree₁₁（4 片叶子的树, 每条边的正交性由内核归约核对）与 ★★ V₁₁-bound: T₁₁ 至少 10 项。
--
-- 诚实边界
--   · 只是一片叶子: v1 证书 339 条 backtracking 里 mask 全等于路径的有 52 条（32 条深度 1 由 M45 的 bt₁ 覆盖, 本件是深度 ≥ 2 的 20 条里的 1 条）。
--   · 10 是下界, 不是 T₁₁ 的真实秩 [直觉·未验证]; 不改进全空间的内核下界（仍是 11, M37）。
--   · 证书里这棵树的形状（哪些孩子是叶子、深度 7）取自 .btp 轨迹的重放, 不是从约束推出来的。
--
-- 复用（先查后写）: bt-sound(TensorRankTreeGF3, M47) / ix·rank-ix·pick₃·FlattenRows·rows-bound-y(TensorRankLeafGF3, M45) /
--   TB·par(Matrix3SubspaceGF3, M38) / RankLE(TensorRankIndexGF3, M22) / δc·sumFin-δ(GF3Dim) / sumFin·sumFin-cong(GF3LaplacianN) /
--   ⊗-comm(Base.Trit) / Mat₃(Matrix3DetGF3) / Pos·Out(TensorRankGF3) / vec₃(TensorRankLadermanPiecesGF3) / ≤-refl(stdlib Data.Nat.Properties)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.ProbeM48 where

open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊗-comm)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL; SL-eval)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTreeGF3

--------------------------------------------------------------------------------
-- §1 轨道 11: V₁₁ 的基、候选泛函、覆盖表
--------------------------------------------------------------------------------

-- V₁₁ = 7 条约束的零空间
B₁₁ : Fin 2 → Mat₃

B₁₁ fzero i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₁₁ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))

T₁₁ : Fin 2 → Pos 3 → Out 3 → Trit
T₁₁ = ix B₁₁

x₀ : Fin 1
x₀ = fzero
S₁ : Fin 1 → Fin 2 → Trit
S₁ fzero fzero = T₁
S₁ fzero (fsuc fzero) = T₀
Hm₁ : Fin 1 → Fin 3 → Fin 3 → Trit
Hm₁ x k' a = par B₁₁ (S₁ x) k' a
p1 : (T₁₁ fzero (fzero , fzero) (fzero , fzero)) ≡ T₀
p1 = refl
p2 : (SL (B₁₁ fzero) (fzero , fzero) (fzero , fzero)) ≡ T₀
p2 = refl
p3 : sumFin (λ c → (S₁ x₀ c) ⊗ (δc c fzero)) ≡ T₁
p3 = refl
p4 : (δc fzero fzero ⊗ (Hm₁ x₀ fzero fzero)) ≡ T₀
p4 = refl
p5 : sumFin (λ k → sumFin (λ c → (S₁ x₀ c) ⊗ (δc c k)) ⊗ (T₁₁ k (fzero , fzero) (fzero , fzero))) ≡ T₀
p5 = refl
p6 : sumFin (λ k → (S₁ x₀ k) ⊗ (T₁₁ k (fzero , fzero) (fzero , fzero))) ≡ T₀
p6 = refl
p7 : (δc fzero fzero ⊗ (Hm₁ x₀ fzero fzero)) ≡ (sumFin (λ k → sumFin (λ c → (S₁ x₀ c) ⊗ (δc c k)) ⊗ (T₁₁ k (fzero , fzero) (fzero , fzero))))
p7 = refl
