{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves2GF3
-- M48: 证书轨道 11 上的张量至少 10 项 —— 一棵深度 7 的回溯树（2026-11-29 登记）。
--
-- 数学背景
--   轨道 11 是工程证书里 7 条约束的零空间 V₁₁ = span{B₁₁ 0, B₁₁ 1}（2 维）, 证书的界是 10, 证明是 backtracking:
--   4 片叶子 —— 路径 (0,0,0,0,0,0,0)（mask 全选, 7 + 3 ≥ 10）与 (1,) (2,) (3,)（各 1 + 9 ≥ 10）。
--   · 证书的「极小约束」候选 m₀ … m₃ 本身不在 V 里, 它们是陪集的代表; 对 V 起作用的是限制到 V 上的泛函
--     ω₁₁ i k = ⟨B₁₁ k, m_i⟩ = ((2, 0), (0, 1), (2, 1), (1, 1))。
--   · 候选 i 的超平面是 V 里的一条直线 h_i = (0, 1), (1, 0), (1, 1), (2, 1), 直线上的张量是 x ⊗ SL(M_i), M_i = ((0, 0, 0), (0, 0, 0), (0, 0, 1)), ((0, 0, 2), (0, 1, 0), (1, 0, 0)), ((0, 0, 2), (0, 1, 0), (1, 0, 1)), ((0, 0, 1), (0, 2, 0), (2, 0, 1))。
--     i = 0: M₀ = E₂₂ 的秩是 1, 张量至少 3 项（hyp₇; 证书叶子 = 轨道 1, flatten 3; 「恰为 3 项」[直觉·未验证: M39 里 E₀₀ 的 3 项切片分解可以搬过来, 本件没有做]）;
--     i = 1, 2, 3: M_i 可逆, 张量至少 9 项（hyp₁ hyp₂ hyp₃; 证书叶子 = 轨道 3, flatten 9）。
--     直线 = (约束行 ∪ {m_i}) 的零空间, 与证书的叶子逐条相同（oracle 辛(4) 重放 .btp 轨迹核对）。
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
--   toℕ(Data.Fin) / Data.Nat.Base.suc / ⊗-comm(Base.Trit) / Mat₃(Matrix3DetGF3) / Pos·Out(TensorRankGF3) / vec₃(TensorRankLadermanPiecesGF3) / ≤-refl(stdlib Data.Nat.Properties)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves2GF3 where

open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s)
open import Data.Nat.Base
open import Data.Fin using (toℕ)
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

-- 两点查表小引理（M45 的三点版本的二维版）
vec₂ : Trit → Trit → Fin 2 → Trit
vec₂ x₀ x₁ fzero = x₀
vec₂ x₀ x₁ (fsuc fzero) = x₁

vec-ext₂ : ∀ (a : Fin 2 → Trit) (a₀ a₁ : Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ → ∀ (k : Fin 2) → (a k) ≡ (vec₂ a₀ a₁ k)
vec-ext₂ a a₀ a₁ e₀ e₁ fzero = e₀
vec-ext₂ a a₀ a₁ e₀ e₁ (fsuc fzero) = e₁

all-zero₂ : ∀ (a : Fin 2 → Trit) → (a fzero) ≡ T₀ → (a (fsuc fzero)) ≡ T₀ → ∀ (k : Fin 2) → (a k) ≡ T₀
all-zero₂ a e₀ e₁ fzero = e₀
all-zero₂ a e₀ e₁ (fsuc fzero) = e₁

tab-eq₂ : ∀ (a₀ a₁ μ : Trit) (w : Fin 2 → Trit) → (a₀ ≡ (μ ⊗ (w fzero))) → (a₁ ≡ (μ ⊗ (w (fsuc fzero)))) →
  ∀ (k : Fin 2) → (vec₂ a₀ a₁ k) ≡ (μ ⊗ (w k))
tab-eq₂ a₀ a₁ μ w e₀ e₁ fzero = e₀
tab-eq₂ a₀ a₁ μ w e₀ e₁ (fsuc fzero) = e₁

-- 候选限制到 V₁₁ 上的泛函（证书候选的次序）
ω₁₁ : Fin 4 → Fin 2 → Trit
ω₁₁ fzero = vec₂ T₂ T₀
ω₁₁ (fsuc fzero) = vec₂ T₀ T₁
ω₁₁ (fsuc (fsuc fzero)) = vec₂ T₂ T₁
ω₁₁ (fsuc (fsuc (fsuc fzero))) = vec₂ T₁ T₁

-- 覆盖表: 8 个非零向量各自与哪条候选成比例
go₁₁ : (a₀ a₁ : Trit) → ∀ (a : Fin 2 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₁ i k))))
go₁₁ T₀ T₀ a e₀ e₁ (k , hk) = ⊥-elim (hk (all-zero₂ a e₀ e₁ k))
go₁₁ T₀ T₁ a e₀ e₁ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext₂ a T₀ T₁ e₀ e₁ k) (tab-eq₂ T₀ T₁ T₁ (ω₁₁ (fsuc fzero)) refl refl k))
go₁₁ T₀ T₂ a e₀ e₁ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext₂ a T₀ T₂ e₀ e₁ k) (tab-eq₂ T₀ T₂ T₂ (ω₁₁ (fsuc fzero)) refl refl k))
go₁₁ T₁ T₀ a e₀ e₁ _ = (fzero , T₂ , λ k → trans (vec-ext₂ a T₁ T₀ e₀ e₁ k) (tab-eq₂ T₁ T₀ T₂ (ω₁₁ fzero) refl refl k))
go₁₁ T₁ T₁ a e₀ e₁ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext₂ a T₁ T₁ e₀ e₁ k) (tab-eq₂ T₁ T₁ T₁ (ω₁₁ (fsuc (fsuc (fsuc fzero)))) refl refl k))
go₁₁ T₁ T₂ a e₀ e₁ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext₂ a T₁ T₂ e₀ e₁ k) (tab-eq₂ T₁ T₂ T₂ (ω₁₁ (fsuc (fsuc fzero))) refl refl k))
go₁₁ T₂ T₀ a e₀ e₁ _ = (fzero , T₁ , λ k → trans (vec-ext₂ a T₂ T₀ e₀ e₁ k) (tab-eq₂ T₂ T₀ T₁ (ω₁₁ fzero) refl refl k))
go₁₁ T₂ T₁ a e₀ e₁ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext₂ a T₂ T₁ e₀ e₁ k) (tab-eq₂ T₂ T₁ T₁ (ω₁₁ (fsuc (fsuc fzero))) refl refl k))
go₁₁ T₂ T₂ a e₀ e₁ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext₂ a T₂ T₂ e₀ e₁ k) (tab-eq₂ T₂ T₂ T₂ (ω₁₁ (fsuc (fsuc (fsuc fzero)))) refl refl k))

cov₁₁ : ∀ (a : Fin 2 → Trit) → Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₁ i k))))
cov₁₁ a (k , hk) = go₁₁ (a fzero) (a (fsuc fzero)) a refl refl (k , hk)

--------------------------------------------------------------------------------
-- §2 候选 1、2、3: 直线上的张量至少 9 项（展平证书）
--------------------------------------------------------------------------------

x₀ : Fin 1
x₀ = fzero
y₀ y₁ y₂ : Fin 3
y₀ = fzero
y₁ = fsuc fzero
y₂ = fsuc (fsuc fzero)

-- 候选 1: 直线 h = (1, 0)（M45 的 FlattenRows, e = 1）
S₁ : Fin 1 → Fin 2 → Trit
S₁ fzero fzero = T₁
S₁ fzero (fsuc fzero) = T₀

TH₁ : Fin 1 → Pos 3 → Out 3 → Trit
TH₁ x y z = sumFin (λ k → sumFin (λ c → (S₁ x c) ⊗ (δc c k)) ⊗ (T₁₁ k y z))

Hm₁ : Fin 1 → Fin 3 → Fin 3 → Trit
Hm₁ x k' a = par B₁₁ (S₁ x) k' a

-- 读法（闭项, 由内核归约核对）
read₁ : ∀ (x : Fin 1) (a b k' k : Fin 3) → (TH₁ x (a , b) (k' , k)) ≡ ((δc b k) ⊗ (Hm₁ x k' a))
read₁ fzero fzero fzero fzero fzero = refl
read₁ fzero fzero fzero fzero (fsuc fzero) = refl
read₁ fzero fzero fzero fzero (fsuc (fsuc fzero)) = refl
read₁ fzero fzero fzero (fsuc fzero) fzero = refl
read₁ fzero fzero fzero (fsuc fzero) (fsuc fzero) = refl
read₁ fzero fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₁ fzero fzero fzero (fsuc (fsuc fzero)) fzero = refl
read₁ fzero fzero fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₁ fzero fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₁ fzero fzero (fsuc fzero) fzero fzero = refl
read₁ fzero fzero (fsuc fzero) fzero (fsuc fzero) = refl
read₁ fzero fzero (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
read₁ fzero fzero (fsuc fzero) (fsuc fzero) fzero = refl
read₁ fzero fzero (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
read₁ fzero fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₁ fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
read₁ fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₁ fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₁ fzero fzero (fsuc (fsuc fzero)) fzero fzero = refl
read₁ fzero fzero (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
read₁ fzero fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
read₁ fzero fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
read₁ fzero fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
read₁ fzero fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₁ fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
read₁ fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₁ fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc fzero) fzero fzero fzero = refl
read₁ fzero (fsuc fzero) fzero fzero (fsuc fzero) = refl
read₁ fzero (fsuc fzero) fzero fzero (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc fzero) fzero (fsuc fzero) fzero = refl
read₁ fzero (fsuc fzero) fzero (fsuc fzero) (fsuc fzero) = refl
read₁ fzero (fsuc fzero) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc fzero) fzero (fsuc (fsuc fzero)) fzero = refl
read₁ fzero (fsuc fzero) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₁ fzero (fsuc fzero) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc fzero) (fsuc fzero) fzero fzero = refl
read₁ fzero (fsuc fzero) (fsuc fzero) fzero (fsuc fzero) = refl
read₁ fzero (fsuc fzero) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc fzero) (fsuc fzero) (fsuc fzero) fzero = refl
read₁ fzero (fsuc fzero) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
read₁ fzero (fsuc fzero) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
read₁ fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₁ fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero fzero = refl
read₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
read₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
read₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
read₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
read₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc (fsuc fzero)) fzero fzero fzero = refl
read₁ fzero (fsuc (fsuc fzero)) fzero fzero (fsuc fzero) = refl
read₁ fzero (fsuc (fsuc fzero)) fzero fzero (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc (fsuc fzero)) fzero (fsuc fzero) fzero = refl
read₁ fzero (fsuc (fsuc fzero)) fzero (fsuc fzero) (fsuc fzero) = refl
read₁ fzero (fsuc (fsuc fzero)) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) fzero = refl
read₁ fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₁ fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero fzero = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero (fsuc fzero) = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) fzero = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero fzero = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

sel₁ : Fin 3 → Fin 3 → Fin 1 × Fin 3
sel₁ k₀ = pick₃ (x₀ , y₀) (x₀ , y₁) (x₀ , y₂)

-- 逆矩阵的行
C₀₁ : Fin 3 → Fin 3 → Trit
C₀₁ fzero = vec₃ T₀ T₀ T₁
C₀₁ (fsuc fzero) = vec₃ T₀ T₁ T₀
C₀₁ (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₀

Cm₁ : Fin 3 → Fin 3 → Fin 3 → Trit
Cm₁ k₀ = C₀₁

-- 证书: C·M = I（闭项, 由内核归约核对）
cert₁ : ∀ (k₀ q a' : Fin 3) →
  sumFin (λ r → (Cm₁ k₀ q r) ⊗ (Hm₁ (proj₁ (sel₁ k₀ r)) (proj₂ (sel₁ k₀ r)) a')) ≡ (δc q a')
cert₁ fzero fzero fzero = refl
cert₁ fzero fzero (fsuc fzero) = refl
cert₁ fzero fzero (fsuc (fsuc fzero)) = refl
cert₁ fzero (fsuc fzero) fzero = refl
cert₁ fzero (fsuc fzero) (fsuc fzero) = refl
cert₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₁ fzero (fsuc (fsuc fzero)) fzero = refl
cert₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₁ (fsuc fzero) fzero fzero = refl
cert₁ (fsuc fzero) fzero (fsuc fzero) = refl
cert₁ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₁ (fsuc fzero) (fsuc fzero) fzero = refl
cert₁ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₁ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₁ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₁ (fsuc (fsuc fzero)) fzero fzero = refl
cert₁ (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₁ (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₁ (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₁ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₁ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

module FR₁ = FlattenRows 1 TH₁ Hm₁ read₁ sel₁ Cm₁ cert₁

hyp₁ : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) TH₁ r → 9 ≤ r
hyp₁ = FR₁.bound

-- 候选 2: 直线 h = (1, 1)（M45 的 FlattenRows, e = 1）
S₂ : Fin 1 → Fin 2 → Trit
S₂ fzero fzero = T₁
S₂ fzero (fsuc fzero) = T₁

TH₂ : Fin 1 → Pos 3 → Out 3 → Trit
TH₂ x y z = sumFin (λ k → sumFin (λ c → (S₂ x c) ⊗ (δc c k)) ⊗ (T₁₁ k y z))

Hm₂ : Fin 1 → Fin 3 → Fin 3 → Trit
Hm₂ x k' a = par B₁₁ (S₂ x) k' a

-- 读法（闭项, 由内核归约核对）
read₂ : ∀ (x : Fin 1) (a b k' k : Fin 3) → (TH₂ x (a , b) (k' , k)) ≡ ((δc b k) ⊗ (Hm₂ x k' a))
read₂ fzero fzero fzero fzero fzero = refl
read₂ fzero fzero fzero fzero (fsuc fzero) = refl
read₂ fzero fzero fzero fzero (fsuc (fsuc fzero)) = refl
read₂ fzero fzero fzero (fsuc fzero) fzero = refl
read₂ fzero fzero fzero (fsuc fzero) (fsuc fzero) = refl
read₂ fzero fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₂ fzero fzero fzero (fsuc (fsuc fzero)) fzero = refl
read₂ fzero fzero fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₂ fzero fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₂ fzero fzero (fsuc fzero) fzero fzero = refl
read₂ fzero fzero (fsuc fzero) fzero (fsuc fzero) = refl
read₂ fzero fzero (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
read₂ fzero fzero (fsuc fzero) (fsuc fzero) fzero = refl
read₂ fzero fzero (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
read₂ fzero fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₂ fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
read₂ fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₂ fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₂ fzero fzero (fsuc (fsuc fzero)) fzero fzero = refl
read₂ fzero fzero (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
read₂ fzero fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
read₂ fzero fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
read₂ fzero fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
read₂ fzero fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₂ fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
read₂ fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₂ fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc fzero) fzero fzero fzero = refl
read₂ fzero (fsuc fzero) fzero fzero (fsuc fzero) = refl
read₂ fzero (fsuc fzero) fzero fzero (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc fzero) fzero (fsuc fzero) fzero = refl
read₂ fzero (fsuc fzero) fzero (fsuc fzero) (fsuc fzero) = refl
read₂ fzero (fsuc fzero) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc fzero) fzero (fsuc (fsuc fzero)) fzero = refl
read₂ fzero (fsuc fzero) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₂ fzero (fsuc fzero) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc fzero) (fsuc fzero) fzero fzero = refl
read₂ fzero (fsuc fzero) (fsuc fzero) fzero (fsuc fzero) = refl
read₂ fzero (fsuc fzero) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc fzero) (fsuc fzero) (fsuc fzero) fzero = refl
read₂ fzero (fsuc fzero) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
read₂ fzero (fsuc fzero) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
read₂ fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₂ fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero fzero = refl
read₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
read₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
read₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
read₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
read₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc (fsuc fzero)) fzero fzero fzero = refl
read₂ fzero (fsuc (fsuc fzero)) fzero fzero (fsuc fzero) = refl
read₂ fzero (fsuc (fsuc fzero)) fzero fzero (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc (fsuc fzero)) fzero (fsuc fzero) fzero = refl
read₂ fzero (fsuc (fsuc fzero)) fzero (fsuc fzero) (fsuc fzero) = refl
read₂ fzero (fsuc (fsuc fzero)) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) fzero = refl
read₂ fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₂ fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero fzero = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero (fsuc fzero) = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) fzero = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero fzero = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

sel₂ : Fin 3 → Fin 3 → Fin 1 × Fin 3
sel₂ k₀ = pick₃ (x₀ , y₀) (x₀ , y₁) (x₀ , y₂)

-- 逆矩阵的行
C₀₂ : Fin 3 → Fin 3 → Trit
C₀₂ fzero = vec₃ T₁ T₀ T₁
C₀₂ (fsuc fzero) = vec₃ T₀ T₁ T₀
C₀₂ (fsuc (fsuc fzero)) = vec₃ T₂ T₀ T₀

Cm₂ : Fin 3 → Fin 3 → Fin 3 → Trit
Cm₂ k₀ = C₀₂

-- 证书: C·M = I（闭项, 由内核归约核对）
cert₂ : ∀ (k₀ q a' : Fin 3) →
  sumFin (λ r → (Cm₂ k₀ q r) ⊗ (Hm₂ (proj₁ (sel₂ k₀ r)) (proj₂ (sel₂ k₀ r)) a')) ≡ (δc q a')
cert₂ fzero fzero fzero = refl
cert₂ fzero fzero (fsuc fzero) = refl
cert₂ fzero fzero (fsuc (fsuc fzero)) = refl
cert₂ fzero (fsuc fzero) fzero = refl
cert₂ fzero (fsuc fzero) (fsuc fzero) = refl
cert₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂ fzero (fsuc (fsuc fzero)) fzero = refl
cert₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂ (fsuc fzero) fzero fzero = refl
cert₂ (fsuc fzero) fzero (fsuc fzero) = refl
cert₂ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₂ (fsuc fzero) (fsuc fzero) fzero = refl
cert₂ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₂ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂ (fsuc (fsuc fzero)) fzero fzero = refl
cert₂ (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₂ (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₂ (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₂ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₂ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₂ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

module FR₂ = FlattenRows 1 TH₂ Hm₂ read₂ sel₂ Cm₂ cert₂

hyp₂ : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) TH₂ r → 9 ≤ r
hyp₂ = FR₂.bound

-- 候选 3: 直线 h = (2, 1)（M45 的 FlattenRows, e = 1）
S₃ : Fin 1 → Fin 2 → Trit
S₃ fzero fzero = T₂
S₃ fzero (fsuc fzero) = T₁

TH₃ : Fin 1 → Pos 3 → Out 3 → Trit
TH₃ x y z = sumFin (λ k → sumFin (λ c → (S₃ x c) ⊗ (δc c k)) ⊗ (T₁₁ k y z))

Hm₃ : Fin 1 → Fin 3 → Fin 3 → Trit
Hm₃ x k' a = par B₁₁ (S₃ x) k' a

-- 读法（闭项, 由内核归约核对）
read₃ : ∀ (x : Fin 1) (a b k' k : Fin 3) → (TH₃ x (a , b) (k' , k)) ≡ ((δc b k) ⊗ (Hm₃ x k' a))
read₃ fzero fzero fzero fzero fzero = refl
read₃ fzero fzero fzero fzero (fsuc fzero) = refl
read₃ fzero fzero fzero fzero (fsuc (fsuc fzero)) = refl
read₃ fzero fzero fzero (fsuc fzero) fzero = refl
read₃ fzero fzero fzero (fsuc fzero) (fsuc fzero) = refl
read₃ fzero fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₃ fzero fzero fzero (fsuc (fsuc fzero)) fzero = refl
read₃ fzero fzero fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₃ fzero fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₃ fzero fzero (fsuc fzero) fzero fzero = refl
read₃ fzero fzero (fsuc fzero) fzero (fsuc fzero) = refl
read₃ fzero fzero (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
read₃ fzero fzero (fsuc fzero) (fsuc fzero) fzero = refl
read₃ fzero fzero (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
read₃ fzero fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₃ fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
read₃ fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₃ fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₃ fzero fzero (fsuc (fsuc fzero)) fzero fzero = refl
read₃ fzero fzero (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
read₃ fzero fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
read₃ fzero fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
read₃ fzero fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
read₃ fzero fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₃ fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
read₃ fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₃ fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc fzero) fzero fzero fzero = refl
read₃ fzero (fsuc fzero) fzero fzero (fsuc fzero) = refl
read₃ fzero (fsuc fzero) fzero fzero (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc fzero) fzero (fsuc fzero) fzero = refl
read₃ fzero (fsuc fzero) fzero (fsuc fzero) (fsuc fzero) = refl
read₃ fzero (fsuc fzero) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc fzero) fzero (fsuc (fsuc fzero)) fzero = refl
read₃ fzero (fsuc fzero) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₃ fzero (fsuc fzero) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc fzero) (fsuc fzero) fzero fzero = refl
read₃ fzero (fsuc fzero) (fsuc fzero) fzero (fsuc fzero) = refl
read₃ fzero (fsuc fzero) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc fzero) (fsuc fzero) (fsuc fzero) fzero = refl
read₃ fzero (fsuc fzero) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
read₃ fzero (fsuc fzero) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
read₃ fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₃ fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero fzero = refl
read₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
read₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
read₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
read₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
read₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc (fsuc fzero)) fzero fzero fzero = refl
read₃ fzero (fsuc (fsuc fzero)) fzero fzero (fsuc fzero) = refl
read₃ fzero (fsuc (fsuc fzero)) fzero fzero (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc (fsuc fzero)) fzero (fsuc fzero) fzero = refl
read₃ fzero (fsuc (fsuc fzero)) fzero (fsuc fzero) (fsuc fzero) = refl
read₃ fzero (fsuc (fsuc fzero)) fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) fzero = refl
read₃ fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₃ fzero (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero fzero = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero (fsuc fzero) = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) fzero = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero fzero = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
read₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

sel₃ : Fin 3 → Fin 3 → Fin 1 × Fin 3
sel₃ k₀ = pick₃ (x₀ , y₀) (x₀ , y₁) (x₀ , y₂)

-- 逆矩阵的行
C₀₃ : Fin 3 → Fin 3 → Trit
C₀₃ fzero = vec₃ T₁ T₀ T₂
C₀₃ (fsuc fzero) = vec₃ T₀ T₂ T₀
C₀₃ (fsuc (fsuc fzero)) = vec₃ T₁ T₀ T₀

Cm₃ : Fin 3 → Fin 3 → Fin 3 → Trit
Cm₃ k₀ = C₀₃

-- 证书: C·M = I（闭项, 由内核归约核对）
cert₃ : ∀ (k₀ q a' : Fin 3) →
  sumFin (λ r → (Cm₃ k₀ q r) ⊗ (Hm₃ (proj₁ (sel₃ k₀ r)) (proj₂ (sel₃ k₀ r)) a')) ≡ (δc q a')
cert₃ fzero fzero fzero = refl
cert₃ fzero fzero (fsuc fzero) = refl
cert₃ fzero fzero (fsuc (fsuc fzero)) = refl
cert₃ fzero (fsuc fzero) fzero = refl
cert₃ fzero (fsuc fzero) (fsuc fzero) = refl
cert₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₃ fzero (fsuc (fsuc fzero)) fzero = refl
cert₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₃ (fsuc fzero) fzero fzero = refl
cert₃ (fsuc fzero) fzero (fsuc fzero) = refl
cert₃ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
cert₃ (fsuc fzero) (fsuc fzero) fzero = refl
cert₃ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
cert₃ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₃ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
cert₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₃ (fsuc (fsuc fzero)) fzero fzero = refl
cert₃ (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
cert₃ (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
cert₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
cert₃ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
cert₃ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
cert₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

module FR₃ = FlattenRows 1 TH₃ Hm₃ read₃ sel₃ Cm₃ cert₃

hyp₃ : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) TH₃ r → 9 ≤ r
hyp₃ = FR₃.bound

--------------------------------------------------------------------------------
-- §3 候选 0: 直线 ⟨B₁₁ 1⟩ 上的张量至少 3 项
--------------------------------------------------------------------------------

-- 一步限制矩阵: 候选 0 的直线 h = (0, 1); 之后每层都是同一条直线, 限制矩阵是 1×1 的单位矩阵
S₀ : Fin 1 → Fin 2 → Trit
S₀ fzero fzero = T₀
S₀ fzero (fsuc fzero) = T₁

I₁ : Fin 1 → Fin 1 → Trit
I₁ fzero fzero = T₁

-- 上界是 1 时, 下标 fsuc i″ 不可能: 奇迹模式在这里不可靠（--cubical 下覆盖检查不往下展开）, 写成函数
no-s≤0 : ∀ m → Data.Nat.Base.suc m ≤ zero → ⊥
no-s≤0 m ()

no-lt₁ : ∀ (i″ : Fin 3) → (toℕ (fsuc i″)) < 1 → ⊥
no-lt₁ i″ (s≤s h) = no-s≤0 _ h

-- 各层节点的基（原坐标 = V₁₁ 的基的坐标）
A₁ : Fin 1 → Fin 2 → Trit
A₁ c′ k = sumFin (λ c → (S₀ c′ c) ⊗ (δc c k))

A₂ : Fin 1 → Fin 2 → Trit
A₂ c′ k = sumFin (λ c → (I₁ c′ c) ⊗ (A₁ c k))

A₃ : Fin 1 → Fin 2 → Trit
A₃ c′ k = sumFin (λ c → (I₁ c′ c) ⊗ (A₂ c k))

A₄ : Fin 1 → Fin 2 → Trit
A₄ c′ k = sumFin (λ c → (I₁ c′ c) ⊗ (A₃ c k))

A₅ : Fin 1 → Fin 2 → Trit
A₅ c′ k = sumFin (λ c → (I₁ c′ c) ⊗ (A₄ c k))

A₆ : Fin 1 → Fin 2 → Trit
A₆ c′ k = sumFin (λ c → (I₁ c′ c) ⊗ (A₅ c k))

A₇ : Fin 1 → Fin 2 → Trit
A₇ c′ k = sumFin (λ c → (I₁ c′ c) ⊗ (A₆ c k))

-- 深度 7 的叶子上的张量
TL : Fin 1 → Pos 3 → Out 3 → Trit
TL c y z = sumFin (λ k → (A₇ c k) ⊗ (T₁₁ k y z))

-- 沿第二变元取第 2 行的三条: 值是 [j = j′]（闭项, 由内核归约核对）
tl-eq : ∀ (j j′ : Fin 3) → (TL x₀ (fsuc (fsuc fzero) , j) (fsuc (fsuc fzero) , j′)) ≡ (δc j′ j)
tl-eq fzero fzero = refl
tl-eq fzero (fsuc fzero) = refl
tl-eq fzero (fsuc (fsuc fzero)) = refl
tl-eq (fsuc fzero) fzero = refl
tl-eq (fsuc fzero) (fsuc fzero) = refl
tl-eq (fsuc fzero) (fsuc (fsuc fzero)) = refl
tl-eq (fsuc (fsuc fzero)) fzero = refl
tl-eq (fsuc (fsuc fzero)) (fsuc fzero) = refl
tl-eq (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

rows₇ : Fin 3 → Pos 3
rows₇ j = (fsuc (fsuc fzero) , j)

-- 取第 0 个点与第 j′ 列: 三个值是 [j = j′], 和就是 κ j′
sum-eq : ∀ (κ : Fin 3 → Trit) (j′ : Fin 3) →
  sumFin (λ j → (κ j) ⊗ (TL x₀ (rows₇ j) (fsuc (fsuc fzero) , j′))) ≡ (κ j′)
sum-eq κ j′ =
  trans (sumFin-cong (λ j → trans (cong (λ q → (κ j) ⊗ q) (tl-eq j j′)) (⊗-comm (κ j) (δc j′ j))))
        (sumFin-δ (λ j → κ j) j′)

inj₇ : ∀ (κ : Fin 3 → Trit) → (∀ (x : Fin 1) (z : Out 3) → sumFin (λ j → (κ j) ⊗ (TL x (rows₇ j) z)) ≡ T₀) →
  ∀ j′ → (κ j′) ≡ T₀
inj₇ κ h j′ = trans (sym (sum-eq κ j′)) (h x₀ (fsuc (fsuc fzero) , j′))

hyp₇ : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) TL r → 3 ≤ r
hyp₇ ρ = rows-bound-y TL ρ rows₇ inj₇

--------------------------------------------------------------------------------
-- §4 树与主定理
--------------------------------------------------------------------------------

-- 叶子（深度 7）
nd₇ : BT 4 10 2 ω₁₁ (Pos 3) (Out 3) T₁₁ 7 1 A₇ 1
nd₇ = leaf 3 ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))) hyp₇ ≤-refl

-- 内部节点（深度 6）: 唯一的孩子还是候选 0
nd₆ : BT 4 10 2 ω₁₁ (Pos 3) (Out 3) T₁₁ 6 1 A₆ 1
nd₆ = node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))) (λ { fzero _ → 1 , I₁ , (λ { fzero → refl }) , nd₇ ; (fsuc i″) h → ⊥-elim (no-lt₁ i″ h) })

-- 内部节点（深度 5）: 唯一的孩子还是候选 0
nd₅ : BT 4 10 2 ω₁₁ (Pos 3) (Out 3) T₁₁ 5 1 A₅ 1
nd₅ = node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))) (λ { fzero _ → 1 , I₁ , (λ { fzero → refl }) , nd₆ ; (fsuc i″) h → ⊥-elim (no-lt₁ i″ h) })

-- 内部节点（深度 4）: 唯一的孩子还是候选 0
nd₄ : BT 4 10 2 ω₁₁ (Pos 3) (Out 3) T₁₁ 4 1 A₄ 1
nd₄ = node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))) (λ { fzero _ → 1 , I₁ , (λ { fzero → refl }) , nd₅ ; (fsuc i″) h → ⊥-elim (no-lt₁ i″ h) })

-- 内部节点（深度 3）: 唯一的孩子还是候选 0
nd₃ : BT 4 10 2 ω₁₁ (Pos 3) (Out 3) T₁₁ 3 1 A₃ 1
nd₃ = node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))) (λ { fzero _ → 1 , I₁ , (λ { fzero → refl }) , nd₄ ; (fsuc i″) h → ⊥-elim (no-lt₁ i″ h) })

-- 内部节点（深度 2）: 唯一的孩子还是候选 0
nd₂ : BT 4 10 2 ω₁₁ (Pos 3) (Out 3) T₁₁ 2 1 A₂ 1
nd₂ = node ((s≤s (s≤s (s≤s (s≤s z≤n))))) (λ { fzero _ → 1 , I₁ , (λ { fzero → refl }) , nd₃ ; (fsuc i″) h → ⊥-elim (no-lt₁ i″ h) })

-- 内部节点（深度 1）: 唯一的孩子还是候选 0
nd₁ : BT 4 10 2 ω₁₁ (Pos 3) (Out 3) T₁₁ 1 1 A₁ 1
nd₁ = node ((s≤s (s≤s (s≤s z≤n)))) (λ { fzero _ → 1 , I₁ , (λ { fzero → refl }) , nd₂ ; (fsuc i″) h → ⊥-elim (no-lt₁ i″ h) })

-- 根: 4 个孩子。孩子 0 是内部节点, 其余三个是叶子
tree₁₁ : BT 4 10 2 ω₁₁ (Pos 3) (Out 3) T₁₁ zero 2 (λ c k → δc c k) 4
tree₁₁ =
  node ((s≤s (s≤s z≤n)))
    (λ { fzero _ → 1 , S₀ , (λ { fzero → refl }) , nd₁
     ; (fsuc fzero) _ → 1 , S₁ , (λ { fzero → refl }) , leaf 9 ((s≤s (s≤s z≤n))) hyp₁ ≤-refl
     ; (fsuc (fsuc fzero)) _ → 1 , S₂ , (λ { fzero → refl }) , leaf 9 ((s≤s (s≤s z≤n))) hyp₂ ≤-refl
     ; (fsuc (fsuc (fsuc fzero))) _ → 1 , S₃ , (λ { fzero → refl }) , leaf 9 ((s≤s (s≤s z≤n))) hyp₃ ≤-refl
     })

-- ★★ 轨道 11 上的张量至少 10 项
V₁₁-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₁) r → 10 ≤ r
V₁₁-bound r ρ = bt-sound ω₁₁ (Pos 3) (Out 3) T₁₁ fzero cov₁₁ tree₁₁ r (rank-ix B₁₁ ρ)
