{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3
-- M41（F-T7s）: 3×3 上 forced product 的试验田 —— 证书轨道 5 上的张量至少 9 项（2026-11-28 登记）。
--
-- 数学背景
--   立项书 F-T7s: 测一片「强叶子」的形式化单位成本, 不改进全空间的下界数字。
--   工程证书（engineering/wang_f3ext, 736 个轨道）里 forced product 条目只有两条, 这里做第一条:
--   轨道 5, 余维 7, 即 V₅ = span{E₁₂ + 2·E₂₁, E₂₂}（= {a : a₀₀ = a₀₁ = a₀₂ = a₁₀ = a₁₁ = a₂₀ = 0, a₁₂ + a₂₁ = 0}）。
--   V₅ 的 8 个非零元里 2 个秩 1、6 个秩 2; 初等机制（M38 + M39）在它上面只到 6（秩 2 的直线: 1 + 5）, 证书给 9。
--   证明树（与 M24 在 2×2 上的 K-bound 同构, 用的都是 M23 的通用件）:
--     ① 把 V₅ 上的张量 T₅（自变量是系数向量 c）的切片轴放到第三位: T₅′ c z y = T₅ c y z。沿 y 有三个单积切片:
--        y = (1, b) 处 T₅′ c z = f₅ c ⊗ g₅ b z, f₅ c = c₀, g₅ b z = 2·[z = (2, b)]; 另有三个秩 2 的切片 y = (2, b), 三个零切片。
--     ② 三次 ★★ slice-normalize（M23）: 每个单积切片强制吃掉一项, 余项只剩 r ∸ 3 项。
--        第二、三次切片的第二因子要减去前面强制项的贡献, 留下三个任意函数 u、v、w（未知量）。
--     ③ 余项限制到 c = 基向量、y = (2, b): 显式形状 = [b = k]·(c₀·[k′ = 1] + c₁·[k′ = 2]) − [k′ = 2]·c₀·E₅ u v w b k,
--        未知量只通过 E₅ 进入（★ S₅-eval, 一条 14 原子的环恒等式）。取 (c, b) 的线性组合把 E₅ 消掉: 作为 z 的函数,
--        z = (1, k) 与 z = (2, k) 六个切片线性无关, 用 M23 的 SpanGen + M38 的 lin-dim 得 6 ≤ r ∸ 3（★★ res-bound₅）。
--     合起来 9 ≤ r。
--   框架的做法是枚举 3⁹ 个未知量的组合取最小展平秩; 这里未知量只是三个任意函数, 一次证完。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 B₅、T₅、★ T₅-eval、T₅′、f₅、f₅¹、g₅、par-B₅₁、par-B₅₂、★ slice₅、slice₅′;
--   · §2 y₅、z₅、g₅¹、g₅²、R₁、R₂、Res₅、★ normalize₅;
--   · §3 r₅、E₅、★ S₅-eval、neg-sum、S₅、module ResSpan₅（ρX、ρp、ρS、SG、α、β、ΣE、emb₅、val、row₀、row₁、Wemb、val-readα、val-readβ）、
--     ★★ res-bound₅;
--   · §4 arith₉、★★ V₅-bound′、★★ V₅-bound。
--
-- 诚实边界
--   · 不改进全空间的内核下界（仍是 11, M37）。只把这一个余维 7 子空间的叶子从 6 提到 9。
--   · 只做了证书里两条 forced product 条目的一条（另一条是轨道 20, 余维 6, 界 12; 框架的分类是 3 个秩 1 切片 + 3 个其余,
--     结构相同 [未验证·路线推测: 没有逐个核对切片的位置]; 核对动作 = 用 wang_cert_check_fq 的 forced_classify 打印切片指标）。
--   · 没有做成「对任意子空间」的引理: 切片的位置、单积的形状都是这个轨道的数据。
--   · 9 不是这个张量的真实秩的断言 [直觉·未验证]: 证书的界是下界, 我没有算过 T₅ 的真实秩。
--
-- 复用（先查后写）: slice-normalize·module SpanGen·negate-T₂·sumFin-scale(TensorRankAlgebraGF3, M23) /
--   rank-swap·rank-rot·rank-pull·RankLE(TensorRankIndexGF3, M22) / TB·par·lin-dim(Matrix3SubspaceGF3, M38) /
--   sumFin-sum₂(Matrix3SliceRankGF3, M39) / SL-eval(Matrix3HyperplaneGF3, M36) / Mat₃(Matrix3DetGF3, M29) /
--   sumFin-δ·δc(GF3Dim) / sumFin-add(GF3RankNullity) / δc-sym(TensorRankFlattenGF3) / sumFin·sumFin-cong(GF3LaplacianN) /
--   T₂≢T₀(NumberTheory/DiscreteFibonacci) / combine·combine-surjective(Data.Fin / Data.Fin.Properties) / TritSolver(RingTheory/TritStdlibRing)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 where

open import Data.Nat using (ℕ; zero; suc; pred; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (<⇒≱; ≤-refl; ≤-step; m≤m+n)
open import Data.Fin using (Fin; combine) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (combine-surjective)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)
open import Relation.Nullary using (¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate; ⊕-identityʳ; ⊗-comm; ⊗-zeroʳ)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.NumberTheory.DiscreteFibonacci using (T₂≢T₀)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.GF3RankNullity using (sumFin-add)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (δc-sym)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rank-swap; rank-rot; rank-pull)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (slice-normalize; module SpanGen; negate-T₂; sumFin-scale)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL-eval)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3 using (sumFin-sum₂)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB; lin-dim)

open RankLE using (ra; rb; rc; rank-eq)

--------------------------------------------------------------------------------
-- §1 轨道 5 的子空间与它的张量
--------------------------------------------------------------------------------

-- V₅ = span{E₁₂ + 2·E₂₁, E₂₂}
B₅ : Fin 2 → Mat₃
B₅ fzero i j = ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))
B₅ (fsuc fzero) i j = (δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))

-- V₅ 上的张量: 第一变元限制到 V₅（M38 的 TB: 取切片 SL (Σ cₖ·B₅ k)）; 自变量是系数向量 c
T₅ : (Fin 2 → Trit) → Pos 3 → Out 3 → Trit
T₅ = TB B₅

-- ★ 求值: T₅ c (a,b) (k′,k) = [b = k]·(par B₅ c)(k′, a)
T₅-eval : ∀ c a b k' k → (T₅ c (a , b) (k' , k)) ≡ ((par B₅ c k' a) ⊗ (δc b k))
T₅-eval c a b k' k = SL-eval (par B₅ c) a b k' k

-- 切片轴放到第三位: T₅′ c z y = T₅ c y z
T₅′ : (Fin 2 → Trit) → Out 3 → Pos 3 → Trit
T₅′ c z y = T₅ c y z

-- 两个坐标泛函: f₅ c = c₀, f₅¹ c = c₁
f₅ f₅¹ : (Fin 2 → Trit) → Trit
f₅ c = c fzero
f₅¹ c = c (fsuc fzero)

-- 单积切片的第二因子: g₅ b z = 2·[z = (2, b)]
g₅ : Fin 3 → Out 3 → Trit
g₅ b (k' , k) = ((δc k' (fsuc (fsuc fzero))) ⊗ (δc b k)) ⊗ T₂

-- 参数化在第 1 列上的读法: 只有 E₁₂ + 2·E₂₁ 在这一列有非零元 (2, 在第 2 行)
par-B₅₁ : ∀ c k' → (par B₅ c k' (fsuc fzero)) ≡ ((f₅ c) ⊗ ((δc k' (fsuc (fsuc fzero))) ⊗ T₂))
par-B₅₁ c k' =
  trans (sumFin-sum₂ (λ j → (c j) ⊗ (B₅ j k' (fsuc fzero))))
        (TritSolver.solve 4 (λ c₀ c₁ p q → (c₀ :* ((p :* conₜ T₀) :+ (conₜ T₂ :* (q :* conₜ T₁)))) :+ (c₁ :* (q :* conₜ T₀))
                                   := (c₀ :* (q :* conₜ T₂)))
           refl (f₅ c) (f₅¹ c) (δc k' (fsuc fzero)) (δc k' (fsuc (fsuc fzero))))

-- 参数化在第 2 列上的读法: E₁₂ 在第 1 行（指标 fsuc fzero）, E₂₂ 在第 2 行
par-B₅₂ : ∀ c k' → (par B₅ c k' (fsuc (fsuc fzero))) ≡ ((f₅ c) ⊗ (δc k' (fsuc fzero))) ⊕ ((f₅¹ c) ⊗ (δc k' (fsuc (fsuc fzero))))
par-B₅₂ c k' =
  trans (sumFin-sum₂ (λ j → (c j) ⊗ (B₅ j k' (fsuc (fsuc fzero)))))
        (TritSolver.solve 4 (λ c₀ c₁ p q → (c₀ :* ((p :* conₜ T₁) :+ (conₜ T₂ :* (q :* conₜ T₀)))) :+ (c₁ :* (q :* conₜ T₁))
                                   := (c₀ :* p) :+ (c₁ :* q))
           refl (f₅ c) (f₅¹ c) (δc k' (fsuc fzero)) (δc k' (fsuc (fsuc fzero))))

-- ★ 单积切片: y = (1, b) 处 T₅′ c z = f₅ c ⊗ g₅ b z（三个, 各强制一项）
slice₅ : ∀ b c (k' k : Fin 3) → (T₅′ c (k' , k) (fsuc fzero , b)) ≡ ((f₅ c) ⊗ (g₅ b (k' , k)))
slice₅ b c k' k =
  trans (T₅-eval c (fsuc fzero) b k' k)
        (trans (cong (λ v → v ⊗ (δc b k)) (par-B₅₁ c k'))
               (TritSolver.solve 3 (λ c₀ q r → ((c₀ :* (q :* conₜ T₂)) :* r) := (c₀ :* ((q :* r) :* conₜ T₂)))
                  refl (f₅ c) (δc k' (fsuc (fsuc fzero))) (δc b k)))

-- 其余三个非零切片: y = (2, b) 处 T₅′ c z = [b = k]·(c₀·[k′ = 1] + c₁·[k′ = 2])
slice₅′ : ∀ b c (k' k : Fin 3) → (T₅′ c (k' , k) (fsuc (fsuc fzero) , b)) ≡
  ((((f₅ c) ⊗ (δc k' (fsuc fzero))) ⊕ ((f₅¹ c) ⊗ (δc k' (fsuc (fsuc fzero))))) ⊗ (δc b k))
slice₅′ b c k' k =
  trans (T₅-eval c (fsuc (fsuc fzero)) b k' k) (cong (λ v → v ⊗ (δc b k)) (par-B₅₂ c k'))
