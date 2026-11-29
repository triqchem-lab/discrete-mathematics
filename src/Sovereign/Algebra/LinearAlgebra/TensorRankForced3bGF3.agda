{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankForced3bGF3
-- M43（F-T7s 续）: 证书轨道 20 上的 forced product —— 张量至少 12 项; 兼作 M42 骨架的复用检验（2026-11-29 登记）。
--
-- 数学背景
--   工程证书（engineering/wang_f3ext, 736 个轨道）里 forced product 条目只有两条, M41 做了第一条（轨道 5）, 这里做第二条:
--   轨道 20, 余维 6, 即 V₂₀ = span{E₁₂ + 2·E₂₀, E₂₁, E₂₂}
--   （= {a : 第 0 行为 0}）。
--   V₂₀ 的 26 个非零元全部奇异: 8 个秩 1、18 个秩 2; 初等机制（M38 + M39）在它上面只到 6（秩 2 的直线: 1 + 5）, 证书给 12。
--   证明树（切片轴已经在第三位, 不用换位; 三次规范化与最后的计数都取自 M42）:
--     ① 沿 z 有三个单积切片: z = (1, k) 处 T₂₀ c y = f₂₀ c ⊗ g₂₀ k y, f₂₀ c = c₀, g₂₀ k (a, b) = [a = 2][b = k];
--        另有三个秩 3 的切片 z = (2, k), 三个零切片 z = (0, k)。
--     ② ★ normalize₂₀ = M42 的 Normalize3: 三次 ★★ slice-normalize, 余项只剩 r ∸ 3 项, 留下三个任意函数 u、v、w。
--     ③ 余项限制到 c = 基向量、z = (2, k): 显式形状 = [b = k]·m(a, x) − [a = 2][x = 0]·E₂₀ u v w b k,
--        m(a, x) = 2[a = 0][x = 0] + [a = 1][x = 1] + [a = 2][x = 2], 未知量只通过 E₂₀ 进入（★ S₂₀-eval, 一条 13 原子的环恒等式）。
--        取 (x, k) 的线性组合把 E₂₀ 消掉: 得到 9 个线性独立的 y-切片 [a = 0]·2α(b) + [a = 1]·β(b) + [a = 2]·γ(b),
--        用 M42 的 ★ span-bound（= M23 的 SpanGen + M38 的 lin-dim）得 9 ≤ r ∸ 3（★★ res-bound₂₀）。
--     合起来 12 ≤ r（M42 的 arith₃）。
--   与轨道 5（M41）结构同构, 只是三行而不是两行: T₂₀ 那一部分在 x = 0、1、2 处分别是 2[a = 0]、[a = 1]、[a = 2]（各带 [b = k]）,
--   未知量只进入 x = 0 那一行; 在 x = 2 那一行加上修正项 ΣE 把它消掉, 得到 9 个线性独立的组合（轨道 5 是两行、6 个, 同样的消法）。
--   单靠不含未知量的切片不够: 这里是 x = 1、2 两行, 作为 z 的函数还是同一个, 只得 1。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 B₂₀、T₂₀、★ T₂₀-eval、f₂₀ / f₂₀¹ / f₂₀²、row₂₀、par-B₂₀₁、par-B₂₀₂、ζ₂₀、ω₂₀、g₂₀、★ slice₂₀、g₂₀-w;
--   · §2 module N₃（Normalize3 的实例）、Res₂₀、★ normalize₂₀;
--   · §3 χ₂₀、E₂₀、★ S₂₀-eval、S₂₀、module ResSpan₂₀（ρX、ρZ、ρz、ρS、SG、α、β、γ、ΣE、emb₂₀、val、tm₀–tm₂、st₀–st₂、
--     row₀–row₂、★ Wemb、val-readα/β/γ）、★★ res-bound₂₀;
--   · §4 ★★ V₂₀-bound。
--
-- 诚实边界
--   · 不改进全空间的内核下界（仍是 11, M37）。只把这一个余维 6 子空间的叶子从 6 提到 12。
--   · 12 恰是 T₂₀ 的真实秩: 本件只给下界; 12 项分解与精确性见 M44 的 ★★ T₂₀-min（TensorRankForcedExactGF3, 2026-11-29 补）。
--   · 「骨架可复用」只在这两条 forced product 条目上检验过; flatten / backtracking / degenerate 叶子能否用 [未验证·路线推测]。
--
-- 复用（先查后写）: normalize·Res·G¹·G²(TensorRankForcedGenGF3, M42) / span-bound·arith₃(M42) /
--   neg-sum(TensorRankForced3GF3, M41) / slice 读法同 M41: SL-eval(M36)、par·TB(M38)、sumFin-sum₃(M39) /
--   rank-swap·rank-rot·rank-pull·RankLE(TensorRankIndexGF3, M22) / module SpanGen·sumFin-scale(TensorRankAlgebraGF3, M23) /
--   δc·sumFin-δ·⊗-cancel(GF3Dim) / δc-sym(TensorRankFlattenGF3) / sumFin-add(GF3RankNullity) / T₂≢T₀·T₀≢T₁(NumberTheory/DiscreteFibonacci) /
--   combine·combine-surjective(Data.Fin / Data.Fin.Properties) / TritSolver(RingTheory/TritStdlibRing)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankForced3bGF3 where

open import Data.Nat using (ℕ; suc; pred; _≤_)
open import Data.Fin using (Fin; combine) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (combine-surjective)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.NumberTheory.DiscreteFibonacci using (T₂≢T₀; T₀≢T₁)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ; ⊗-cancel)
open import Sovereign.Algebra.LinearAlgebra.GF3RankNullity using (sumFin-add)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (δc-sym)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rank-swap; rank-rot; rank-pull)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale; module SpanGen)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL-eval)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3 using (sumFin-sum₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (neg-sum)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForcedGenGF3

--------------------------------------------------------------------------------
-- §1 轨道 20 的子空间与它的张量
--------------------------------------------------------------------------------

-- V₂₀ = span{E₁₂ + 2·E₂₀, E₂₁, E₂₂}: 第 0 行为 0 的矩阵
B₂₀ : Fin 3 → Mat₃
B₂₀ fzero i j = ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))
B₂₀ (fsuc fzero) i j = (δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))
B₂₀ (fsuc (fsuc fzero)) i j = (δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))

-- V₂₀ 上的张量: 第一变元限制到 V₂₀, 自变量是系数向量 c
T₂₀ : (Fin 3 → Trit) → Pos 3 → Out 3 → Trit
T₂₀ = TB B₂₀

-- ★ 求值: T₂₀ c (a,b) (k′,k) = [b = k]·(par B₂₀ c)(k′, a)
T₂₀-eval : ∀ c a b k' k → (T₂₀ c (a , b) (k' , k)) ≡ ((par B₂₀ c k' a) ⊗ (δc b k))
T₂₀-eval c a b k' k = SL-eval (par B₂₀ c) a b k' k

-- 三个坐标泛函
f₂₀ f₂₀¹ f₂₀² : (Fin 3 → Trit) → Trit
f₂₀ c = c fzero
f₂₀¹ c = c (fsuc fzero)
f₂₀² c = c (fsuc (fsuc fzero))

-- 参数化在第 2 行上的读法: 2c₀ 在第 0 列, c₁ 在第 1 列, c₂ 在第 2 列
row₂₀ : (Fin 3 → Trit) → Fin 3 → Trit
row₂₀ c a = (((T₂ ⊗ (f₂₀ c)) ⊗ (δc a fzero)) ⊕ ((f₂₀¹ c) ⊗ (δc a (fsuc fzero)))) ⊕ ((f₂₀² c) ⊗ (δc a (fsuc (fsuc fzero))))

-- 参数化在第 1 行上的读法: 只有 E₁₂ + 2·E₂₀ 在这一行有非零元（第 2 列上的 1）
par-B₂₀₁ : ∀ c a → (par B₂₀ c (fsuc fzero) a) ≡ ((f₂₀ c) ⊗ (δc a (fsuc (fsuc fzero))))
par-B₂₀₁ c a = trans (sumFin-sum₃ (λ j → (c j) ⊗ (B₂₀ j (fsuc fzero) a))) (TritSolver.solve 6 (λ c₀ c₁ c₂ d0 d1 d2 → ((c₀ :* (((conₜ T₁) :* d2) :+ ((conₜ T₂) :* ((conₜ T₀) :* d0)))) :+ ((c₁ :* ((conₜ T₀) :* d1)) :+ (c₂ :* ((conₜ T₀) :* d2)))) := (c₀ :* d2)) refl (f₂₀ c) (f₂₀¹ c) (f₂₀² c) (δc a fzero) (δc a (fsuc fzero)) (δc a (fsuc (fsuc fzero))))

par-B₂₀₂ : ∀ c a → (par B₂₀ c (fsuc (fsuc fzero)) a) ≡ (row₂₀ c a)
par-B₂₀₂ c a = trans (sumFin-sum₃ (λ j → (c j) ⊗ (B₂₀ j (fsuc (fsuc fzero)) a))) (TritSolver.solve 6 (λ c₀ c₁ c₂ d0 d1 d2 → ((c₀ :* (((conₜ T₀) :* d2) :+ ((conₜ T₂) :* ((conₜ T₁) :* d0)))) :+ ((c₁ :* ((conₜ T₁) :* d1)) :+ (c₂ :* ((conₜ T₁) :* d2)))) := (((((conₜ T₂) :* c₀) :* d0) :+ (c₁ :* d1)) :+ (c₂ :* d2))) refl (f₂₀ c) (f₂₀¹ c) (f₂₀² c) (δc a fzero) (δc a (fsuc fzero)) (δc a (fsuc (fsuc fzero))))

-- 单积切片的位置 z = (1, k), 以及见证点 y = (2, k′)（g₂₀ k 在 [k = k′] 处是 1, 其余是 0）
ζ₂₀ : Fin 3 → Out 3
ζ₂₀ k = (fsuc fzero , k)

ω₂₀ : Fin 3 → Pos 3
ω₂₀ k = (fsuc (fsuc fzero) , k)

-- 单积切片的第二因子: g₂₀ k (a, b) = [a = 2][b = k]
g₂₀ : Fin 3 → Pos 3 → Trit
g₂₀ k (a , b) = (δc a (fsuc (fsuc fzero))) ⊗ (δc b k)

-- ★ 单积切片: z = ζ₂₀ k 处 T₂₀ c y = f₂₀ c ⊗ g₂₀ k y（三个, 各强制一项）
slice₂₀ : ∀ k c (y : Pos 3) → (T₂₀ c y (ζ₂₀ k)) ≡ ((f₂₀ c) ⊗ (g₂₀ k y))
slice₂₀ k c (a , b) =
  trans (T₂₀-eval c a b (fsuc fzero) k) (trans (cong (λ q → (q ⊗ (δc b k))) (par-B₂₀₁ c a)) (TritSolver.solve 3 (λ fc d r → ((fc :* d) :* r) := (fc :* (d :* r))) refl (f₂₀ c) (δc a (fsuc (fsuc fzero))) (δc b k)))

g₂₀-w : ∀ k k' → (g₂₀ k (ω₂₀ k')) ≡ ((δc k k') ⊗ T₁)
g₂₀-w k k' = (trans (cong (λ q → (T₁ ⊗ q)) (δc-sym k' k)) (TritSolver.solve 1 (λ d → ((conₜ T₁) :* d) := (d :* (conₜ T₁))) refl (δc k k')))

--------------------------------------------------------------------------------
-- §2 三次切片规范化（取自 M42）
--------------------------------------------------------------------------------

-- M42 的通用模块在轨道 20 上的实例: 切片读法 slice₂₀, 见证值 t = 1（t ≠ 0 取自 DiscreteFibonacci 的 T₀≢T₁）
module N₃ = Normalize3 (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ ζ₂₀ f₂₀ g₂₀ slice₂₀ ω₂₀ T₁ g₂₀-w (λ h → T₀≢T₁ (sym h)) (δc fzero) refl

Res₂₀ : (Out 3 → Trit) → (Out 3 → Trit) → (Out 3 → Trit) → (Fin 3 → Trit) → Pos 3 → Out 3 → Trit
Res₂₀ u v w = Res T₂₀ f₂₀ g₂₀ ζ₂₀ u v w

-- ★ 三次切片规范化: T₂₀ 有 r 项分解 ⟹ 存在三个函数 u、v、w, Res₂₀ u v w 有 r ∸ 3 项分解
normalize₂₀ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ r →
  Σ ((Out 3 → Trit) × ((Out 3 → Trit) × (Out 3 → Trit)))
    (λ uvw → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (Res₂₀ (proj₁ uvw) (proj₁ (proj₂ uvw)) (proj₂ (proj₂ uvw))) (pred (pred (pred r))))
normalize₂₀ r ρ = N₃.normalize r ρ

--------------------------------------------------------------------------------
-- §3 余项的形状与下界
--------------------------------------------------------------------------------

-- 秩 3 切片的位置 z = (2, k)
χ₂₀ : Fin 3 → Out 3
χ₂₀ k = (fsuc (fsuc fzero) , k)

-- 强制项在 y = ω₂₀ b、z = χ₂₀ k 处的合计: 三个未知量只通过它进入余项
E₂₀ : (Out 3 → Trit) → (Out 3 → Trit) → (Out 3 → Trit) → Fin 3 → Fin 3 → Trit
E₂₀ u v w b k =
  (((g₂₀ fzero (ω₂₀ b)) ⊗ (u (χ₂₀ k))) ⊕ ((G¹ g₂₀ ζ₂₀ u (ω₂₀ b)) ⊗ (v (χ₂₀ k))))
  ⊕ ((G² g₂₀ ζ₂₀ u v (ω₂₀ b)) ⊗ (w (χ₂₀ k)))

-- ★ 余项在 z = χ₂₀ k 上的显式形状: T₂₀ 的那一部分带因子 [b = k], 强制项带因子 [a = 2]·[x = 0]
--   （13 个原子的环恒等式, 不分情况: g₂₀ k (a, b) = [a = 2]·g₂₀ k (ω₂₀ b), 所以三个强制项都带 [a = 2]）
S₂₀-eval : ∀ u v w x (a b k : Fin 3) → (Res₂₀ u v w (δc x) (a , b) (χ₂₀ k)) ≡
  (((δc b k) ⊗ (row₂₀ (δc x) a)) ⊕ negate ((((δc a (fsuc (fsuc fzero))) ⊗ (f₂₀ (δc x))) ⊗ (E₂₀ u v w b k))))
S₂₀-eval u v w x a b k = (trans (cong (λ t → (((t ⊕ (negate ((f₂₀ (δc x)) ⊗ ((g₂₀ fzero (a , b)) ⊗ (u (χ₂₀ k)))))) ⊕ (negate ((f₂₀ (δc x)) ⊗ ((G¹ g₂₀ ζ₂₀ u (a , b)) ⊗ (v (χ₂₀ k)))))) ⊕ (negate ((f₂₀ (δc x)) ⊗ ((G² g₂₀ ζ₂₀ u v (a , b)) ⊗ (w (χ₂₀ k))))))) (T₂₀-eval (δc x) a b (fsuc (fsuc fzero)) k)) (trans (cong (λ q → ((((q ⊗ (δc b k)) ⊕ (negate ((f₂₀ (δc x)) ⊗ ((g₂₀ fzero (a , b)) ⊗ (u (χ₂₀ k)))))) ⊕ (negate ((f₂₀ (δc x)) ⊗ ((G¹ g₂₀ ζ₂₀ u (a , b)) ⊗ (v (χ₂₀ k)))))) ⊕ (negate ((f₂₀ (δc x)) ⊗ ((G² g₂₀ ζ₂₀ u v (a , b)) ⊗ (w (χ₂₀ k))))))) (par-B₂₀₂ (δc x) a)) (TritSolver.solve 13 (λ rw r fx d l0 uu l1 u1 vv l2 u2 v2 ww → ((((rw :* r) :+ :- (fx :* ((d :* l0) :* uu))) :+ :- (fx :* (((d :* l1) :+ :- (u1 :* (d :* l0))) :* vv))) :+ :- (fx :* ((((d :* l2) :+ :- (u2 :* (d :* l0))) :+ :- (v2 :* ((d :* l1) :+ :- (u1 :* (d :* l0))))) :* ww))) := ((r :* rw) :+ :- ((d :* fx) :* (((((conₜ T₁) :* l0) :* uu) :+ ((((conₜ T₁) :* l1) :+ :- (u1 :* ((conₜ T₁) :* l0))) :* vv)) :+ (((((conₜ T₁) :* l2) :+ :- (u2 :* ((conₜ T₁) :* l0))) :+ :- (v2 :* (((conₜ T₁) :* l1) :+ :- (u1 :* ((conₜ T₁) :* l0))))) :* ww))))) refl (row₂₀ (δc x) a) (δc b k) (f₂₀ (δc x)) (δc a (fsuc (fsuc fzero))) (δc b fzero) (u (χ₂₀ k)) (δc b (fsuc fzero)) (u (ζ₂₀ (fsuc fzero))) (v (χ₂₀ k)) (δc b (fsuc (fsuc fzero))) (u (ζ₂₀ (fsuc (fsuc fzero)))) (v (ζ₂₀ (fsuc (fsuc fzero)))) (w (χ₂₀ k)))))

--------------------------------------------------------------------------------
-- §3b 余项的切片张成
--------------------------------------------------------------------------------

-- 余项限制到 c = 基向量、z = χ₂₀ k, 并把 y 放到首位
S₂₀ : (Out 3 → Trit) → (Out 3 → Trit) → (Out 3 → Trit) → Pos 3 → Fin 3 → Fin 3 → Trit
S₂₀ u v w y x k = Res₂₀ u v w (δc x) y (χ₂₀ k)

module ResSpan₂₀ (u v w : Out 3 → Trit) (r₃ : ℕ) (ρ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (Res₂₀ u v w) r₃) where

  -- 限制到 c = 基向量
  ρX : RankLE (Fin 3) (Pos 3) (Out 3) (λ x y z → Res₂₀ u v w (δc x) y z) r₃
  ρX = rank-pull (Fin 3) (Res₂₀ u v w) δc ρ

  -- z 放到首位（rank-pull 只沿第一变元拉回）
  ρZ : RankLE (Out 3) (Pos 3) (Fin 3) (λ z y x → Res₂₀ u v w (δc x) y z) r₃
  ρZ = rank-swap (λ y z x → Res₂₀ u v w (δc x) y z) (rank-rot (λ x y z → Res₂₀ u v w (δc x) y z) ρX)

  -- z 限制到 z = χ₂₀ k
  ρz : RankLE (Fin 3) (Pos 3) (Fin 3) (λ k y x → Res₂₀ u v w (δc x) y (χ₂₀ k)) r₃
  ρz = rank-pull (Fin 3) (λ z y x → Res₂₀ u v w (δc x) y z) χ₂₀ ρZ

  -- y 放到首位
  ρS : RankLE (Pos 3) (Fin 3) (Fin 3) (S₂₀ u v w) r₃
  ρS = rank-rot (λ k y x → Res₂₀ u v w (δc x) y (χ₂₀ k)) ρz

  module SG = SpanGen (Pos 3) (Fin 3) (Fin 3) (S₂₀ u v w) r₃ ρS 3 3 (λ x → x) (λ k → k)

  -- 系数的读法
  α : (Fin 9 → Trit) → Fin 3 → Trit
  α κ k = κ (combine {3} {3} fzero k)

  β : (Fin 9 → Trit) → Fin 3 → Trit
  β κ k = κ (combine {3} {3} (fsuc fzero) k)

  γ : (Fin 9 → Trit) → Fin 3 → Trit
  γ κ k = κ (combine {3} {3} (fsuc (fsuc fzero)) k)

  -- 未知量的线性组合: ΣE κ b = Σ_{k} (α κ k) ⊗ E₂₀ u v w b k
  ΣE : (Fin 9 → Trit) → Fin 3 → Trit
  ΣE κ b = sumFin (λ k → (α κ k) ⊗ (E₂₀ u v w b k))

  -- 嵌入: x = 0 时系数是 α, x = 1 时是 β, x = 2 时是 γ ⊕ ΣE（把未知量从 a = 2 那一行里消掉）
  emb₂₀ : (Fin 9 → Trit) → Fin 3 → Fin 3 → Trit
  emb₂₀ κ x k = (((δc fzero x) ⊗ (α κ k)) ⊕ ((δc (fsuc fzero) x) ⊗ (β κ k))) ⊕ ((δc (fsuc (fsuc fzero)) x) ⊗ ((γ κ k) ⊕ (ΣE κ k)))

  -- 嵌入后的组合在 y = (a, b) 处的值
  val : (Fin 9 → Trit) → Pos 3 → Trit
  val κ (a , b) = (((δc a fzero) ⊗ (T₂ ⊗ (α κ b))) ⊕ ((δc a (fsuc fzero)) ⊗ (β κ b))) ⊕ ((δc a (fsuc (fsuc fzero))) ⊗ (γ κ b))

  -- 一项: 代入显式形状, 读出系数
  tm₀ : ∀ κ a b k → ((emb₂₀ κ fzero k) ⊗ (S₂₀ u v w (a , b) fzero k)) ≡ ((α κ k) ⊗ (((δc b k) ⊗ ((row₂₀ (δc fzero) a))) ⊕ negate ((((δc a (fsuc (fsuc fzero)))) ⊗ (f₂₀ (δc fzero))) ⊗ (E₂₀ u v w b k))))
  tm₀ κ a b k = trans (cong (λ t → (emb₂₀ κ fzero k) ⊗ t) (S₂₀-eval u v w fzero a b k)) (TritSolver.solve 8 (λ a' be ge se r rw d e → (((((conₜ T₁) :* a') :+ ((conₜ T₀) :* be)) :+ ((conₜ T₀) :* (ge :+ se))) :* ((r :* rw) :+ :- ((d :* (conₜ T₁)) :* e))) := (a' :* ((r :* rw) :+ :- ((d :* (conₜ T₁)) :* e)))) refl (α κ k) (β κ k) (γ κ k) (ΣE κ k) (δc b k) (row₂₀ (δc fzero) a) (δc a (fsuc (fsuc fzero))) (E₂₀ u v w b k))

  tm₁ : ∀ κ a b k → ((emb₂₀ κ (fsuc fzero) k) ⊗ (S₂₀ u v w (a , b) (fsuc fzero) k)) ≡ ((β κ k) ⊗ (((δc b k) ⊗ ((row₂₀ (δc (fsuc fzero)) a)))))
  tm₁ κ a b k = trans (cong (λ t → (emb₂₀ κ (fsuc fzero) k) ⊗ t) (S₂₀-eval u v w (fsuc fzero) a b k)) (TritSolver.solve 8 (λ a' be ge se r rw d e → (((((conₜ T₀) :* a') :+ ((conₜ T₁) :* be)) :+ ((conₜ T₀) :* (ge :+ se))) :* ((r :* rw) :+ :- ((d :* (conₜ T₀)) :* e))) := (be :* (r :* rw))) refl (α κ k) (β κ k) (γ κ k) (ΣE κ k) (δc b k) (row₂₀ (δc (fsuc fzero)) a) (δc a (fsuc (fsuc fzero))) (E₂₀ u v w b k))

  tm₂ : ∀ κ a b k → ((emb₂₀ κ (fsuc (fsuc fzero)) k) ⊗ (S₂₀ u v w (a , b) (fsuc (fsuc fzero)) k)) ≡ (((γ κ k) ⊕ (ΣE κ k)) ⊗ (((δc b k) ⊗ ((row₂₀ (δc (fsuc (fsuc fzero))) a)))))
  tm₂ κ a b k = trans (cong (λ t → (emb₂₀ κ (fsuc (fsuc fzero)) k) ⊗ t) (S₂₀-eval u v w (fsuc (fsuc fzero)) a b k)) (TritSolver.solve 8 (λ a' be ge se r rw d e → (((((conₜ T₀) :* a') :+ ((conₜ T₀) :* be)) :+ ((conₜ T₁) :* (ge :+ se))) :* ((r :* rw) :+ :- ((d :* (conₜ T₀)) :* e))) := ((ge :+ se) :* (r :* rw))) refl (α κ k) (β κ k) (γ κ k) (ΣE κ k) (δc b k) (row₂₀ (δc (fsuc (fsuc fzero))) a) (δc a (fsuc (fsuc fzero))) (E₂₀ u v w b k))

  -- 一项: 提出公因子（δc b k 的固定指标在前, 正是 sumFin-δ 要的形式）
  st₀ : ∀ κ a b k → (((α κ k) ⊗ (((δc b k) ⊗ ((row₂₀ (δc fzero) a))) ⊕ negate ((((δc a (fsuc (fsuc fzero)))) ⊗ (f₂₀ (δc fzero))) ⊗ (E₂₀ u v w b k))))) ≡ (((δc b k) ⊗ ((row₂₀ (δc fzero) a) ⊗ (α κ k))) ⊕ ((δc a (fsuc (fsuc fzero))) ⊗ (negate ((α κ k) ⊗ (E₂₀ u v w b k)))))
  st₀ κ a b k = (TritSolver.solve 5 (λ a' r rw d e → (a' :* ((r :* rw) :+ :- ((d :* (conₜ T₁)) :* e))) := ((r :* (rw :* a')) :+ (d :* :- (a' :* e)))) refl (α κ k) (δc b k) (row₂₀ (δc fzero) a) (δc a (fsuc (fsuc fzero))) (E₂₀ u v w b k))

  st₁ : ∀ κ a b k → (((β κ k) ⊗ (((δc b k) ⊗ ((row₂₀ (δc (fsuc fzero)) a)))))) ≡ ((δc b k) ⊗ ((row₂₀ (δc (fsuc fzero)) a) ⊗ (β κ k)))
  st₁ κ a b k = (TritSolver.solve 3 (λ be r rw → (be :* (r :* rw)) := (r :* (rw :* be))) refl (β κ k) (δc b k) (row₂₀ (δc (fsuc fzero)) a))

  st₂ : ∀ κ a b k → ((((γ κ k) ⊕ (ΣE κ k)) ⊗ (((δc b k) ⊗ ((row₂₀ (δc (fsuc (fsuc fzero))) a)))))) ≡ ((δc b k) ⊗ ((row₂₀ (δc (fsuc (fsuc fzero))) a) ⊗ ((γ κ k) ⊕ (ΣE κ k))))
  st₂ κ a b k = (TritSolver.solve 4 (λ ge se r rw → ((ge :+ se) :* (r :* rw)) := (r :* (rw :* (ge :+ se)))) refl (γ κ k) (ΣE κ k) (δc b k) (row₂₀ (δc (fsuc (fsuc fzero))) a))

  -- x = 0 那一行的和: T₂₀ 的那一部分给出 2·α κ b, 强制项给出 −[a = 2]·ΣE κ b
  row₀ : ∀ κ a b → sumFin (λ k → (emb₂₀ κ fzero k) ⊗ (S₂₀ u v w (a , b) fzero k)) ≡
         (((δc a fzero) ⊗ (T₂ ⊗ (α κ b))) ⊕ negate ((δc a (fsuc (fsuc fzero))) ⊗ (ΣE κ b)))
  row₀ κ a b = (trans (sumFin-cong (tm₀ κ a b)) (trans (sumFin-cong (st₀ κ a b)) (trans (sumFin-add (λ k → (δc b k) ⊗ ((row₂₀ (δc fzero) a) ⊗ (α κ k))) (λ k → (δc a (fsuc (fsuc fzero))) ⊗ negate ((α κ k) ⊗ (E₂₀ u v w b k)))) (trans (cong (λ t → (t ⊕ sumFin (λ k → (δc a (fsuc (fsuc fzero))) ⊗ negate ((α κ k) ⊗ (E₂₀ u v w b k))))) (sumFin-δ (λ k → (row₂₀ (δc fzero) a) ⊗ (α κ k)) b)) (trans (cong (λ t → (((row₂₀ (δc fzero) a) ⊗ (α κ b)) ⊕ t)) (sumFin-scale (δc a (fsuc (fsuc fzero))) (λ k → negate ((α κ k) ⊗ (E₂₀ u v w b k))))) (trans (cong (λ t → (((row₂₀ (δc fzero) a) ⊗ (α κ b)) ⊕ t)) (neg-sum (δc a (fsuc (fsuc fzero))) (λ k → (α κ k) ⊗ (E₂₀ u v w b k)))) (TritSolver.solve 6 (λ a' d se e0 e1 e2 → (((((((conₜ T₂) :* (conₜ T₁)) :* e0) :+ ((conₜ T₀) :* e1)) :+ ((conₜ T₀) :* e2)) :* a') :+ :- (d :* se)) := ((e0 :* ((conₜ T₂) :* a')) :+ :- (d :* se))) refl (α κ b) (δc a (fsuc (fsuc fzero))) (ΣE κ b) (δc a fzero) (δc a (fsuc fzero)) (δc a (fsuc (fsuc fzero))))))))))

  -- x = 1、x = 2 那两行的和: 强制项带因子 f₂₀ (δc x) = 0, 只剩 T₂₀ 的那一部分
  row₁ : ∀ κ a b → sumFin (λ k → (emb₂₀ κ (fsuc fzero) k) ⊗ (S₂₀ u v w (a , b) (fsuc fzero) k)) ≡
         ((δc a (fsuc fzero)) ⊗ (β κ b))
  row₁ κ a b = (trans (sumFin-cong (tm₁ κ a b)) (trans (sumFin-cong (st₁ κ a b)) (trans (sumFin-δ (λ k → (row₂₀ (δc (fsuc fzero)) a) ⊗ (β κ k)) b) (TritSolver.solve 4 (λ be e0 e1 e2 → ((((((conₜ T₂) :* (conₜ T₀)) :* e0) :+ ((conₜ T₁) :* e1)) :+ ((conₜ T₀) :* e2)) :* be) := (e1 :* be)) refl (β κ b) (δc a fzero) (δc a (fsuc fzero)) (δc a (fsuc (fsuc fzero)))))))

  row₂ : ∀ κ a b → sumFin (λ k → (emb₂₀ κ (fsuc (fsuc fzero)) k) ⊗ (S₂₀ u v w (a , b) (fsuc (fsuc fzero)) k)) ≡
         ((δc a (fsuc (fsuc fzero))) ⊗ ((γ κ b) ⊕ (ΣE κ b)))
  row₂ κ a b = (trans (sumFin-cong (tm₂ κ a b)) (trans (sumFin-cong (st₂ κ a b)) (trans (sumFin-δ (λ k → (row₂₀ (δc (fsuc (fsuc fzero))) a) ⊗ ((γ κ k) ⊕ (ΣE κ k))) b) (TritSolver.solve 5 (λ ge se e0 e1 e2 → ((((((conₜ T₂) :* (conₜ T₀)) :* e0) :+ ((conₜ T₀) :* e1)) :+ ((conₜ T₁) :* e2)) :* (ge :+ se)) := (e2 :* (ge :+ se))) refl (γ κ b) (ΣE κ b) (δc a fzero) (δc a (fsuc fzero)) (δc a (fsuc (fsuc fzero)))))))

  -- ★ 嵌入后的组合就是 val: 未知量的组合 ΣE 在 a = 2 处被消掉
  Wemb : ∀ κ y → (SG.W (emb₂₀ κ) y) ≡ (val κ y)
  Wemb κ (a , b) = (trans (sumFin-sum₃ (λ x → sumFin (λ k → (emb₂₀ κ x k) ⊗ (S₂₀ u v w (a , b) x k)))) (trans (cong (λ t → (t ⊕ (sumFin (λ k → (emb₂₀ κ (fsuc fzero) k) ⊗ (S₂₀ u v w (a , b) (fsuc fzero) k)) ⊕ sumFin (λ k → (emb₂₀ κ (fsuc (fsuc fzero)) k) ⊗ (S₂₀ u v w (a , b) (fsuc (fsuc fzero)) k))))) (row₀ κ a b)) (trans (cong (λ t → ((((δc a fzero) ⊗ (T₂ ⊗ (α κ b))) ⊕ (negate ((δc a (fsuc (fsuc fzero))) ⊗ (ΣE κ b)))) ⊕ (t ⊕ sumFin (λ k → (emb₂₀ κ (fsuc (fsuc fzero)) k) ⊗ (S₂₀ u v w (a , b) (fsuc (fsuc fzero)) k))))) (row₁ κ a b)) (trans (cong (λ t → ((((δc a fzero) ⊗ (T₂ ⊗ (α κ b))) ⊕ (negate ((δc a (fsuc (fsuc fzero))) ⊗ (ΣE κ b)))) ⊕ (((δc a (fsuc fzero)) ⊗ (β κ b)) ⊕ t))) (row₂ κ a b)) (TritSolver.solve 7 (λ e0 A d se e1 B G → (((e0 :* ((conₜ T₂) :* A)) :+ :- (d :* se)) :+ ((e1 :* B) :+ (d :* (G :+ se)))) := (((e0 :* ((conₜ T₂) :* A)) :+ (e1 :* B)) :+ (d :* G))) refl (δc a fzero) (α κ b) (δc a (fsuc (fsuc fzero))) (ΣE κ b) (δc a (fsuc fzero)) (β κ b) (γ κ b))))))

  -- 读数: y = (0, b)、(1, b)、(2, b) 处分别读出 2·α、β、γ
  val-readα : ∀ κ k → (val κ (fzero , k)) ≡ (T₂ ⊗ (α κ k))
  val-readα κ k = (TritSolver.solve 3 (λ A B G → ((((conₜ T₁) :* ((conₜ T₂) :* A)) :+ ((conₜ T₀) :* B)) :+ ((conₜ T₀) :* G)) := ((conₜ T₂) :* A)) refl (α κ k) (β κ k) (γ κ k))

  val-readβ : ∀ κ k → (val κ (fsuc fzero , k)) ≡ (β κ k)
  val-readβ κ k = (TritSolver.solve 3 (λ A B G → ((((conₜ T₀) :* ((conₜ T₂) :* A)) :+ ((conₜ T₁) :* B)) :+ ((conₜ T₀) :* G)) := B) refl (α κ k) (β κ k) (γ κ k))

  val-readγ : ∀ κ k → (val κ (fsuc (fsuc fzero) , k)) ≡ (γ κ k)
  val-readγ κ k = (TritSolver.solve 3 (λ A B G → ((((conₜ T₀) :* ((conₜ T₂) :* A)) :+ ((conₜ T₀) :* B)) :+ ((conₜ T₁) :* G)) := G) refl (α κ k) (β κ k) (γ κ k))

-- ★★ 余项至少 9 项: 三个未知量无论取什么, 9 个组合 (a, b) ↦ [a = 0]·2α(b) + [a = 1]·β(b) + [a = 2]·γ(b) 线性无关
res-bound₂₀ : ∀ r₃ u v w → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (Res₂₀ u v w) r₃ → 9 ≤ r₃
res-bound₂₀ r₃ u v w ρ =
  span-bound (Pos 3) (Fin 3) (Fin 3) (S₂₀ u v w) r₃ RS.ρS 3 3 (λ x → x) (λ k → k) 9 RS.emb₂₀ RS.val RS.Wemb val-inj
  where
  module RS = ResSpan₂₀ u v w r₃ ρ
  -- 组合处处相同 ⟹ α、β、γ 相同 ⟹ 系数向量相同
  val-inj : ∀ κ κ' → (∀ y → (RS.val κ) y ≡ (RS.val κ') y) → ∀ j → κ j ≡ κ' j
  val-inj κ κ' h j = go (combine-surjective {3} {3} j)
    where
    v-eq : ∀ a b → (RS.val κ (a , b)) ≡ (RS.val κ' (a , b))
    v-eq a b = h (a , b)
    -- a = 0 处读到的是 2·α: 乘 2 可消去
    α-eq : ∀ k → (RS.α κ k) ≡ (RS.α κ' k)
    α-eq k = ⊗-cancel T₂ T₂≢T₀ _ _ (trans (sym (RS.val-readα κ k)) (trans (v-eq fzero k) (RS.val-readα κ' k)))
    β-eq : ∀ k → (RS.β κ k) ≡ (RS.β κ' k)
    β-eq k = trans (sym (RS.val-readβ κ k)) (trans (v-eq (fsuc fzero) k) (RS.val-readβ κ' k))
    γ-eq : ∀ k → (RS.γ κ k) ≡ (RS.γ κ' k)
    γ-eq k = trans (sym (RS.val-readγ κ k)) (trans (v-eq (fsuc (fsuc fzero)) k) (RS.val-readγ κ' k))
    go : Σ (Fin 3) (λ x → Σ (Fin 3) (λ k → (combine {3} {3} x k) ≡ j)) → κ j ≡ κ' j
    go (fzero , k , hij) = trans (sym (cong κ hij)) (trans (α-eq k) (cong κ' hij))
    go ((fsuc fzero) , k , hij) = trans (sym (cong κ hij)) (trans (β-eq k) (cong κ' hij))
    go ((fsuc (fsuc fzero)) , k , hij) = trans (sym (cong κ hij)) (trans (γ-eq k) (cong κ' hij))

--------------------------------------------------------------------------------
-- §4 主定理
--------------------------------------------------------------------------------

-- ★★ 轨道 20 的张量至少 12 项: 三次规范化 ⟹ 余项 r ∸ 3 项, 余项至少 9 项
--   写成显式投影而不是 with: 对 normalize₂₀ r ρ 做 with 抽象, 类型检查 25 分钟跑不完; 这一种写法 3 秒。
--   症状同 M32 记过的「with 抽象跑不完」, 但情形不同（那次是带 where 的定义里对依赖模式变量的项做 with; 这次是对模块应用的
--   规范化结果做 with）; M41 的 with normalize₅ r ρ 没有这个问题。原因我没有查明 [未验证]。
V₂₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ r → 12 ≤ r
V₂₀-bound r ρ =
  arith₃ 8 r (res-bound₂₀ (pred (pred (pred r))) (proj₁ uvw) (proj₁ (proj₂ uvw)) (proj₂ (proj₂ uvw)) (proj₂ n))
  where
  n = normalize₂₀ r ρ
  uvw = proj₁ n
