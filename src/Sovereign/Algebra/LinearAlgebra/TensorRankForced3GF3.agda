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
--   · 9 恰是 T₅ 的真实秩: 本件只给下界; 9 项分解与精确性见 M44 的 ★★ T₅-min（TensorRankForcedExactGF3, 2026-11-29 补）。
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

--------------------------------------------------------------------------------
-- §2 三次切片规范化与余项
--------------------------------------------------------------------------------

-- 三个单积切片的位置 y = (1, b), 以及每次规范化用的见证点 z = (2, b)（g₅ b 在那里是 2, 其余 g₅ b′ 是 0）
y₅ : Fin 3 → Pos 3
y₅ b = (fsuc fzero , b)

z₅ : Fin 3 → Out 3
z₅ b = (fsuc (fsuc fzero) , b)

-- 第二次规范化时单积切片的第二因子: 减掉第一个强制项在这片切片上的贡献
g₅¹ : (Pos 3 → Trit) → Out 3 → Trit
g₅¹ u z = (g₅ (fsuc fzero) z) ⊕ negate ((u (y₅ (fsuc fzero))) ⊗ (g₅ fzero z))

-- 第三次: 减掉前两个强制项的贡献
g₅² : (Pos 3 → Trit) → (Pos 3 → Trit) → Out 3 → Trit
g₅² u v z =
  ((g₅ (fsuc (fsuc fzero)) z) ⊕ negate ((u (y₅ (fsuc (fsuc fzero)))) ⊗ (g₅ fzero z)))
  ⊕ negate ((v (y₅ (fsuc (fsuc fzero)))) ⊗ (g₅¹ u z))

-- 第一次规范化后的余项（w 是规范化留下的任意函数）
R₁ : (Pos 3 → Trit) → (Fin 2 → Trit) → Out 3 → Pos 3 → Trit
R₁ w c z y = (T₅′ c z y) ⊕ negate ((f₅ c) ⊗ ((g₅ fzero z) ⊗ (w y)))

-- 第二次规范化后的余项
R₂ : (Pos 3 → Trit) → (Pos 3 → Trit) → (Fin 2 → Trit) → Out 3 → Pos 3 → Trit
R₂ w v c z y = (R₁ w c z y) ⊕ negate ((f₅ c) ⊗ ((g₅¹ w z) ⊗ (v y)))

-- 三次规范化后的余项（u、v、w 是三次规范化各自留下的任意函数）
Res₅ : (Pos 3 → Trit) → (Pos 3 → Trit) → (Pos 3 → Trit) → (Fin 2 → Trit) → Out 3 → Pos 3 → Trit
Res₅ u v w c z y = ((((T₅′ c z y) ⊕ (negate ((f₅ c) ⊗ ((g₅ fzero z) ⊗ (u y))))) ⊕ (negate ((f₅ c) ⊗ ((g₅¹ u z) ⊗ (v y))))) ⊕ (negate ((f₅ c) ⊗ ((g₅² u v z) ⊗ (w y)))))

-- ★ 三次规范化: T₅′ 有 r 项分解 ⟹ 存在三个函数 u、v、w, Res₅ u v w 有 r ∸ 3 项分解
normalize₅ : ∀ r → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) T₅′ r →
  Σ ((Pos 3 → Trit) × ((Pos 3 → Trit) × (Pos 3 → Trit)))
    (λ uvw → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) (Res₅ (proj₁ uvw) (proj₁ (proj₂ uvw)) (proj₂ (proj₂ uvw))) (pred (pred (pred r))))
normalize₅ r ρ = (w⁰ , (w¹ , w²)) , ρ₃
  where
  -- 第一切片 y = (1, 0): 单积 f₅ ⊗ g₅ 0
  sl₀ : ∀ c z → (T₅′ c z (y₅ fzero)) ≡ ((f₅ c) ⊗ (g₅ fzero z))
  sl₀ c (k' , k) = slice₅ fzero c k' k

  nz₀ : (f₅ (δc fzero)) ⊗ (g₅ fzero (z₅ fzero)) ≢ T₀
  nz₀ = T₂≢T₀

  n1 = slice-normalize T₅′ (y₅ fzero) f₅ (g₅ fzero) sl₀ (δc fzero) (z₅ fzero) nz₀ ρ

  w⁰ : Pos 3 → Trit
  w⁰ = proj₁ n1

  ρ₁ : RankLE (Fin 2 → Trit) (Out 3) (Pos 3) (R₁ w⁰) (pred r)
  ρ₁ = proj₂ (proj₂ n1)

  -- 第二切片 y = (1, 1): 余项在这片切片上仍是单积 f₅ ⊗ g₅¹ w⁰
  sl₁ : ∀ c z → (R₁ w⁰ c z (y₅ (fsuc fzero))) ≡ ((f₅ c) ⊗ (g₅¹ w⁰ z))
  sl₁ c (k' , k) =
    trans (cong (λ t → (t ⊕ negate ((f₅ c) ⊗ ((g₅ fzero (k' , k)) ⊗ (w⁰ (y₅ (fsuc fzero))))))) (slice₅ (fsuc fzero) c k' k))
          (TritSolver.solve 4 (λ fc g₁ g₀ ws → ((fc :* g₁) :+ :- (fc :* (g₀ :* ws))) := (fc :* (g₁ :+ :- (ws :* g₀))))
             refl (f₅ c) (g₅ (fsuc fzero) (k' , k)) (g₅ fzero (k' , k)) (w⁰ (y₅ (fsuc fzero))))

  -- 见证点 z = (2, 1): g₅ 0 在那里为零, 所以与未知量 w⁰ 无关
  lem₁ : (f₅ (δc fzero)) ⊗ (g₅¹ w⁰ (z₅ (fsuc fzero))) ≡ T₂
  lem₁ = TritSolver.solve 1 (λ ws → (conₜ T₁) :* ((conₜ T₂) :+ :- (ws :* conₜ T₀)) := conₜ T₂)
          refl (w⁰ (y₅ (fsuc fzero)))

  nz₁ : (f₅ (δc fzero)) ⊗ (g₅¹ w⁰ (z₅ (fsuc fzero))) ≢ T₀
  nz₁ h = T₂≢T₀ (trans (sym lem₁) h)

  n2 = slice-normalize (R₁ w⁰) (y₅ (fsuc fzero)) f₅ (g₅¹ w⁰) sl₁ (δc fzero) (z₅ (fsuc fzero)) nz₁ ρ₁

  w¹ : Pos 3 → Trit
  w¹ = proj₁ n2

  ρ₂ : RankLE (Fin 2 → Trit) (Out 3) (Pos 3) (R₂ w⁰ w¹) (pred (pred r))
  ρ₂ = proj₂ (proj₂ n2)

  -- 第三切片 y = (1, 2): 余项在这片切片上是单积 f₅ ⊗ g₅² w⁰ w¹
  sl₂ : ∀ c z → (R₂ w⁰ w¹ c z (y₅ (fsuc (fsuc fzero)))) ≡ ((f₅ c) ⊗ (g₅² w⁰ w¹ z))
  sl₂ c (k' , k) =
    trans (cong (λ t → ((t ⊕ negate ((f₅ c) ⊗ ((g₅ fzero (k' , k)) ⊗ (w⁰ (y₅ (fsuc (fsuc fzero)))))))
                         ⊕ negate ((f₅ c) ⊗ ((g₅¹ w⁰ (k' , k)) ⊗ (w¹ (y₅ (fsuc (fsuc fzero))))))))
                (slice₅ (fsuc (fsuc fzero)) c k' k))
          (TritSolver.solve 6 (λ fc g₂ g₀ ws g₁ vs → (((fc :* g₂) :+ :- (fc :* (g₀ :* ws))) :+ :- (fc :* (g₁ :* vs)))
                                              := (fc :* ((g₂ :+ :- (ws :* g₀)) :+ :- (vs :* g₁))))
             refl (f₅ c) (g₅ (fsuc (fsuc fzero)) (k' , k)) (g₅ fzero (k' , k)) (w⁰ (y₅ (fsuc (fsuc fzero))))
             (g₅¹ w⁰ (k' , k)) (w¹ (y₅ (fsuc (fsuc fzero)))))

  -- 见证点 z = (2, 2): g₅ 0 与 g₅¹ w⁰ 在那里都为零
  lem₂ : (f₅ (δc fzero)) ⊗ (g₅² w⁰ w¹ (z₅ (fsuc (fsuc fzero)))) ≡ T₂
  lem₂ = TritSolver.solve 3 (λ a₁ a₂ b → (conₜ T₁) :* (((conₜ T₂) :+ :- (a₂ :* conₜ T₀)) :+ :- (b :* ((conₜ T₀) :+ :- (a₁ :* conₜ T₀))))
                               := conₜ T₂)
          refl (w⁰ (y₅ (fsuc fzero))) (w⁰ (y₅ (fsuc (fsuc fzero)))) (w¹ (y₅ (fsuc (fsuc fzero))))

  nz₂ : (f₅ (δc fzero)) ⊗ (g₅² w⁰ w¹ (z₅ (fsuc (fsuc fzero)))) ≢ T₀
  nz₂ h = T₂≢T₀ (trans (sym lem₂) h)

  n3 = slice-normalize (R₂ w⁰ w¹) (y₅ (fsuc (fsuc fzero))) f₅ (g₅² w⁰ w¹) sl₂ (δc fzero) (z₅ (fsuc (fsuc fzero))) nz₂ ρ₂

  w² : Pos 3 → Trit
  w² = proj₁ n3

  ρ₃ = proj₂ (proj₂ n3)

--------------------------------------------------------------------------------
-- §3 余项的下界
--------------------------------------------------------------------------------

-- 三个秩 2 切片的位置 y = (2, b)
r₅ : Fin 3 → Pos 3
r₅ b = (fsuc (fsuc fzero) , b)

-- 强制项在切片 y = (2, b) 上、z = (2, k) 处的合计: 三个未知量只通过它进入余项
E₅ : (Pos 3 → Trit) → (Pos 3 → Trit) → (Pos 3 → Trit) → Fin 3 → Fin 3 → Trit
E₅ u v w b k =
  (((g₅ fzero (z₅ k)) ⊗ (u (r₅ b))) ⊕ ((g₅¹ u (z₅ k)) ⊗ (v (r₅ b))))
  ⊕ ((g₅² u v (z₅ k)) ⊗ (w (r₅ b)))

-- ★ 余项在切片 y = (2, b) 上的显式形状: T₅ 的那一部分带因子 [b = k], 强制项带因子 [k′ = 2]
--   （14 个原子的环恒等式, 不分情况）
S₅-eval : ∀ u v w b c (k' k : Fin 3) → (Res₅ u v w c (k' , k) (r₅ b)) ≡
  (((δc b k) ⊗ (((f₅ c) ⊗ (δc k' (fsuc fzero))) ⊕ ((f₅¹ c) ⊗ (δc k' (fsuc (fsuc fzero))))))
   ⊕ negate (((δc k' (fsuc (fsuc fzero))) ⊗ (f₅ c)) ⊗ (E₅ u v w b k)))
S₅-eval u v w b c k' k = trans (cong (λ t → (((t ⊕ (negate ((f₅ c) ⊗ ((g₅ fzero (k' , k)) ⊗ (u (r₅ b)))))) ⊕ (negate ((f₅ c) ⊗ ((g₅¹ u (k' , k)) ⊗ (v (r₅ b)))))) ⊕ (negate ((f₅ c) ⊗ ((g₅² u v (k' , k)) ⊗ (w (r₅ b))))))) (slice₅′ b c k' k)) (TritSolver.solve 14 (λ fx gx p q l0 l1 l2 r a8 a9 a10 a11 a12 a13 → ((((((fx :* p) :+ (gx :* q)) :* r) :+ (:- (fx :* (((q :* l0) :* (conₜ T₂)) :* a9)))) :+ (:- (fx :* ((((q :* l1) :* (conₜ T₂)) :+ (:- (a8 :* ((q :* l0) :* (conₜ T₂))))) :* a12)))) :+ (:- (fx :* (((((q :* l2) :* (conₜ T₂)) :+ (:- (a10 :* ((q :* l0) :* (conₜ T₂))))) :+ (:- (a11 :* (((q :* l1) :* (conₜ T₂)) :+ (:- (a8 :* ((q :* l0) :* (conₜ T₂)))))))) :* a13)))) := ((r :* ((fx :* p) :+ (gx :* q))) :+ (:- ((q :* fx) :* ((((((conₜ T₁) :* l0) :* (conₜ T₂)) :* a9) :+ (((((conₜ T₁) :* l1) :* (conₜ T₂)) :+ (:- (a8 :* (((conₜ T₁) :* l0) :* (conₜ T₂))))) :* a12)) :+ ((((((conₜ T₁) :* l2) :* (conₜ T₂)) :+ (:- (a10 :* (((conₜ T₁) :* l0) :* (conₜ T₂))))) :+ (:- (a11 :* ((((conₜ T₁) :* l1) :* (conₜ T₂)) :+ (:- (a8 :* (((conₜ T₁) :* l0) :* (conₜ T₂)))))))) :* a13)))))) refl (f₅ c) (f₅¹ c) (δc k' (fsuc fzero)) (δc k' (fsuc (fsuc fzero))) (δc fzero k) (δc (fsuc fzero) k) (δc (fsuc (fsuc fzero)) k) (δc b k) (u (y₅ (fsuc fzero))) (u (r₅ b)) (u (y₅ (fsuc (fsuc fzero)))) (v (y₅ (fsuc (fsuc fzero)))) (v (r₅ b)) (w (r₅ b)))

--------------------------------------------------------------------------------
-- §3b 余项的切片张成
--------------------------------------------------------------------------------

-- 负号与求和交换: q ⊗ Σ negate (f b) ≡ negate (q ⊗ Σ f b)
neg-sum : ∀ (q : Trit) (f : Fin 3 → Trit) → (q ⊗ sumFin (λ b → negate (f b))) ≡ negate (q ⊗ sumFin f)
neg-sum q f =
  trans (cong (λ v → q ⊗ v) (sumFin-cong (λ b → negate-T₂ (f b))))
        (trans (cong (λ v → q ⊗ v) (sumFin-scale T₂ f))
               (TritSolver.solve 2 (λ q x → (q :* ((conₜ T₂) :* x)) := (:- (q :* x))) refl q (sumFin f)))

-- 余项限制到 c = 基向量、y = (2, b), 并把 z 放到首位
S₅ : (Pos 3 → Trit) → (Pos 3 → Trit) → (Pos 3 → Trit) → Out 3 → Fin 2 → Fin 3 → Trit
S₅ u v w z x b = Res₅ u v w (δc x) z (r₅ b)

module ResSpan₅ (u v w : Pos 3 → Trit) (r₃ : ℕ) (ρ : RankLE (Fin 2 → Trit) (Out 3) (Pos 3) (Res₅ u v w) r₃) where

  -- 限制到 c = 基向量
  ρX : RankLE (Fin 2) (Out 3) (Pos 3) (λ x z y → Res₅ u v w (δc x) z y) r₃
  ρX = rank-pull (Fin 2) (Res₅ u v w) δc ρ

  -- y 限制到 y = (2, b)
  ρp : RankLE (Fin 3) (Out 3) (Fin 2) (λ b z x → Res₅ u v w (δc x) z (r₅ b)) r₃
  ρp =
    rank-pull (Fin 3) (λ y z x → Res₅ u v w (δc x) z y) r₅
      (rank-swap (λ z y x → Res₅ u v w (δc x) z y) (rank-rot (λ x z y → Res₅ u v w (δc x) z y) ρX))

  -- z 放到首位
  ρS : RankLE (Out 3) (Fin 2) (Fin 3) (S₅ u v w) r₃
  ρS = rank-rot (λ b z x → Res₅ u v w (δc x) z (r₅ b)) ρp

  module SG = SpanGen (Out 3) (Fin 2) (Fin 3) (S₅ u v w) r₃ ρS 2 3 (λ x → x) (λ b → b)

  -- 系数的读法
  α : (Fin 6 → Trit) → Fin 3 → Trit
  α κ b = κ (combine {2} {3} fzero b)

  β : (Fin 6 → Trit) → Fin 3 → Trit
  β κ b = κ (combine {2} {3} (fsuc fzero) b)

  -- 未知量的线性组合: ΣE κ b = Σ_{b′} (α κ b′) ⊗ E₅ u v w b′ b
  ΣE : (Fin 6 → Trit) → Fin 3 → Trit
  ΣE κ b = sumFin (λ b' → (α κ b') ⊗ (E₅ u v w b' b))

  -- 嵌入: x = 0 时系数是 α, x = 1 时是 β ⊕ ΣE（把未知量从 z = (2,k) 处的值里消掉）
  emb₅ : (Fin 6 → Trit) → Fin 2 → Fin 3 → Trit
  emb₅ κ x b = ((δc fzero x) ⊗ (α κ b)) ⊕ ((δc (fsuc fzero) x) ⊗ ((β κ b) ⊕ (ΣE κ b)))

  -- 嵌入后的组合在 z 处的值: 只在 z = (1,k)、(2,k) 处非零, 值是 α κ k、β κ k
  val : (Fin 6 → Trit) → Out 3 → Trit
  val κ (k' , k) = ((δc k' (fsuc fzero)) ⊗ (α κ k)) ⊕ ((δc k' (fsuc (fsuc fzero))) ⊗ (β κ k))

  -- x = 0 那一行的和
  row₀ : ∀ κ k' k → sumFin (λ b → (emb₅ κ fzero b) ⊗ (S₅ u v w (k' , k) fzero b)) ≡
         (((δc k' (fsuc fzero)) ⊗ (α κ k)) ⊕ negate ((δc k' (fsuc (fsuc fzero))) ⊗ (ΣE κ k)))
  row₀ κ k' k =
    trans (sumFin-cong tm₀)
          (trans (sumFin-cong st₀)
                (trans (sumFin-add (λ b → (δc k b) ⊗ ((δc k' (fsuc fzero)) ⊗ (α κ b))) (λ b → (δc k' (fsuc (fsuc fzero))) ⊗ negate ((α κ b) ⊗ (E₅ u v w b k))))
                      (trans (cong (λ t → t ⊕ (sumFin (λ b → (δc k' (fsuc (fsuc fzero))) ⊗ negate ((α κ b) ⊗ (E₅ u v w b k))))) (sumFin-δ (λ b → (δc k' (fsuc fzero)) ⊗ (α κ b)) k))
                            (trans (cong (λ t → ((δc k' (fsuc fzero)) ⊗ (α κ k)) ⊕ t) (sumFin-scale (δc k' (fsuc (fsuc fzero))) (λ b → negate ((α κ b) ⊗ (E₅ u v w b k)))))
                                  (trans (cong (λ t → ((δc k' (fsuc fzero)) ⊗ (α κ k)) ⊕ t) (neg-sum (δc k' (fsuc (fsuc fzero))) (λ b → (α κ b) ⊗ (E₅ u v w b k)))) refl)))))
    where
    -- 一项: 代入显式形状, 再把 x = 0 处的系数读成 α
    tm₀ : ∀ b → ((emb₅ κ fzero b) ⊗ (S₅ u v w (k' , k) fzero b)) ≡ ((α κ b) ⊗ (((δc b k) ⊗ (δc k' (fsuc fzero))) ⊕ negate ((δc k' (fsuc (fsuc fzero))) ⊗ (E₅ u v w b k))))
    tm₀ b =
      trans (cong (λ t → (emb₅ κ fzero b) ⊗ t) (S₅-eval u v w b (δc fzero) k' k))
            (TritSolver.solve 7 (λ a be se r p q e → ((((conₜ T₁) :* a) :+ ((conₜ T₀) :* (be :+ (:- se)))) :* ((r :* (((conₜ T₁) :* p) :+ ((conₜ T₀) :* q))) :+ (:- ((q :* (conₜ T₁)) :* e)))) := (a :* ((r :* p) :+ (:- (q :* e))))) refl (α κ b) (β κ b) (ΣE κ b) (δc b k) (δc k' (fsuc fzero)) (δc k' (fsuc (fsuc fzero))) (E₅ u v w b k))
    -- 一项: 提出公因子, δ 换成 δc k b
    st₀ : ∀ b → ((α κ b) ⊗ (((δc b k) ⊗ (δc k' (fsuc fzero))) ⊕ negate ((δc k' (fsuc (fsuc fzero))) ⊗ (E₅ u v w b k)))) ≡
                 (((δc k b) ⊗ ((δc k' (fsuc fzero)) ⊗ (α κ b))) ⊕ ((δc k' (fsuc (fsuc fzero))) ⊗ negate ((α κ b) ⊗ (E₅ u v w b k))))
    st₀ b =
      trans (cong (λ t → (α κ b) ⊗ ((t ⊗ (δc k' (fsuc fzero))) ⊕ negate ((δc k' (fsuc (fsuc fzero))) ⊗ (E₅ u v w b k)))) (δc-sym b k))
            (TritSolver.solve 5 (λ a r p q e → (a :* ((r :* p) :+ (:- (q :* e)))) := ((r :* (p :* a)) :+ (q :* (:- (a :* e))))) refl (α κ b) (δc k b) (δc k' (fsuc fzero)) (δc k' (fsuc (fsuc fzero))) (E₅ u v w b k))

  -- x = 1 那一行的和
  row₁ : ∀ κ k' k → sumFin (λ b → (emb₅ κ (fsuc fzero) b) ⊗ (S₅ u v w (k' , k) (fsuc fzero) b)) ≡
         ((δc k' (fsuc (fsuc fzero))) ⊗ ((β κ k) ⊕ (ΣE κ k)))
  row₁ κ k' k =
    trans (sumFin-cong tm₁) (trans (sumFin-cong st₁) (sumFin-δ (λ b → (δc k' (fsuc (fsuc fzero))) ⊗ ((β κ b) ⊕ (ΣE κ b))) k))
    where
    tm₁ : ∀ b → ((emb₅ κ (fsuc fzero) b) ⊗ (S₅ u v w (k' , k) (fsuc fzero) b)) ≡
                 (((β κ b) ⊕ (ΣE κ b)) ⊗ ((δc b k) ⊗ (δc k' (fsuc (fsuc fzero)))))
    tm₁ b =
      trans (cong (λ t → (emb₅ κ (fsuc fzero) b) ⊗ t) (S₅-eval u v w b (δc (fsuc fzero)) k' k))
            (TritSolver.solve 7 (λ a be se r p q e → ((((conₜ T₀) :* a) :+ ((conₜ T₁) :* (be :+ se))) :* ((r :* (((conₜ T₀) :* p) :+ ((conₜ T₁) :* q))) :+ (:- ((q :* (conₜ T₀)) :* e)))) := ((be :+ se) :* (r :* q))) refl (α κ b) (β κ b) (ΣE κ b) (δc b k) (δc k' (fsuc fzero)) (δc k' (fsuc (fsuc fzero))) (E₅ u v w b k))
    st₁ : ∀ b → (((β κ b) ⊕ (ΣE κ b)) ⊗ ((δc b k) ⊗ (δc k' (fsuc (fsuc fzero))))) ≡
                 ((δc k b) ⊗ ((δc k' (fsuc (fsuc fzero))) ⊗ ((β κ b) ⊕ (ΣE κ b))))
    st₁ b =
      trans (cong (λ t → ((β κ b) ⊕ (ΣE κ b)) ⊗ (t ⊗ (δc k' (fsuc (fsuc fzero))))) (δc-sym b k))
            (TritSolver.solve 4 (λ be se r q → ((be :+ se) :* (r :* q)) := (r :* (q :* (be :+ se)))) refl (β κ b) (ΣE κ b) (δc k b) (δc k' (fsuc (fsuc fzero))))

  -- ★ 嵌入后的组合就是 val: 未知量的组合 ΣE 在 z = (2, k) 处被消掉
  Wemb : ∀ κ z → (SG.W (emb₅ κ) z) ≡ (val κ z)
  Wemb κ (k' , k) =
    trans (sumFin-sum₂ (λ x → sumFin (λ b → (emb₅ κ x b) ⊗ (S₅ u v w (k' , k) x b))))
          (trans (cong (λ t → t ⊕ (sumFin (λ b → (emb₅ κ (fsuc fzero) b) ⊗ (S₅ u v w (k' , k) (fsuc fzero) b)))) (row₀ κ k' k))
                (trans (cong (λ t → (((δc k' (fsuc fzero)) ⊗ (α κ k)) ⊕ negate ((δc k' (fsuc (fsuc fzero))) ⊗ (ΣE κ k))) ⊕ t) (row₁ κ k' k))
                      (TritSolver.solve 5 (λ p q a be se → (((p :* a) :+ (:- (q :* se))) :+ (q :* (be :+ se))) := ((p :* a) :+ (q :* be))) refl (δc k' (fsuc fzero)) (δc k' (fsuc (fsuc fzero))) (α κ k) (β κ k) (ΣE κ k))))

  -- 读数: z = (1, k) 处读出 α, z = (2, k) 处读出 β
  val-readα : ∀ κ k → (val κ (fsuc fzero , k)) ≡ (α κ k)
  val-readα κ k = TritSolver.solve 2 (λ a be → (((conₜ T₁) :* a) :+ ((conₜ T₀) :* be)) := a) refl (α κ k) (β κ k)

  val-readβ : ∀ κ k → (val κ (fsuc (fsuc fzero) , k)) ≡ (β κ k)
  val-readβ κ k = TritSolver.solve 2 (λ a be → (((conₜ T₀) :* a) :+ ((conₜ T₁) :* be)) := be) refl (α κ k) (β κ k)

-- ★★ 余项至少 6 项: 三个未知量无论取什么, z = (1,k)、(2,k) 六个切片线性无关
res-bound₅ : ∀ r₃ u v w → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) (Res₅ u v w) r₃ → 6 ≤ r₃
res-bound₅ r₃ u v w ρ = lin-dim (λ κ → RS.SG.coord (RS.emb₅ κ)) inj
  where
  module RS = ResSpan₅ u v w r₃ ρ
  -- 坐标相同 ⟹ 组合处处相同 ⟹ α、β 相同 ⟹ 系数向量相同
  inj : ∀ κ κ' → (∀ i → (RS.SG.coord (RS.emb₅ κ)) i ≡ (RS.SG.coord (RS.emb₅ κ')) i) → ∀ j → κ j ≡ κ' j
  inj κ κ' h j = go (combine-surjective {2} {3} j)
    where
    w-eq : ∀ z → (RS.SG.W (RS.emb₅ κ) z) ≡ (RS.SG.W (RS.emb₅ κ') z)
    w-eq z =
      trans (sym (RS.SG.span-full (RS.emb₅ κ) z))
            (trans (sumFin-cong (λ i → cong (λ t → t ⊗ (ra RS.ρS i z)) (h i))) (RS.SG.span-full (RS.emb₅ κ') z))
    v-eq : ∀ z → (RS.val κ z) ≡ (RS.val κ' z)
    v-eq z = trans (sym (RS.Wemb κ z)) (trans (w-eq z) (RS.Wemb κ' z))
    -- x = 0 的系数在 z = (1, k) 处读出, x = 1 的在 z = (2, k) 处读出
    go : Σ (Fin 2) (λ x → Σ (Fin 3) (λ k → (combine {2} {3} x k) ≡ j)) → κ j ≡ κ' j
    go (fzero , k , hij) =
      trans (sym (cong κ hij))
            (trans (trans (sym (RS.val-readα κ k)) (trans (v-eq (fsuc fzero , k)) (RS.val-readα κ' k))) (cong κ' hij))
    go ((fsuc fzero) , k , hij) =
      trans (sym (cong κ hij))
            (trans (trans (sym (RS.val-readβ κ k)) (trans (v-eq (fsuc (fsuc fzero) , k)) (RS.val-readβ κ' k))) (cong κ' hij))

--------------------------------------------------------------------------------
-- §4 主定理
--------------------------------------------------------------------------------

-- 6 ≤ pred (pred (pred r)) ⟹ 9 ≤ r
arith₉ : ∀ r → 6 ≤ pred (pred (pred r)) → 9 ≤ r
arith₉ zero h = ⊥-elim (<⇒≱ (s≤s (≤-step (≤-step (≤-step (≤-step (≤-step (≤-refl))))))) h)
arith₉ (suc zero) h = ⊥-elim (<⇒≱ (s≤s (≤-step (≤-step (≤-step (≤-step (≤-step (≤-refl))))))) h)
arith₉ (suc (suc zero)) h = ⊥-elim (<⇒≱ (s≤s (≤-step (≤-step (≤-step (≤-step (≤-step (≤-refl))))))) h)
arith₉ (suc (suc (suc zero))) h = ⊥-elim (<⇒≱ (s≤s (≤-step (≤-step (≤-step (≤-step (≤-step (≤-refl))))))) h)
arith₉ (suc (suc (suc (suc zero)))) h = ⊥-elim (<⇒≱ (s≤s (≤-step (≤-step (≤-step (≤-step (≤-refl)))))) h)
arith₉ (suc (suc (suc (suc (suc zero))))) h = ⊥-elim (<⇒≱ (s≤s (≤-step (≤-step (≤-step (≤-refl))))) h)
arith₉ (suc (suc (suc (suc (suc (suc zero)))))) h = ⊥-elim (<⇒≱ (s≤s (≤-step (≤-step (≤-refl)))) h)
arith₉ (suc (suc (suc (suc (suc (suc (suc zero))))))) h = ⊥-elim (<⇒≱ (s≤s (≤-step (≤-refl))) h)
arith₉ (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) h = ⊥-elim (<⇒≱ (s≤s (≤-refl)) h)
arith₉ (suc (suc (suc (suc (suc (suc (suc (suc (suc r))))))))) h = m≤m+n 9 r

-- ★★ 轨道 5 的张量至少 9 项（切片轴在第三位的写法）: 三次规范化 ⟹ 余项 r ∸ 3 项, 余项至少 6 项
V₅-bound′ : ∀ r → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) T₅′ r → 9 ≤ r
V₅-bound′ r ρ with normalize₅ r ρ
... | (u , (v , w)) , ρ₃ = arith₉ r (res-bound₅ (pred (pred (pred r))) u v w ρ₃)

-- ★★ 轨道 5 的张量至少 9 项
V₅-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ r → 9 ≤ r
V₅-bound r ρ = V₅-bound′ r ρ′
  where
  -- 对调 (c, y, z) 的后两个: 先对调前两个, 再轮回一次
  ρ₁ : RankLE (Pos 3) (Fin 2 → Trit) (Out 3) (λ y x z → T₅ x y z) r
  ρ₁ = rank-swap T₅ ρ
  ρ′ : RankLE (Fin 2 → Trit) (Out 3) (Pos 3) T₅′ r
  ρ′ = rank-rot (λ y x z → T₅ x y z) ρ₁
