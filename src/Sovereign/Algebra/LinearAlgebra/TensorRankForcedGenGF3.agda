{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankForcedGenGF3
-- M42: forced product 的通用骨架 —— 三次切片规范化、切片张成的计数下界、算术（2026-11-29 登记）。
--
-- 数学背景
--   M41 在工程证书的轨道 5 上把 forced product 做进了内核。骨架是三步:
--     ① 三个单积切片（切片轴在第三位）各经 ★★ slice-normalize（M23）强制吃掉一项, 余项只剩 r ∸ 3 项,
--        并留下三个任意函数（未知量）;
--     ② 余项限制到系数基向量与「其余切片」之后的显式形状 —— 各轨道自己的环恒等式, 不在本件;
--     ③ 取 (系数基向量, 切片指标) 的线性组合把未知量消掉, 得到 d 个线性独立的切片组合,
--        用 M23 的 SpanGen + M38 的 lin-dim 得 d ≤ r ∸ 3。
--   ① 的外壳、③ 的最后一步、以及「d ≤ r ∸ 3 ⟹ d + 3 ≤ r」与具体轨道无关。本件把它们抽出来;
--   轨道 20（M43）建在它们上面。M41 写在本件之前, 仍用自己的内联版本。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 r+3、arith₃: suc d ≤ r ∸ 3 ⟹ suc d + 3 ≤ r;
--   · §2 ★ span-bound: 切片组合的嵌入若单射, 则维数 ≤ 项数;
--   · §3 G¹、G²、R¹、R²、Res（余项的通用定义, 按切片读法 f、g、ζ 参数化）、G¹-val、G²-val、
--     ★ module Normalize3（normalize: 三个单积切片 ⟹ 余项 Res 只有 r ∸ 3 项）。
--
-- 诚实边界
--   · 本件不改进任何下界数字, 只是骨架。数字在 M41（轨道 5: 9）与 M43（轨道 20: 12）。
--   · Normalize3 的前提: 三个单积切片的第一因子相同; 第二因子 g b 在见证点 ω b′ 上取值 δ(b, b′)·t（t ≠ 0）。
--     各轨道要自己提供读法 sl 与 gw。
--   · 骨架能否用于 forced / flatten 之外的叶子（backtracking、degenerate）[未验证·路线推测]。
--
-- 复用（先查后写）: slice-normalize·module SpanGen(TensorRankAlgebraGF3, M23) / RankLE(TensorRankIndexGF3, M22) /
--   lin-dim(Matrix3SubspaceGF3, M38) / δc(GF3Dim) / sumFin·sumFin-cong(GF3LaplacianN) /
--   TritSolver(RingTheory/TritStdlibRing) /
--   <⇒≱·≤-trans·≤-reflexive·+-monoˡ-≤(stdlib Data.Nat.Properties)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankForcedGenGF3 where

open import Data.Nat using (ℕ; zero; suc; pred; _≤_; _+_; z≤n; s≤s)
open import Data.Nat.Properties using (<⇒≱; ≤-trans; ≤-reflexive; +-monoˡ-≤)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (slice-normalize; module SpanGen)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (lin-dim)

open RankLE using (ra)

--------------------------------------------------------------------------------
-- §1 算术
--------------------------------------------------------------------------------

r+3 : ∀ r → (r + 3) ≡ suc (suc (suc r))
r+3 zero = refl
r+3 (suc r) = cong suc (r+3 r)

-- suc d ≤ r ∸ 3 ⟹ suc d + 3 ≤ r。取 suc d 而不是 d: 否则 d = 0、r < 3 时结论不成立。
arith₃ : ∀ d r → suc d ≤ pred (pred (pred r)) → suc d + 3 ≤ r
arith₃ d zero h = ⊥-elim (<⇒≱ (s≤s z≤n) h)
arith₃ d (suc zero) h = ⊥-elim (<⇒≱ (s≤s z≤n) h)
arith₃ d (suc (suc zero)) h = ⊥-elim (<⇒≱ (s≤s z≤n) h)
arith₃ d (suc (suc (suc r))) h = ≤-trans (+-monoˡ-≤ 3 h) (≤-reflexive (r+3 r))

--------------------------------------------------------------------------------
-- §2 切片张成的计数下界
--------------------------------------------------------------------------------

-- ★ 把 SpanGen 的坐标嵌入接上 lin-dim: 若 (Fin d → Trit) 经 emb 进入切片组合后单射（处处取值相同则系数相同）, 则 d ≤ r
span-bound : ∀ (X Y Z : Set) (T : X → Y → Z → Trit) r (ρ : RankLE X Y Z T r) (m n : ℕ) (eY : Fin m → Y) (eZ : Fin n → Z) (d : ℕ) →
  (emb : (Fin d → Trit) → (Fin m → Fin n → Trit)) (val : (Fin d → Trit) → X → Trit) →
  (∀ κ x → (SpanGen.W X Y Z T r ρ m n eY eZ (emb κ)) x ≡ (val κ) x) →
  (∀ κ κ' → (∀ x → (val κ) x ≡ (val κ') x) → ∀ j → κ j ≡ κ' j) →
  d ≤ r
span-bound X Y Z T r ρ m n eY eZ d emb val Wemb val-inj = lin-dim Φ inj
  where
  Φ : (Fin d → Trit) → (Fin r → Trit)
  Φ κ = SpanGen.coord X Y Z T r ρ m n eY eZ (emb κ)
  -- 坐标相同 ⟹ 组合处处相同（SpanGen.span-full）⟹ 系数相同
  inj : ∀ κ κ' → (∀ i → (Φ κ) i ≡ (Φ κ') i) → ∀ j → κ j ≡ κ' j
  inj κ κ' h j = val-inj κ κ' val-eq j
    where
    w-eq : ∀ x → (SpanGen.W X Y Z T r ρ m n eY eZ (emb κ)) x ≡ (SpanGen.W X Y Z T r ρ m n eY eZ (emb κ')) x
    w-eq x = trans (sym (SpanGen.span-full X Y Z T r ρ m n eY eZ (emb κ) x)) (trans (sumFin-cong (λ i → cong (λ t → t ⊗ (ra ρ i x)) (h i))) (SpanGen.span-full X Y Z T r ρ m n eY eZ (emb κ') x))
    -- 再经 Wemb 读成 val
    val-eq : ∀ x → (val κ) x ≡ (val κ') x
    val-eq x = trans (sym (Wemb κ x)) (trans (w-eq x) (Wemb κ' x))

--------------------------------------------------------------------------------
-- §3 三次切片规范化
--------------------------------------------------------------------------------

-- 约定: T : C → Y → Z, 切片轴是 Z; 三个单积切片在 z = ζ b 处: T c y (ζ b) = f c ⊗ g b y, 第一因子都是 f。
-- 下面五个定义只依赖读法 f、g、ζ, 与分解无关; 余项下界的叙述（各轨道自己的 §3）直接引用它们。

-- 第二、三次规范化时单积切片的第二因子: 减掉前面强制项在这片切片上的贡献
G¹ : ∀ {Y Z : Set} (g : Fin 3 → Y → Trit) (ζ : Fin 3 → Z) (u : Z → Trit) → Y → Trit
G¹ g ζ u y = ((g (fsuc fzero) y) ⊕ (negate ((u (ζ (fsuc fzero))) ⊗ (g fzero y))))

G² : ∀ {Y Z : Set} (g : Fin 3 → Y → Trit) (ζ : Fin 3 → Z) (u v : Z → Trit) → Y → Trit
G² g ζ u v y = (((g (fsuc (fsuc fzero)) y) ⊕ (negate ((u (ζ (fsuc (fsuc fzero)))) ⊗ (g fzero y)))) ⊕ (negate ((v (ζ (fsuc (fsuc fzero)))) ⊗ (G¹ g ζ u y))))

-- 第一、二次规范化后的余项（slice-normalize 给出的余项按定义展开后的形状）
R¹ : ∀ {C Y Z : Set} (T : C → Y → Z → Trit) (f : C → Trit) (g : Fin 3 → Y → Trit) (u : Z → Trit) → C → Y → Z → Trit
R¹ T f g u c y z = ((T c y z) ⊕ (negate ((f c) ⊗ ((g fzero y) ⊗ (u z)))))

R² : ∀ {C Y Z : Set} (T : C → Y → Z → Trit) (f : C → Trit) (g : Fin 3 → Y → Trit) (ζ : Fin 3 → Z) (u v : Z → Trit) → C → Y → Z → Trit
R² T f g ζ u v c y z = ((R¹ T f g u c y z) ⊕ (negate ((f c) ⊗ ((G¹ g ζ u y) ⊗ (v z)))))

-- 三次规范化后的余项（u、v、w 是三次规范化各自留下的任意函数）
Res : ∀ {C Y Z : Set} (T : C → Y → Z → Trit) (f : C → Trit) (g : Fin 3 → Y → Trit) (ζ : Fin 3 → Z) (u v w : Z → Trit) → C → Y → Z → Trit
Res T f g ζ u v w c y z = ((R² T f g ζ u v c y z) ⊕ (negate ((f c) ⊗ ((G² g ζ u v y) ⊗ (w z)))))

-- G¹ 在见证点上的值（g b (ω b′) = δ(b, b′)·t）
G¹-val : ∀ {Y Z : Set} (g : Fin 3 → Y → Trit) (ζ : Fin 3 → Z) (ω : Fin 3 → Y) (t : Trit) (gw : ∀ b b′ → (g b (ω b′)) ≡ ((δc b b′) ⊗ t)) →
  ∀ u b′ → (G¹ g ζ u (ω b′)) ≡ (((δc (fsuc fzero) b′) ⊗ t) ⊕ (negate ((u (ζ (fsuc fzero))) ⊗ ((δc fzero b′) ⊗ t))))
G¹-val g ζ ω t gw u b′ = (trans (cong (λ q → (q ⊕ (negate ((u (ζ (fsuc fzero))) ⊗ (g fzero (ω b′)))))) (gw (fsuc fzero) b′)) (cong (λ q → (((δc (fsuc fzero) b′) ⊗ t) ⊕ (negate ((u (ζ (fsuc fzero))) ⊗ q)))) (gw fzero b′)))

-- G² 在见证点上的值（里层的 G¹ 不展开）
G²-val : ∀ {Y Z : Set} (g : Fin 3 → Y → Trit) (ζ : Fin 3 → Z) (ω : Fin 3 → Y) (t : Trit) (gw : ∀ b b′ → (g b (ω b′)) ≡ ((δc b b′) ⊗ t)) →
  ∀ u v b′ → (G² g ζ u v (ω b′)) ≡ ((((δc (fsuc (fsuc fzero)) b′) ⊗ t) ⊕ (negate ((u (ζ (fsuc (fsuc fzero)))) ⊗ ((δc fzero b′) ⊗ t)))) ⊕ (negate ((v (ζ (fsuc (fsuc fzero)))) ⊗ (G¹ g ζ u (ω b′)))))
G²-val g ζ ω t gw u v b′ = (trans (cong (λ q → ((q ⊕ (negate ((u (ζ (fsuc (fsuc fzero)))) ⊗ (g fzero (ω b′))))) ⊕ (negate ((v (ζ (fsuc (fsuc fzero)))) ⊗ (G¹ g ζ u (ω b′)))))) (gw (fsuc (fsuc fzero)) b′)) (cong (λ q → ((((δc (fsuc (fsuc fzero)) b′) ⊗ t) ⊕ (negate ((u (ζ (fsuc (fsuc fzero)))) ⊗ q))) ⊕ (negate ((v (ζ (fsuc (fsuc fzero)))) ⊗ (G¹ g ζ u (ω b′)))))) (gw fzero b′)))

-- ★ 三个单积切片 ⟹ 余项 Res 只有 r ∸ 3 项。
--   前提: sl 给出切片读法; 见证点 ω b′ 上 g b (ω b′) = δ(b, b′)·t, t ≠ 0（gw、t₀）; f c₀ = 1（c₀ 是保证非零的系数）。
module Normalize3 (C Y Z : Set) (T : C → Y → Z → Trit) (ζ : Fin 3 → Z) (f : C → Trit) (g : Fin 3 → Y → Trit)
                  (sl : ∀ b c y → (T c y (ζ b)) ≡ ((f c) ⊗ (g b y)))
                  (ω : Fin 3 → Y) (t : Trit) (gw : ∀ b b′ → (g b (ω b′)) ≡ ((δc b b′) ⊗ t)) (t₀ : t ≢ T₀)
                  (c₀ : C) (fv : (f c₀) ≡ T₁) where

  normalize : ∀ r (ρ : RankLE C Y Z T r) → Σ ((Z → Trit) × ((Z → Trit) × (Z → Trit))) (λ uvw → RankLE C Y Z (Res T f g ζ (proj₁ uvw) (proj₁ (proj₂ uvw)) (proj₂ (proj₂ uvw))) (pred (pred (pred r))))
  normalize r ρ = (w⁰ , (w¹ , w²)) , ρ³
    where
    -- 见证点 ω 0: g 0 取 t, 其余取 0
    lem₀ : (f c₀) ⊗ (g fzero (ω fzero)) ≡ t
    lem₀ = (trans (cong (λ q → ((f c₀) ⊗ q)) (gw fzero fzero)) (trans (cong (λ a → (a ⊗ ((δc {3} fzero fzero) ⊗ t))) fv) (TritSolver.solve 2 (λ x t → (conₜ T₁) :* ((conₜ T₁) :* t) := t) refl (f c₀) t)))

    nz₀ : (f c₀) ⊗ (g fzero (ω fzero)) ≢ T₀
    nz₀ h = t₀ (trans (sym lem₀) h)

    n1 = slice-normalize T (ζ fzero) f (g fzero) (sl fzero) c₀ (ω fzero) nz₀ ρ

    w⁰ : Z → Trit
    w⁰ = proj₁ n1

    ρ¹ : RankLE C Y Z (R¹ T f g w⁰) (pred r)
    ρ¹ = proj₂ (proj₂ n1)

    -- 第二切片: 余项在这片切片上仍是单积 f ⊗ G¹ g ζ w⁰
    sl₁ : ∀ c y → (R¹ T f g w⁰ c y (ζ (fsuc fzero))) ≡ ((f c) ⊗ (G¹ g ζ w⁰ y))
    sl₁ c y = (trans (cong (λ q → (q ⊕ (negate ((f c) ⊗ ((g fzero y) ⊗ (w⁰ (ζ (fsuc fzero)))))))) (sl (fsuc fzero) c y)) (TritSolver.solve 4 (λ fc g₁ g₀ ws → ((fc :* g₁) :+ :- (fc :* (g₀ :* ws))) := (fc :* (g₁ :+ :- (ws :* g₀)))) refl (f c) (g (fsuc fzero) y) (g fzero y) (w⁰ (ζ (fsuc fzero)))))

    -- 见证点 ω 1: g 0 与未知量相乘后为零
    lem₁ : (f c₀) ⊗ (G¹ g ζ w⁰ (ω (fsuc fzero))) ≡ t
    lem₁ = (trans (cong (λ q → ((f c₀) ⊗ q)) (G¹-val g ζ ω t gw w⁰ (fsuc fzero))) (trans (cong (λ a → (a ⊗ (((δc {3} (fsuc fzero) (fsuc fzero)) ⊗ t) ⊕ (negate ((w⁰ (ζ (fsuc fzero))) ⊗ ((δc {3} fzero (fsuc fzero)) ⊗ t)))))) fv) (TritSolver.solve 2 (λ a t → (conₜ T₁) :* (((conₜ T₁) :* t) :+ :- (a :* ((conₜ T₀) :* t))) := t) refl (w⁰ (ζ (fsuc fzero))) t)))

    nz₁ : (f c₀) ⊗ (G¹ g ζ w⁰ (ω (fsuc fzero))) ≢ T₀
    nz₁ h = t₀ (trans (sym lem₁) h)

    n2 = slice-normalize (R¹ T f g w⁰) (ζ (fsuc fzero)) f (G¹ g ζ w⁰) sl₁ c₀ (ω (fsuc fzero)) nz₁ ρ¹

    w¹ : Z → Trit
    w¹ = proj₁ n2

    ρ² : RankLE C Y Z (R² T f g ζ w⁰ w¹) (pred (pred r))
    ρ² = proj₂ (proj₂ n2)

    -- 第三切片: 余项在这片切片上是单积 f ⊗ G² g ζ w⁰ w¹
    sl₂ : ∀ c y → (R² T f g ζ w⁰ w¹ c y (ζ (fsuc (fsuc fzero)))) ≡ ((f c) ⊗ (G² g ζ w⁰ w¹ y))
    sl₂ c y = (trans (cong (λ q → ((q ⊕ (negate ((f c) ⊗ ((g fzero y) ⊗ (w⁰ (ζ (fsuc (fsuc fzero)))))))) ⊕ (negate ((f c) ⊗ ((G¹ g ζ w⁰ y) ⊗ (w¹ (ζ (fsuc (fsuc fzero))))))))) (sl (fsuc (fsuc fzero)) c y)) (TritSolver.solve 6 (λ fc g₂ g₀ ws g₁ vs → (((fc :* g₂) :+ :- (fc :* (g₀ :* ws))) :+ :- (fc :* (g₁ :* vs))) := (fc :* ((g₂ :+ :- (ws :* g₀)) :+ :- (vs :* g₁)))) refl (f c) (g (fsuc (fsuc fzero)) y) (g fzero y) (w⁰ (ζ (fsuc (fsuc fzero)))) (G¹ g ζ w⁰ y) (w¹ (ζ (fsuc (fsuc fzero))))))

    -- 见证点 ω 2: g 0 与 G¹ g ζ w⁰ 在那里都为零
    lem₂ : (f c₀) ⊗ (G² g ζ w⁰ w¹ (ω (fsuc (fsuc fzero)))) ≡ t
    lem₂ = (trans (cong (λ q → ((f c₀) ⊗ q)) (G²-val g ζ ω t gw w⁰ w¹ (fsuc (fsuc fzero)))) (trans (cong (λ a → (a ⊗ ((((δc {3} (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ⊗ t) ⊕ (negate ((w⁰ (ζ (fsuc (fsuc fzero)))) ⊗ ((δc {3} fzero (fsuc (fsuc fzero))) ⊗ t)))) ⊕ (negate ((w¹ (ζ (fsuc (fsuc fzero)))) ⊗ (G¹ g ζ w⁰ (ω (fsuc (fsuc fzero))))))))) fv) (trans (cong (λ q → (T₁ ⊗ ((((δc {3} (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ⊗ t) ⊕ (negate ((w⁰ (ζ (fsuc (fsuc fzero)))) ⊗ ((δc {3} fzero (fsuc (fsuc fzero))) ⊗ t)))) ⊕ (negate ((w¹ (ζ (fsuc (fsuc fzero)))) ⊗ q))))) (G¹-val g ζ ω t gw w⁰ (fsuc (fsuc fzero)))) (TritSolver.solve 4 (λ a₁ a₂ b t → (conₜ T₁) :* ((((conₜ T₁) :* t) :+ :- (a₂ :* ((conₜ T₀) :* t))) :+ :- (b :* (((conₜ T₀) :* t) :+ :- (a₁ :* ((conₜ T₀) :* t))))) := t) refl (w⁰ (ζ (fsuc fzero))) (w⁰ (ζ (fsuc (fsuc fzero)))) (w¹ (ζ (fsuc (fsuc fzero)))) t))))

    nz₂ : (f c₀) ⊗ (G² g ζ w⁰ w¹ (ω (fsuc (fsuc fzero)))) ≢ T₀
    nz₂ h = t₀ (trans (sym lem₂) h)

    n3 = slice-normalize (R² T f g ζ w⁰ w¹) (ζ (fsuc (fsuc fzero))) f (G² g ζ w⁰ w¹) sl₂ c₀ (ω (fsuc (fsuc fzero))) nz₂ ρ²

    w² : Z → Trit
    w² = proj₁ n3

    ρ³ = proj₂ (proj₂ n3)
