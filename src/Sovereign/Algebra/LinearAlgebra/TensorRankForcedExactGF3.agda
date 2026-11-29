{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankForcedExactGF3
-- M44: forced product 两片叶子的真实秩 —— 轨道 20 上的张量秩恰为 12, 轨道 5 上的恰为 9（2026-11-29 登记）。
--
-- 数学背景
--   M41 / M43 证明了下界（≥ 9、≥ 12）, 但没有给出分解, 所以当时只能写「真实秩 [直觉·未验证]」。这里把上界补上。
--   结构: 把 ⟨3,3,3⟩ 的三线性型限制到一个由基矩阵 B 张成的子空间 V 上, 得到张量 TB B。按 Y、Z 的列切开:
--     TB B c (a, b) (k′, k) = [b = k]·(par B c)(k′, a),
--   所以每一个列 k 上是同一个 3×3×3 小张量 𝒯(c; u; v) = Σ_{k′, a} (par B c)(k′, a)·u(a)·v(k′)。
--   若每个基矩阵都是若干秩 1 矩阵 (系数·e_u·e_vᵀ) 之和, 共 P 块, 则 𝒯 有 P 项分解, TB B 有 P·3 项分解:
--     项 = (系数 ⊗ c_t) ⊗ ([a = v][b = k]) ⊗ ([k′ = u][k = k]), 指标是 (块, 列)。
--   · 轨道 20: V₂₀ = span{E₁₂ + 2·E₂₀, E₂₁, E₂₂} 的 4 个秩 1 块 ⟹ 12 项分解, 与 M43 的下界 12 相合 ⟹ 秩恰为 12。
--   · 轨道 5:  V₅ = span{E₁₂ + 2·E₂₁, E₂₂} 的 3 个秩 1 块 ⟹ 9 项分解, 与 M41 的下界 9 相合 ⟹ 秩恰为 9。
--   也就是说, 工程证书这两片 forced product 叶子的界都是紧的。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · ★ module DiagBlock（dec: 基矩阵都是秩 1 块的线性组合 ⟹ TB B 有 P·3 项分解）;
--   · 轨道 20 的表 bas₂₀ sgn₂₀ rw₂₀ cl₂₀、★ pieces₂₀、dec₂₀、★★ T₂₀-min（12 项分解存在, 且任何分解至少 12 项）;
--   · 轨道 5 的表 bas₅ sgn₅ rw₅ cl₅、★ pieces₅、dec₅、★★ T₅-min（9 项分解存在, 且任何分解至少 9 项）。
--
-- 诚实边界
--   · 只对这两片叶子给出了精确秩; 别的子空间上的界是否紧 [未验证·路线推测]。
--   · 「限制到 V 上的张量 ≥ 3·(张成 V 所需秩 1 矩阵的最少个数)」在一般情形下是否成立 [直觉·未验证]
--     （这里两片是由 forced product 的下界另外保证的, 本件只给了上界方向）。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: sumFin-combine·sumFin-⊗ʳ(TensorRankPowGF3) / SL-eval(M36) / par·TB(M38) / sumFin-sum₂·sumFin-sum₃(M39) /
--   RankLE(TensorRankIndexGF3, M22) / sumFin-scale(TensorRankAlgebraGF3, M23) / δc·sumFin-δ(GF3Dim) / δc-sym(TensorRankFlattenGF3) /
--   B₅·T₅·V₅-bound(TensorRankForced3GF3, M41) / B₂₀·T₂₀·V₂₀-bound(TensorRankForced3bGF3, M43) /
--   remQuot·combine(Data.Fin) / remQuot-combine(Data.Fin.Properties) / TritSolver(RingTheory/TritStdlibRing)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankForcedExactGF3 where

open import Data.Nat using (ℕ; _≤_; _*_)
open import Data.Fin using (Fin; combine; remQuot) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (δc-sym)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL-eval)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3 using (sumFin-sum₂; sumFin-sum₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-combine; sumFin-⊗ʳ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (B₅; T₅; V₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3bGF3 using (B₂₀; T₂₀; V₂₀-bound)
open RankLE using (ra; rb; rc; rank-eq)

--------------------------------------------------------------------------------
-- §1 ★ 通用件: 秩 1 块 ⟹ P·3 项分解
--------------------------------------------------------------------------------

-- 基矩阵 B (t p) 含有秩 1 块 (系数 coef p)·e_{u p}·e_{v p}ᵀ; 前提 H 是 par B 的读法。
--   结论: TB B 有 P·3 项分解, 指标 Fin (P·3) 经 combine 读成 (块 p, 列 k)。
module DiagBlock (n : ℕ) (B : Fin n → Mat₃) (P : ℕ)
                 (t : Fin P → Fin n) (coef : Fin P → Trit) (u v : Fin P → Fin 3)
                 (H : ∀ c k' a → (par B c k' a) ≡ sumFin (λ p → ((coef p) ⊗ (c (t p))) ⊗ ((δc k' (u p)) ⊗ (δc a (v p))))) where

  -- 指标的读法: p 是块的编号, k 是 Y、Z 的列
  π₁ : Fin (P * 3) → Fin P
  π₁ i = proj₁ (remQuot {P} 3 i)

  π₂ : Fin (P * 3) → Fin 3
  π₂ i = proj₂ (remQuot {P} 3 i)

  fa : Fin (P * 3) → (Fin n → Trit) → Trit
  fa i c = (coef (π₁ i)) ⊗ (c (t (π₁ i)))

  fb : Fin (P * 3) → Pos 3 → Trit
  fb i (a , b) = (δc a (v (π₁ i))) ⊗ (δc b (π₂ i))

  fc : Fin (P * 3) → Out 3 → Trit
  fc i (k' , k) = (δc k' (u (π₁ i))) ⊗ (δc k (π₂ i))

  -- 读法: 在 combine p k 处就是第 p 块、第 k 列
  read-a : ∀ p k c → (fa (combine p k) c) ≡ ((coef p) ⊗ (c (t p)))
  read-a p k c = cong (λ q → (coef (proj₁ q)) ⊗ (c (t (proj₁ q)))) (remQuot-combine p k)

  read-b : ∀ p k a b → (fb (combine p k) (a , b)) ≡ ((δc a (v p)) ⊗ (δc b k))
  read-b p k a b = cong (λ q → (δc a (v (proj₁ q))) ⊗ (δc b (proj₂ q))) (remQuot-combine p k)

  read-c : ∀ p j k' k → (fc (combine p j) (k' , k)) ≡ ((δc k' (u p)) ⊗ (δc k j))
  read-c p j k' k = cong (λ q → (δc k' (u (proj₁ q))) ⊗ (δc k (proj₂ q))) (remQuot-combine p j)

  -- 一个块之内、与 j 无关的那部分
  core : (Fin n → Trit) → Fin 3 → Fin 3 → Fin 3 → Fin P → Trit
  core c a b k' p = ((coef p) ⊗ (c (t p))) ⊗ ((δc a (v p)) ⊗ (δc k' (u p)))

  -- 一个块之内、列 j 上: [b = j] 与 [k = j] 同时成立只有 j = b = k, 所以 Σ_j C ⊗ ([b = j] ⊗ [k = j]) = C ⊗ [b = k]
  inner : ∀ (C : Trit) (b k : Fin 3) → sumFin (λ j → C ⊗ ((δc b j) ⊗ (δc k j))) ≡ (C ⊗ (δc b k))
  inner C b k =
    trans (sumFin-scale C (λ j → (δc b j) ⊗ (δc k j)))
          (cong (λ q → C ⊗ q) (trans (sumFin-δ (λ j → δc k j) b) (δc-sym k b)))

  -- 一项: 把 combine 处的三个因子读出来
  term-read : ∀ c a b k' k p j → ((fa (combine p j) c) ⊗ ((fb (combine p j) (a , b)) ⊗ (fc (combine p j) (k' , k)))) ≡ (((coef p) ⊗ (c (t p))) ⊗ (((δc a (v p)) ⊗ (δc b j)) ⊗ ((δc k' (u p)) ⊗ (δc k j))))
  term-read c a b k' k p j = (trans (cong (λ q → (q ⊗ ((fb (combine p j) (a , b)) ⊗ (fc (combine p j) (k' , k))))) (read-a p j c)) (trans (cong (λ q → (((coef p) ⊗ (c (t p))) ⊗ (q ⊗ (fc (combine p j) (k' , k))))) (read-b p j a b)) (cong (λ q → (((coef p) ⊗ (c (t p))) ⊗ (((δc a (v p)) ⊗ (δc b j)) ⊗ q))) (read-c p j k' k))))

  -- 一项: 提出与 j 无关的部分
  term-eq : ∀ c a b k' k p j → (((coef p) ⊗ (c (t p))) ⊗ (((δc a (v p)) ⊗ (δc b j)) ⊗ ((δc k' (u p)) ⊗ (δc k j)))) ≡ ((core c a b k' p) ⊗ ((δc b j) ⊗ (δc k j)))
  term-eq c a b k' k p j = (TritSolver.solve 6 (λ cf ct dv bj du kj → ((cf :* ct) :* ((dv :* bj) :* (du :* kj))) := (((cf :* ct) :* (dv :* du)) :* (bj :* kj))) refl (coef p) (c (t p)) (δc a (v p)) (δc b j) (δc k' (u p)) (δc k j))

  -- 一个块: 属于块 p 的那一行加起来, 等于 core ⊗ [b = k]
  block : ∀ c a b k' k p →
    sumFin (λ j → (fa (combine p j) c) ⊗ ((fb (combine p j) (a , b)) ⊗ (fc (combine p j) (k' , k)))) ≡ ((core c a b k' p) ⊗ (δc b k))
  block c a b k' k p = (trans (sumFin-cong (λ j → term-read c a b k' k p j))
          (trans (sumFin-cong (λ j → term-eq c a b k' k p j)) (inner (core c a b k' p) b k)))

  -- 块的核心就是 H 的求和项（两个 δ 换了次序）
  core-eq : ∀ c a b k' p → (core c a b k' p) ≡ (((coef p) ⊗ (c (t p))) ⊗ ((δc k' (u p)) ⊗ (δc a (v p))))
  core-eq c a b k' p = (TritSolver.solve 4 (λ cf ct dv du → ((cf :* ct) :* (dv :* du)) := ((cf :* ct) :* (du :* dv))) refl (coef p) (c (t p)) (δc a (v p)) (δc k' (u p)))

  -- ★ P·3 项分解
  dec : RankLE (Fin n → Trit) (Pos 3) (Out 3) (TB B) (P * 3)
  dec = record { ra = fa ; rb = fb ; rc = fc ; rank-eq = rank-eq′ }
    where
    rank-eq′ : ∀ c y z → sumFin (λ i → (fa i c) ⊗ ((fb i y) ⊗ (fc i z))) ≡ (TB B c y z)
    rank-eq′ c (a , b) (k' , k) = (trans (sumFin-combine P 3 (λ i → (fa i c) ⊗ ((fb i (a , b)) ⊗ (fc i (k' , k)))))
        (trans (sumFin-cong (block c a b k' k))
                (trans (sumFin-⊗ʳ (λ p → (core c a b k' p)) (δc b k))
                        (trans (cong (λ q → q ⊗ (δc b k)) (sumFin-cong (λ p → core-eq c a b k' p)))
                                (trans (cong (λ q → q ⊗ (δc b k)) (sym (H c k' a)))
                                        (sym (SL-eval (par B c) a b k' k)))))))

--------------------------------------------------------------------------------
-- §2 轨道 20: 12 项分解
--------------------------------------------------------------------------------

-- V₂₀ 的四个秩 1 块: (所属基矩阵, 系数, 行, 列) = (0, 1, 1, 2) (0, 2, 2, 0) (1, 1, 2, 1) (2, 1, 2, 2)
bas₂₀ : Fin 4 → Fin 3
bas₂₀ fzero = fzero
bas₂₀ (fsuc fzero) = fzero
bas₂₀ (fsuc (fsuc fzero)) = (fsuc fzero)
bas₂₀ (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))

sgn₂₀ : Fin 4 → Trit
sgn₂₀ fzero = T₁
sgn₂₀ (fsuc fzero) = T₂
sgn₂₀ (fsuc (fsuc fzero)) = T₁
sgn₂₀ (fsuc (fsuc (fsuc fzero))) = T₁

rw₂₀ : Fin 4 → Fin 3
rw₂₀ fzero = (fsuc fzero)
rw₂₀ (fsuc fzero) = (fsuc (fsuc fzero))
rw₂₀ (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
rw₂₀ (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))

cl₂₀ : Fin 4 → Fin 3
cl₂₀ fzero = (fsuc (fsuc fzero))
cl₂₀ (fsuc fzero) = fzero
cl₂₀ (fsuc (fsuc fzero)) = (fsuc fzero)
cl₂₀ (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))

-- ★ 参数化的读法: par B₂₀ c 在 (k′, a) 处就是这四块之和
pieces₂₀ : ∀ c k' a → (par B₂₀ c k' a) ≡ sumFin (λ p → ((sgn₂₀ p) ⊗ (c (bas₂₀ p))) ⊗ ((δc k' (rw₂₀ p)) ⊗ (δc a (cl₂₀ p))))
pieces₂₀ c k' a = trans (sumFin-sum₃ (λ j → (c j) ⊗ (B₂₀ j k' a))) (TritSolver.solve 9 (λ c0 c1 c2 dk0 dk1 dk2 da0 da1 da2 → ((c0 :* ((dk1 :* da2) :+ ((conₜ T₂) :* (dk2 :* da0)))) :+ ((c1 :* (dk2 :* da1)) :+ (c2 :* (dk2 :* da2)))) := ((((conₜ T₁) :* c0) :* (dk1 :* da2)) :+ ((((conₜ T₂) :* c0) :* (dk2 :* da0)) :+ ((((conₜ T₁) :* c1) :* (dk2 :* da1)) :+ ((((conₜ T₁) :* c2) :* (dk2 :* da2)) :+ (conₜ T₀)))))) refl (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero))) (δc k' fzero) (δc k' (fsuc fzero)) (δc k' (fsuc (fsuc fzero))) (δc a fzero) (δc a (fsuc fzero)) (δc a (fsuc (fsuc fzero))))

-- ★ 12 项分解
dec₂₀ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ 12
dec₂₀ = DiagBlock.dec 3 B₂₀ 4 bas₂₀ sgn₂₀ rw₂₀ cl₂₀ pieces₂₀

-- ★★ T₂₀ 的秩恰为 12: 有 12 项分解, 且任何分解至少 12 项（下界是 M43 的 ★★ V₂₀-bound）
T₂₀-min : Σ ℕ (λ r → (RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ r) × (∀ s → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ s → r ≤ s))
T₂₀-min = 12 , (dec₂₀ , V₂₀-bound)

--------------------------------------------------------------------------------
-- §3 轨道 5: 9 项分解
--------------------------------------------------------------------------------

-- V₅ 的三个秩 1 块: (所属基矩阵, 系数, 行, 列) = (0, 1, 1, 2) (0, 2, 2, 1) (1, 1, 2, 2)
bas₅ : Fin 3 → Fin 2
bas₅ fzero = fzero
bas₅ (fsuc fzero) = fzero
bas₅ (fsuc (fsuc fzero)) = (fsuc fzero)

sgn₅ : Fin 3 → Trit
sgn₅ fzero = T₁
sgn₅ (fsuc fzero) = T₂
sgn₅ (fsuc (fsuc fzero)) = T₁

rw₅ : Fin 3 → Fin 3
rw₅ fzero = (fsuc fzero)
rw₅ (fsuc fzero) = (fsuc (fsuc fzero))
rw₅ (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))

cl₅ : Fin 3 → Fin 3
cl₅ fzero = (fsuc (fsuc fzero))
cl₅ (fsuc fzero) = (fsuc fzero)
cl₅ (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))

-- ★ 参数化的读法: par B₅ c 在 (k′, a) 处就是这三块之和
pieces₅ : ∀ c k' a → (par B₅ c k' a) ≡ sumFin (λ p → ((sgn₅ p) ⊗ (c (bas₅ p))) ⊗ ((δc k' (rw₅ p)) ⊗ (δc a (cl₅ p))))
pieces₅ c k' a = trans (sumFin-sum₂ (λ j → (c j) ⊗ (B₅ j k' a))) (TritSolver.solve 8 (λ c0 c1 dk0 dk1 dk2 da0 da1 da2 → ((c0 :* ((dk1 :* da2) :+ ((conₜ T₂) :* (dk2 :* da1)))) :+ (c1 :* (dk2 :* da2))) := ((((conₜ T₁) :* c0) :* (dk1 :* da2)) :+ ((((conₜ T₂) :* c0) :* (dk2 :* da1)) :+ ((((conₜ T₁) :* c1) :* (dk2 :* da2)) :+ (conₜ T₀))))) refl (c fzero) (c (fsuc fzero)) (δc k' fzero) (δc k' (fsuc fzero)) (δc k' (fsuc (fsuc fzero))) (δc a fzero) (δc a (fsuc fzero)) (δc a (fsuc (fsuc fzero))))

-- ★ 9 项分解
dec₅ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ 9
dec₅ = DiagBlock.dec 2 B₅ 3 bas₅ sgn₅ rw₅ cl₅ pieces₅

-- ★★ T₅ 的秩恰为 9: 有 9 项分解, 且任何分解至少 9 项（下界是 M41 的 ★★ V₅-bound）
T₅-min : Σ ℕ (λ r → (RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ r) × (∀ s → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ s → r ≤ s))
T₅-min = 9 , (dec₅ , V₅-bound)
