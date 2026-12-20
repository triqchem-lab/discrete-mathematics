{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Application.Problems.RH.BoundarySquare
-- 边界的几何含义（平方件）：t = 0 的曲线在偶扩张 2k 处，本征值是 3ᵏ·i——它在 ℤ[i] 里是平方，
-- 在 Z[ω] 里不是平方。
--
-- 数学背景：迹为 0 的 x ∈ Z[ω] 满足 x² = −N x（trace-zero-square）。所以
--   · 奇扩张 2k + 1：N = 3·9ᵏ，x² = −3·9ᵏ 在 Z[ω] 里**有**解，就是 π^(2k+1)，π = √−3 = 1 + 2ω
--     （square-in-Zomega-odd）；
--   · 偶扩张 2k：N = 9ᵏ，x² = −9ᵏ 在 Z[ω] 里**没有**解（no-square-in-Zomega），
--     而在 ℤ[i] 里**有**解，就是 3ᵏ·i（square-in-Gaussian，用 Foundation/Gaussian 的 Z[i]）。
--   no-square-in-Zomega 的证法：设 (a + bω)² = −9ᵏ。虚部为零给出 b·(2a − b) = 0。
--     ① b = 0：a² = −9ᵏ，平方不是负数，矛盾；
--     ② 2a − b = 0：迹为零，实部给出 N = 9ᵏ——这正是 BoundaryFrobenius 的边界（no-trace-zero-Zomega）。
--
-- 本件（0 postulate / 0 条 REWRITE 规则；--rewriting 旗标由 Eisenstein / Gaussian 传染，本模块无规则）：
--   辅助引理一律带 bsq- 前缀（库内已有同名不同型的 pow3-pos / shift 等），★ 定理不带前缀。
--   §1 pow3 的加法分解与正性：bsq-pow3-add / bsq-pow3-sq / bsq-pow3-suc（存在形, 从库内既有的
--      NoNormT0General.pow3-pos 非零形推出）
--   §2 ℤ 上的四条事实：bsq-sum-zero / bsq-shift / bsq-pos≢neg / bsq-sq-neg / bsq-zero-product
--   §3 Z[ω]：bsq-eis-inj / ★ char-poly（x² + N·x = (tr x)·x）/ ★ trace-zero-square /
--        bsq-im-identity / bsq-norm-add / bsq-square-root-split / ★ no-square-in-Zomega /
--        ★ square-in-Zomega-odd
--   §4 ℤ[i]：★ square-in-Gaussian
--

-- 诚实边界：
--   · 「本征值是 3ᵏ·i」在本模块里的形式是：−9ᵏ 在 ℤ[i] 里有一个平方根、在 Z[ω] 里没有。
--     没有陈述「ℚ(i) ∩ Z[ω] = ℤ」，也没有把 ℚ(i) 做成域。
--   · 「t = 0 的曲线的本征值满足 x² = −N」里，「曲线的本征值」这一步是 Weil 定理，库内没有；
--     本模块只对抽象的 x ∈ Z[ω] 陈述（trace-zero-square）。

module Sovereign.Application.Problems.RH.BoundarySquare where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as ℕp
open import Data.Integer using (ℤ; +_; -[1+_]; 0ℤ; -_; ≢-nonZero)
import Data.Integer as ℤm
import Data.Integer.Properties as ℤp
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open ≡-Reasoning
import Data.Integer.Solver as ℤS
open ℤS.+-*-Solver
  renaming (_:=_ to _:=ℓ_; _:+_ to _:+ℓ_; _:*_ to _:*ℓ_; _:-_ to _:-ℓ_; :-_ to :-ℓ_; con to conᶻ; solve to solveℓ)
import Sovereign.Foundation.Eisenstein as E
import Sovereign.Foundation.Gaussian as GI
import Sovereign.Algebra.RingTheory.DiscriminantMatch as D
import Sovereign.Application.Problems.RH.NoNormT0Even as N
import Sovereign.Application.Problems.RH.NoNormT0General as G
open N.NoNormPrelude using (pow3; dub; dub-suc)
import Sovereign.Application.Problems.RH.WitnessViaFrobenius as M4
import Sovereign.Application.Problems.RH.BoundaryFrobenius as M5

--------------------------------------------------------------------------------
-- §1 3 的幂：加法分解与正性
--------------------------------------------------------------------------------

bsq-pow3-add : ∀ a b → pow3 (a + b) ≡ pow3 a * pow3 b
bsq-pow3-add zero b = sym (ℕp.*-identityˡ (pow3 b))
bsq-pow3-add (suc a) b = begin
    pow3 (suc a + b)
      ≡⟨⟩
    3 * pow3 (a + b)
      ≡⟨ cong (λ z → 3 * z) (bsq-pow3-add a b) ⟩
    3 * (pow3 a * pow3 b)
      ≡⟨ sym (ℕp.*-assoc 3 (pow3 a) (pow3 b)) ⟩
    (3 * pow3 a) * pow3 b
      ≡⟨⟩
    pow3 (suc a) * pow3 b
      ∎

-- 9ᵏ = 3ᵏ·3ᵏ
bsq-pow3-sq : ∀ k → pow3 (dub k) ≡ pow3 k * pow3 k
bsq-pow3-sq k = bsq-pow3-add k k

-- 3ᵉ ≥ 1（存在形）。非零形是库内既有的 NoNormT0General.pow3-pos（pow3 k ≡ 0 → ⊥）, 这里从它分情况推出,
-- 不另证一份。Σ 型结果不用 with（内核在 Σ 上做 with 会失控）, 把值当显式参数交给辅助函数。
bsq-pow3-suc-aux : ∀ e v → pow3 e ≡ v → (∃ λ m → v ≡ suc m)
bsq-pow3-suc-aux e zero eq = ⊥-elim (G.pow3-pos e eq)
bsq-pow3-suc-aux e (suc m) eq = m , refl

bsq-pow3-suc : ∀ e → ∃ λ m → pow3 e ≡ suc m
bsq-pow3-suc e = bsq-pow3-suc-aux e (pow3 e) refl

--------------------------------------------------------------------------------
-- §2 ℤ 上的四条事实
--------------------------------------------------------------------------------

-- x + y = 0 ⟹ x = −y
bsq-sum-zero : ∀ x y → x ℤm.+ y ≡ ℤm.0ℤ → x ≡ ℤm.- y
bsq-sum-zero x y e = begin
    x
      ≡⟨ sym (ℤp.+-identityʳ x) ⟩
    x ℤm.+ ℤm.0ℤ
      ≡⟨ cong (λ z → x ℤm.+ z) (sym (ℤp.+-inverseˡ y)) ⟩
    x ℤm.+ (ℤm.- y ℤm.+ y)
      ≡⟨ sym (ℤp.+-assoc x (ℤm.- y) y) ⟩
    (x ℤm.+ ℤm.- y) ℤm.+ y
      ≡⟨ ℤp.+-comm (x ℤm.+ ℤm.- y) y ⟩
    y ℤm.+ (x ℤm.+ ℤm.- y)
      ≡⟨ sym (ℤp.+-assoc y x (ℤm.- y)) ⟩
    (y ℤm.+ x) ℤm.+ ℤm.- y
      ≡⟨ cong (λ z → z ℤm.+ ℤm.- y) (ℤp.+-comm y x) ⟩
    (x ℤm.+ y) ℤm.+ ℤm.- y
      ≡⟨ cong (λ z → z ℤm.+ ℤm.- y) e ⟩
    ℤm.0ℤ ℤm.+ ℤm.- y
      ≡⟨ ℤp.+-identityˡ (ℤm.- y) ⟩
    ℤm.- y
      ∎

-- x - y = z ⟹ x = z + y
bsq-shift : ∀ x y z → x ℤm.- y ≡ z → x ≡ z ℤm.+ y
bsq-shift x y z e = begin
    x
      ≡⟨ sym (ℤp.+-identityʳ x) ⟩
    x ℤm.+ ℤm.0ℤ
      ≡⟨ cong (λ w → x ℤm.+ w) (sym (ℤp.+-inverseˡ y)) ⟩
    x ℤm.+ (ℤm.- y ℤm.+ y)
      ≡⟨ sym (ℤp.+-assoc x (ℤm.- y) y) ⟩
    (x ℤm.+ ℤm.- y) ℤm.+ y
      ≡⟨⟩
    (x ℤm.- y) ℤm.+ y
      ≡⟨ cong (λ w → w ℤm.+ y) e ⟩
    z ℤm.+ y
      ∎

-- 非负数不是负数
bsq-pos≢neg : ∀ x n → ℤm.+ x ≡ -[1+ n ] → ⊥
bsq-pos≢neg x n ()

-- 平方不是负数
bsq-sq-neg : ∀ a n → a ℤm.* a ≡ -[1+ n ] → ⊥
bsq-sq-neg (+ m) n e = bsq-pos≢neg (m * m) n (subst (λ z → z ≡ -[1+ n ]) (D.pos*pos m m) e)
bsq-sq-neg (-[1+ m ]) n e =
  bsq-pos≢neg (suc m * suc m) n (subst (λ z → z ≡ -[1+ n ]) (D.neg*neg m m) e)

-- ℤ 没有零因子
bsq-zero-product : ∀ x y → x ℤm.* y ≡ ℤm.0ℤ → (x ≡ ℤm.0ℤ) ⊎ (y ≡ ℤm.0ℤ)
bsq-zero-product (+ zero) y e = inj₁ refl
bsq-zero-product (+ suc m) y e =
  inj₂ (ℤp.*-cancelˡ-≡ (ℤm.+ suc m) y ℤm.0ℤ {{≢-nonZero {i = ℤm.+ suc m} (λ ())}}
          (trans e (sym (ℤp.*-zeroʳ (ℤm.+ suc m)))))
bsq-zero-product (-[1+ m ]) y e =
  inj₂ (ℤp.*-cancelˡ-≡ -[1+ m ] y ℤm.0ℤ {{≢-nonZero {i = -[1+ m ]} (λ ())}}
          (trans e (sym (ℤp.*-zeroʳ -[1+ m ]))))

--------------------------------------------------------------------------------
-- §3 Z[ω]
--------------------------------------------------------------------------------

-- eis 单射
bsq-eis-inj : ∀ {a b c d} → E.eis a b ≡ E.eis c d → (a ≡ c) × (b ≡ d)
bsq-eis-inj refl = refl , refl

-- ★ 特征多项式（二次的 Cayley–Hamilton）：x² + N x = (tr x)·x
char-poly : ∀ x → x E.*ᵉ x E.+ᵉ E.eis (E.normᵉ x) E.0ℤ ≡ M4.wvf-re (D.traceᵉ x) E.*ᵉ x
char-poly (E.eis a b) = cong₂ E.eis re im
  where
  re : (a ℤm.* a ℤm.- b ℤm.* b) ℤm.+ (a ℤm.* a ℤm.- a ℤm.* b ℤm.+ b ℤm.* b)
       ≡ ((ℤm.+ 2) ℤm.* a ℤm.- b) ℤm.* a ℤm.- ℤm.0ℤ ℤm.* b
  re = solveℓ 2 (λ x y → (x :*ℓ x :-ℓ y :*ℓ y) :+ℓ (x :*ℓ x :-ℓ x :*ℓ y :+ℓ y :*ℓ y)
                          :=ℓ (conᶻ (ℤm.+ 2) :*ℓ x :-ℓ y) :*ℓ x :-ℓ conᶻ ℤm.0ℤ :*ℓ y)
                refl a b

  im : (a ℤm.* b ℤm.+ b ℤm.* a ℤm.- b ℤm.* b) ℤm.+ ℤm.0ℤ
       ≡ ((ℤm.+ 2) ℤm.* a ℤm.- b) ℤm.* b ℤm.+ ℤm.0ℤ ℤm.* a ℤm.- ℤm.0ℤ ℤm.* b
  im = solveℓ 2 (λ x y → (x :*ℓ y :+ℓ y :*ℓ x :-ℓ y :*ℓ y) :+ℓ conᶻ ℤm.0ℤ
                          :=ℓ (conᶻ (ℤm.+ 2) :*ℓ x :-ℓ y) :*ℓ y :+ℓ conᶻ ℤm.0ℤ :*ℓ x
                              :-ℓ conᶻ ℤm.0ℤ :*ℓ y)
                refl a b

-- ★ 迹为 0 ⟹ x² = −N x
trace-zero-square : ∀ x → D.traceᵉ x ≡ ℤm.0ℤ →
  x E.*ᵉ x ≡ E.eis (ℤm.- (E.normᵉ x)) E.0ℤ
trace-zero-square (E.eis a b) h = subst P (sym h′) (cong₂ E.eis e-re e-im)
  where
  P : ℤ → Set
  P = λ β → E.eis a β E.*ᵉ E.eis a β ≡ E.eis (ℤm.- (E.normᵉ (E.eis a β))) E.0ℤ

  h′ : b ≡ (ℤm.+ 2) ℤm.* a
  h′ = sym (D.sub-zero ((ℤm.+ 2) ℤm.* a) b h)

  e-re : a ℤm.* a ℤm.- (ℤm.+ 2 ℤm.* a) ℤm.* (ℤm.+ 2 ℤm.* a)
         ≡ ℤm.- (a ℤm.* a ℤm.- a ℤm.* (ℤm.+ 2 ℤm.* a) ℤm.+ (ℤm.+ 2 ℤm.* a) ℤm.* (ℤm.+ 2 ℤm.* a))
  e-re = solveℓ 1 (λ x → x :*ℓ x :-ℓ (conᶻ (ℤm.+ 2) :*ℓ x) :*ℓ (conᶻ (ℤm.+ 2) :*ℓ x)
                          :=ℓ :-ℓ (x :*ℓ x :-ℓ x :*ℓ (conᶻ (ℤm.+ 2) :*ℓ x)
                                        :+ℓ (conᶻ (ℤm.+ 2) :*ℓ x) :*ℓ (conᶻ (ℤm.+ 2) :*ℓ x)))
                  refl a

  e-im : a ℤm.* (ℤm.+ 2 ℤm.* a) ℤm.+ (ℤm.+ 2 ℤm.* a) ℤm.* a ℤm.- (ℤm.+ 2 ℤm.* a) ℤm.* (ℤm.+ 2 ℤm.* a)
         ≡ ℤm.0ℤ
  e-im = solveℓ 1 (λ x → x :*ℓ (conᶻ (ℤm.+ 2) :*ℓ x) :+ℓ (conᶻ (ℤm.+ 2) :*ℓ x) :*ℓ x
                          :-ℓ (conᶻ (ℤm.+ 2) :*ℓ x) :*ℓ (conᶻ (ℤm.+ 2) :*ℓ x) :=ℓ conᶻ ℤm.0ℤ)
                  refl a

-- (a + bω)² 的虚部 = b·(2a − b)
bsq-im-identity : ∀ a b → a ℤm.* b ℤm.+ b ℤm.* a ℤm.- b ℤm.* b ≡ b ℤm.* ((ℤm.+ 2) ℤm.* a ℤm.- b)
bsq-im-identity a b =
  solveℓ 2 (λ x y → x :*ℓ y :+ℓ y :*ℓ x :-ℓ y :*ℓ y :=ℓ y :*ℓ (conᶻ (ℤm.+ 2) :*ℓ x :-ℓ y)) refl a b

-- N + (a² − b²) = a·(2a − b)
bsq-norm-add : ∀ a b → E.normᵉ (E.eis a b) ℤm.+ (a ℤm.* a ℤm.- b ℤm.* b)
           ≡ a ℤm.* ((ℤm.+ 2) ℤm.* a ℤm.- b)
bsq-norm-add a b =
  solveℓ 2 (λ x y → (x :*ℓ x :-ℓ x :*ℓ y :+ℓ y :*ℓ y) :+ℓ (x :*ℓ x :-ℓ y :*ℓ y)
                    :=ℓ x :*ℓ (conᶻ (ℤm.+ 2) :*ℓ x :-ℓ y))
          refl a b

-- 平方根的分类：若 (a + bω)² = −P，则要么 b = 0（纯实部的平方等于负数），要么迹为 0 且 N = P
bsq-square-root-split : ∀ (a b P : ℤ) →
  (a ℤm.* a ℤm.- b ℤm.* b ≡ ℤm.- P) →
  (a ℤm.* b ℤm.+ b ℤm.* a ℤm.- b ℤm.* b ≡ ℤm.0ℤ) →
  (b ≡ ℤm.0ℤ × a ℤm.* a ≡ ℤm.- P)
  ⊎ (((ℤm.+ 2) ℤm.* a ℤm.- b ≡ ℤm.0ℤ) × E.normᵉ (E.eis a b) ≡ P)
bsq-square-root-split a b P e₁ e₂
  with bsq-zero-product b ((ℤm.+ 2) ℤm.* a ℤm.- b) (trans (sym (bsq-im-identity a b)) e₂)
... | inj₁ b0 =
  inj₁ (b0 , (trans (bsq-shift (a ℤm.* a) (b ℤm.* b) (ℤm.- P) e₁)
                    (trans (cong (λ z → ℤm.- P ℤm.+ z) (cong (λ z → z ℤm.* z) b0))
                          (ℤp.+-identityʳ (ℤm.- P)))))
... | inj₂ t0 =
  inj₂ (t0 , (trans (bsq-sum-zero _ _ h) (trans (cong (λ z → ℤm.- z) e₁) (ℤp.neg-involutive P))))
  where
  h : E.normᵉ (E.eis a b) ℤm.+ (a ℤm.* a ℤm.- b ℤm.* b) ≡ ℤm.0ℤ
  h = begin
      E.normᵉ (E.eis a b) ℤm.+ (a ℤm.* a ℤm.- b ℤm.* b)
        ≡⟨ bsq-norm-add a b ⟩
      a ℤm.* ((ℤm.+ 2) ℤm.* a ℤm.- b)
        ≡⟨ cong (λ z → a ℤm.* z) t0 ⟩
      a ℤm.* ℤm.0ℤ
        ≡⟨ ℤp.*-zeroʳ a ⟩
      ℤm.0ℤ
        ∎

-- ★ −9ᵏ 在 Z[ω] 里不是平方（k ≥ 0；k = 0 是 −1）
no-square-in-Zomega : ∀ k → ¬ ∃ λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- (ℤm.+ (pow3 (dub k)))) E.0ℤ
no-square-in-Zomega k (E.eis a b , e)
  with bsq-square-root-split a b (ℤm.+ (pow3 (dub k))) (proj₁ (bsq-eis-inj e)) (proj₂ (bsq-eis-inj e))
... | inj₁ (b0 , sq) =
  bsq-sq-neg a (proj₁ (bsq-pow3-suc (dub k)))
    (trans sq (cong (λ z → ℤm.- (ℤm.+ z)) (proj₂ (bsq-pow3-suc (dub k)))))
... | inj₂ (t0 , nEq) with k
... | zero = M5.no-trace-zero-n0 (E.eis a b , nEq , t0)
... | suc m =
  M5.no-trace-zero-Zomega m
    (E.eis a b , trans nEq (cong (λ z → ℤm.+ (pow3 z)) (dub-suc m)) , t0)

-- ★ −3·9ᵏ 在 Z[ω] 里是平方：解是 π^(2k+1)，π = √−3 = 1 + 2ω
square-in-Zomega-odd : ∀ k → ∃ λ ρ →
  ρ E.*ᵉ ρ ≡ E.eis (ℤm.- ((ℤm.+ 3) ℤm.* ℤm.+ (pow3 (dub k)))) E.0ℤ
square-in-Zomega-odd k =
  M4.powᵉ (suc (dub k)) M4.frobα ,
  trans (trace-zero-square (M4.powᵉ (suc (dub k)) M4.frobα) (M4.odd-trace-zero k))
       (cong (λ z → E.eis (ℤm.- z) E.0ℤ)
             (trans (M4.norm-alphaPow (suc (dub k))) (ℤp.pos-* 3 (pow3 (dub k)))))

--------------------------------------------------------------------------------
-- §4 ℤ[i]
--------------------------------------------------------------------------------

-- ★ −9ᵏ 在 ℤ[i] 里是平方：解是 3ᵏ·i
square-in-Gaussian : ∀ k → ∃ λ ζ → ζ GI.*ᵢ ζ ≡ GI.gi (ℤm.- (ℤm.+ (pow3 (dub k)))) GI.z0
square-in-Gaussian k =
  GI.gi GI.z0 (ℤm.+ (pow3 k)) , cong₂ GI.gi e-re e-im
  where
  e-re : GI.z0 ℤm.* GI.z0 ℤm.- ℤm.+ (pow3 k) ℤm.* ℤm.+ (pow3 k)
         ≡ ℤm.- (ℤm.+ (pow3 (dub k)))
  e-re = begin
      ℤm.0ℤ ℤm.- ℤm.+ (pow3 k) ℤm.* ℤm.+ (pow3 k)
        ≡⟨ ℤp.+-identityˡ _ ⟩
      ℤm.- (ℤm.+ (pow3 k) ℤm.* ℤm.+ (pow3 k))
        ≡⟨ cong (λ z → ℤm.- z) (D.pos*pos (pow3 k) (pow3 k)) ⟩
      ℤm.- (ℤm.+ (pow3 k * pow3 k))
        ≡⟨ cong (λ z → ℤm.- (ℤm.+ z)) (sym (bsq-pow3-sq k)) ⟩
      ℤm.- (ℤm.+ (pow3 (dub k)))
        ∎

  e-im : GI.z0 ℤm.* ℤm.+ (pow3 k) ℤm.+ ℤm.+ (pow3 k) ℤm.* GI.z0 ≡ GI.z0
  e-im = begin
      ℤm.0ℤ ℤm.* ℤm.+ (pow3 k) ℤm.+ ℤm.+ (pow3 k) ℤm.* ℤm.0ℤ
        ≡⟨ cong₂ (λ u v → u ℤm.+ v) (ℤp.*-zeroˡ (ℤm.+ (pow3 k))) (ℤp.*-zeroʳ (ℤm.+ (pow3 k))) ⟩
      ℤm.0ℤ ℤm.+ ℤm.0ℤ
        ≡⟨⟩
      GI.z0
        ∎
