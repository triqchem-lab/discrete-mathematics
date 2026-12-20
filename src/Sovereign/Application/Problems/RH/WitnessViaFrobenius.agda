{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Application.Problems.RH.WitnessViaFrobenius
-- 核心桥：Z[ω] 里的 Frobenius 本征值幂 → 范数方程的可计算见证（Witness.wt / ws），
-- 以及迹递推（BSD_L3.t-rec）= 本征值幂的迹。
--
-- 数学背景：E/F_q 的 Frobenius 本征值 π 满足 N π = π·π̄ = q、tr π = π + π̄ = t₁；
--   迹序列 tₙ = tr(πⁿ) 满足牛顿递推 tₙ₊₂ = t₁·tₙ₊₁ − q·tₙ。
--   取 q = 3、π = √−3 = 1 + 2ω（WeilRigidity.alpha-E1，迹 0）：πⁿ 的 (迹, 虚部) 恰是
--   Witness 的闭式见证 (2·3ᵏ, 0) / (0, 2·3ᵏ) 的绝对值，且 N(πⁿ) = 3ⁿ——
--   所以「见证满足范数方程」(Witness.witness-sat) 可以经 Z[ω] 的范数再证一遍，而不只靠两步归纳。
--
-- 「Frobenius」在这里的含义（重要）：只指**曲线 Frobenius 的本征值层** π ∈ Z[ω]
--   （Weil q-数，见 WeilRigidity 头注），与 GF(9)/GF(27) 的域自同构 σ(x) = x³ 无关。
--   规范 docs/数学大厦底层更新-离散连续界面规范-v7.0.md §2.3 禁止把 ω 等同于 GF(9) 的 α；
--   WeilRigidity 头注 2026-11-24 勘误亦撤回「与 GF(9) 的 Frobenius 共轭同构」。
--   域元素层的 σⁿ 迭代在 Algebra/FieldTower/FrobeniusIter，与本模块之间没有桥，也不应有。
--
-- 本件（0 postulate / 0 条 REWRITE 规则；--rewriting 旗标由 Eisenstein / BSD_L3 / WeilRigidity 传染）：
--   §1 Z[ω] 的幂：powᵉ / powᵉ-add / conj-pow / norm-pow
--   §2 π = √−3 的幂：偶次 = (−1)ᵏ·3ᵏ（实）、奇次 = (−1)ᵏ·3ᵏ·π；norm-alphaPow
--   §3 witnessFromAlpha：范数 3ⁿ 的 Z[ω] 元素给出范数方程的一组解
--   §4 迹递推 ↔ 本征值幂的迹：t-rec-as-trace（ℤ）、trace-pow（Z[ω]）、t-rec-frobα
--   ★ witnessFromAlpha-matches-t-rec、witness-is-Frobenius-power、witness-sat-via-Frobenius
--   §5 用一般定理重得 WeilRigidity 的四条闭实例
--
-- 诚实边界：
--   · `Witness.wt / ws / witness-sat`、`BSD_L3.t-rec`、`WeilRigidity` 的既有定理都只引用，不修改。
--   · 本模块不声称任何具体曲线的 tₙ 等于 t-rec（那是 Weil 定理，库内没有）；这里的都是代数侧。
--   · [待后续] 域元素层 σⁿ（FrobeniusIter）与本模块之间的桥：库内没有，且被上面的规范禁止。
--
-- module Sovereign.Application.Problems.RH.WitnessViaFrobenius where

module Sovereign.Application.Problems.RH.WitnessViaFrobenius where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as ℕp
open import Data.Integer using (ℤ; +_; -[1+_]; 0ℤ)
import Data.Integer as ℤm
import Data.Integer.Properties as ℤp
open import Data.Product using (_×_; _,_; ∃; ∃₂; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open ≡-Reasoning
open import Sovereign.Foundation.Eisenstein using
  ( Eisenstein; eis; 0ᵉ; 1ᵉ; _+ᵉ_; _*ᵉ_; -ᵉ_; conjᵉ; normᵉ
  ; norm-form; norm-mul; conjᵉ-mul; mul-real; *ᵉ-identityˡ; *ᵉ-assoc )
open import Sovereign.Algebra.RingTheory.NewtonIdentity
  using (powℤ; traceRecℤ; traceRecℤ-sound; module Newton)
open import Sovereign.Algebra.RingTheory.DiscriminantMatch using (traceᵉ; imᵉ; four-norm; eis-comring; neg*neg)
open import Sovereign.Application.Problems.BSD.BSD_L3 using (t-rec)
open import Sovereign.Application.Problems.RH.NoNormT0Even using (module NoNormPrelude)
open NoNormPrelude using (pow3; dub; dub-suc)
open import Sovereign.Application.Problems.RH.Witness using
  (wt; ws; Sat; wt-dub; ws-dub; wt-suc-dub; ws-suc-dub)
open import Sovereign.Application.Problems.RH.WeilRigidity using
  ( alpha-E1; alpha-E2; alpha-E6; alpha-E2-9; t1-E1; t1-E2; t1-E6; t2-E2; q3
  ; trace-sum-E1; trace-sum-E2; trace-sum-E6; trace-sum-E2-9
  ; norm-product-E1; norm-product-E2; norm-product-E6; norm-product-E2-9 )

-- ℤ 的环求解器（同 DiscriminantMatch 的接法：带 renaming 时不写 using）
import Data.Integer.Solver as ℤS
open ℤS.+-*-Solver
  renaming (_:=_ to _:=ℓ_; _:+_ to _:+ℓ_; _:*_ to _:*ℓ_; _:-_ to _:-ℓ_; :-_ to :-ℓ_; con to conᶻ; solve to solveℓ)

--------------------------------------------------------------------------------
-- §1 Z[ω] 的幂（直接取 Newton 模块在 Z[ω] 环包上的幂）
--------------------------------------------------------------------------------

module Nᵉ = Newton eis-comring

powᵉ : ℕ → Eisenstein → Eisenstein
powᵉ = Nᵉ.pow

powᵉ-add : ∀ m n x → powᵉ (m + n) x ≡ powᵉ m x *ᵉ powᵉ n x
powᵉ-add zero n x = sym (*ᵉ-identityˡ (powᵉ n x))
powᵉ-add (suc m) n x =
  trans (cong (λ z → x *ᵉ z) (powᵉ-add m n x)) (sym (*ᵉ-assoc x (powᵉ m x) (powᵉ n x)))

conj-pow : ∀ n x → powᵉ n (conjᵉ x) ≡ conjᵉ (powᵉ n x)
conj-pow zero x = refl
conj-pow (suc n) x = trans (cong (λ z → conjᵉ x *ᵉ z) (conj-pow n x)) (sym (conjᵉ-mul x (powᵉ n x)))

norm-pow : ∀ n x → normᵉ (powᵉ n x) ≡ powℤ n (normᵉ x)
norm-pow zero x = refl
norm-pow (suc n) x = trans (norm-mul x (powᵉ n x)) (cong (normᵉ x ℤm.*_) (norm-pow n x))

--------------------------------------------------------------------------------
-- §2 π = √−3 = 1 + 2ω 的幂
--------------------------------------------------------------------------------

-- 直接复用 WeilRigidity 的 E₁ 特征值（不另起定义）
frobα : Eisenstein
frobα = alpha-E1

norm-frobα : normᵉ frobα ≡ ℤm.+ 3
norm-frobα = refl

frobα-sq : frobα *ᵉ frobα ≡ eis (-[1+ 2 ]) 0ℤ
frobα-sq = refl

-- 3ᵏ（ℤ）与 (−1)ᵏ
wvf-P : ℕ → ℤ
wvf-P k = powℤ k (ℤm.+ 3)

wvf-P-pow3 : ∀ k → wvf-P k ≡ ℤm.+ (pow3 k)
wvf-P-pow3 zero = refl
wvf-P-pow3 (suc k) = trans (cong (λ z → (ℤm.+ 3) ℤm.* z) (wvf-P-pow3 k)) (sym (ℤp.pos-* 3 (pow3 k)))

alt : ℕ → ℤ
alt zero = ℤm.+ 1
alt (suc k) = ℤm.- (alt k)

alt-sign : ∀ k → (alt k ≡ ℤm.+ 1) ⊎ (alt k ≡ -[1+ 0 ])
alt-sign zero = inj₁ refl
alt-sign (suc k) with alt-sign k
... | inj₁ e = inj₂ (cong ℤm.-_ e)
... | inj₂ e = inj₁ (cong ℤm.-_ e)

abs-alt : ∀ k → ℤm.∣ alt k ∣ ≡ 1
abs-alt k with alt-sign k
... | inj₁ e = trans (cong ℤm.∣_∣ e) refl
... | inj₂ e = trans (cong ℤm.∣_∣ e) refl

wvf-abs-P : ∀ k → ℤm.∣ wvf-P k ∣ ≡ pow3 k
wvf-abs-P k = trans (cong ℤm.∣_∣ (wvf-P-pow3 k)) refl

-- ±1 不改变绝对值
abs-alt-* : ∀ k x → ℤm.∣ alt k ℤm.* x ∣ ≡ ℤm.∣ x ∣
abs-alt-* k x =
  trans (ℤp.abs-* (alt k) x)
    (trans (cong (λ n → n * ℤm.∣ x ∣) (abs-alt k)) (ℕp.*-identityˡ (ℤm.∣ x ∣)))

-- 实数 eis m 0 与任意元素相乘
mul-re : ∀ m a b → eis m 0ℤ *ᵉ eis a b ≡ eis (m ℤm.* a) (m ℤm.* b)
mul-re m a b =
  cong₂ eis (solveℓ 2 (λ x y → x :*ℓ y :-ℓ conᶻ 0ℤ :*ℓ y :=ℓ x :*ℓ y) refl m a)
            (solveℓ 2 (λ x y → x :*ℓ y :+ℓ conᶻ 0ℤ :*ℓ x :-ℓ conᶻ 0ℤ :*ℓ y :=ℓ x :*ℓ y) refl m b)

-- ★ π^(2k) = (−1)ᵏ·3ᵏ（实数）
pow-even : ∀ k → powᵉ (dub k) frobα ≡ eis (alt k ℤm.* wvf-P k) 0ℤ
pow-even zero = refl
pow-even (suc k) = begin
    powᵉ (dub (suc k)) frobα
      ≡⟨ cong (λ n → powᵉ n frobα) (dub-suc k) ⟩
    powᵉ (suc (suc (dub k))) frobα
      ≡⟨ cong (λ z → frobα *ᵉ (frobα *ᵉ z)) (pow-even k) ⟩
    frobα *ᵉ (frobα *ᵉ eis (alt k ℤm.* wvf-P k) 0ℤ)
      ≡⟨ sym (*ᵉ-assoc frobα frobα (eis (alt k ℤm.* wvf-P k) 0ℤ)) ⟩
    (frobα *ᵉ frobα) *ᵉ eis (alt k ℤm.* wvf-P k) 0ℤ
      ≡⟨ cong (λ z → z *ᵉ eis (alt k ℤm.* wvf-P k) 0ℤ) frobα-sq ⟩
    eis (-[1+ 2 ]) 0ℤ *ᵉ eis (alt k ℤm.* wvf-P k) 0ℤ
      ≡⟨ mul-real (-[1+ 2 ]) (alt k ℤm.* wvf-P k) ⟩
    eis ((-[1+ 2 ]) ℤm.* (alt k ℤm.* wvf-P k)) 0ℤ
      ≡⟨ cong (λ z → eis z 0ℤ)
          (solveℓ 2 (λ x y → conᶻ (-[1+ 2 ]) :*ℓ (x :*ℓ y) :=ℓ :-ℓ x :*ℓ (conᶻ (ℤm.+ 3) :*ℓ y)) refl (alt k) (wvf-P k)) ⟩
    eis (alt (suc k) ℤm.* wvf-P (suc k)) 0ℤ
      ∎

-- ★ π^(2k+1) = (−1)ᵏ·3ᵏ·π
pow-odd : ∀ k → powᵉ (suc (dub k)) frobα ≡ eis (alt k ℤm.* wvf-P k) (alt k ℤm.* ((ℤm.+ 2) ℤm.* wvf-P k))
pow-odd zero = refl
pow-odd (suc k) = begin
    powᵉ (suc (dub (suc k))) frobα
      ≡⟨ cong (λ n → powᵉ (suc n) frobα) (dub-suc k) ⟩
    powᵉ (suc (suc (suc (dub k)))) frobα
      ≡⟨ cong (λ z → frobα *ᵉ (frobα *ᵉ z)) (pow-odd k) ⟩
    frobα *ᵉ (frobα *ᵉ eis (alt k ℤm.* wvf-P k) (alt k ℤm.* ((ℤm.+ 2) ℤm.* wvf-P k)))
      ≡⟨ sym (*ᵉ-assoc frobα frobα (eis (alt k ℤm.* wvf-P k) (alt k ℤm.* ((ℤm.+ 2) ℤm.* wvf-P k)))) ⟩
    (frobα *ᵉ frobα) *ᵉ eis (alt k ℤm.* wvf-P k) (alt k ℤm.* ((ℤm.+ 2) ℤm.* wvf-P k))
      ≡⟨ cong (λ z → z *ᵉ eis (alt k ℤm.* wvf-P k) (alt k ℤm.* ((ℤm.+ 2) ℤm.* wvf-P k))) frobα-sq ⟩
    eis (-[1+ 2 ]) 0ℤ *ᵉ eis (alt k ℤm.* wvf-P k) (alt k ℤm.* ((ℤm.+ 2) ℤm.* wvf-P k))
      ≡⟨ mul-re (-[1+ 2 ]) (alt k ℤm.* wvf-P k) (alt k ℤm.* ((ℤm.+ 2) ℤm.* wvf-P k)) ⟩
    eis ((-[1+ 2 ]) ℤm.* (alt k ℤm.* wvf-P k))
        ((-[1+ 2 ]) ℤm.* (alt k ℤm.* ((ℤm.+ 2) ℤm.* wvf-P k)))
      ≡⟨ cong₂ (λ u v → eis u v)
          (solveℓ 2 (λ x y → conᶻ (-[1+ 2 ]) :*ℓ (x :*ℓ y) :=ℓ :-ℓ x :*ℓ (conᶻ (ℤm.+ 3) :*ℓ y)) refl (alt k) (wvf-P k))
          (solveℓ 2 (λ x y → conᶻ (-[1+ 2 ]) :*ℓ (x :*ℓ (conᶻ (ℤm.+ 2) :*ℓ y))
                                :=ℓ :-ℓ x :*ℓ (conᶻ (ℤm.+ 2) :*ℓ (conᶻ (ℤm.+ 3) :*ℓ y))) refl (alt k) (wvf-P k)) ⟩
    eis (alt (suc k) ℤm.* wvf-P (suc k)) (alt (suc k) ℤm.* ((ℤm.+ 2) ℤm.* wvf-P (suc k)))
      ∎

-- ★ N(πⁿ) = 3ⁿ
norm-alphaPow : ∀ n → normᵉ (powᵉ n frobα) ≡ ℤm.+ (pow3 n)
norm-alphaPow n =
  trans (norm-pow n frobα) (trans (cong (λ z → powℤ n z) norm-frobα) (wvf-P-pow3 n))

--------------------------------------------------------------------------------
-- §3 witnessFromAlpha：范数 3ⁿ 的 Z[ω] 元素 → 范数方程的一组解
--------------------------------------------------------------------------------

-- ★ 任意 N α = 3ⁿ 的 α = a + bω 给出 t = tr α、s = im α 满足 t² + 3s² = 4·3ⁿ
witnessFromAlpha : ∀ n α → normᵉ α ≡ ℤm.+ (pow3 n) →
  ∃₂ λ t s → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 n)
witnessFromAlpha n α h =
  traceᵉ α , imᵉ α , trans (sym (four-norm α)) (cong (λ z → (ℤm.+ 4) ℤm.* z) h)

--------------------------------------------------------------------------------
-- §4 迹递推 ↔ 本征值幂的迹
--------------------------------------------------------------------------------

-- ★ ℤ 上的牛顿恒等式落到 BSD_L3 的 t-rec：t-rec (αβ) (α+β) n = αⁿ⁺¹ + βⁿ⁺¹
t-rec≡traceRecℤ : ∀ α β n → t-rec (α ℤm.* β) (α ℤm.+ β) n ≡ traceRecℤ α β n
t-rec≡traceRecℤ α β zero = refl
t-rec≡traceRecℤ α β (suc zero) = refl
t-rec≡traceRecℤ α β (suc (suc n)) =
  cong₂ (λ u v → (α ℤm.+ β) ℤm.* u ℤm.- (α ℤm.* β) ℤm.* v)
    (t-rec≡traceRecℤ α β (suc n)) (t-rec≡traceRecℤ α β n)

t-rec-as-trace : ∀ α β n →
  t-rec (α ℤm.* β) (α ℤm.+ β) n ≡ powℤ (suc n) α ℤm.+ powℤ (suc n) β
t-rec-as-trace α β n = trans (t-rec≡traceRecℤ α β n) (traceRecℤ-sound α β n)

-- 实数子环 ℤ ⊂ Z[ω]
wvf-re : ℤ → Eisenstein
wvf-re z = eis z 0ℤ

wvf-eis-inj-re : ∀ {a b} → eis a 0ℤ ≡ eis b 0ℤ → a ≡ b
wvf-eis-inj-re refl = refl

wvf-re-inj : ∀ {z w} → wvf-re z ≡ wvf-re w → z ≡ w
wvf-re-inj refl = refl

-- x + x̄ = tr x（x·x̄ = N x 是 Eisenstein.agda 的 norm-form）
trace-sum-eq : ∀ x → x +ᵉ conjᵉ x ≡ wvf-re (traceᵉ x)
trace-sum-eq (eis a b) =
  cong₂ eis (solveℓ 2 (λ x y → x :+ℓ (x :-ℓ y) :=ℓ conᶻ (ℤm.+ 2) :*ℓ x :-ℓ y) refl a b)
            (solveℓ 1 (λ y → y :+ℓ (conᶻ 0ℤ :-ℓ y) :=ℓ conᶻ 0ℤ) refl b)

wvf-re-sub : ∀ x y → wvf-re (x ℤm.- y) ≡ wvf-re x +ᵉ (-ᵉ wvf-re y)
wvf-re-sub x y = refl

traceRecᵉ : Eisenstein → ℕ → Eisenstein
traceRecᵉ α n = Nᵉ.traceRec α (conjᵉ α) n

-- 迹递推的每一步都保持「实数」形状：BSD_L3 的 t-rec 与 Z[ω] 环上的 Newton.traceRec 同步
wvf-t-rec-re : ∀ α n → wvf-re (t-rec (normᵉ α) (traceᵉ α) n) ≡ traceRecᵉ α n
wvf-t-rec-re α zero = sym (trace-sum-eq α)
wvf-t-rec-re α (suc zero) = begin
    wvf-re (t-rec (normᵉ α) (traceᵉ α) (suc zero))
      ≡⟨ wvf-re-sub (traceᵉ α ℤm.* traceᵉ α) ((ℤm.+ 2) ℤm.* normᵉ α) ⟩
    wvf-re (traceᵉ α ℤm.* traceᵉ α) +ᵉ (-ᵉ wvf-re ((ℤm.+ 2) ℤm.* normᵉ α))
      ≡⟨ cong₂ (λ u v → u +ᵉ (-ᵉ v)) (sym (mul-real (traceᵉ α) (traceᵉ α)))
          (sym (mul-real (ℤm.+ 2) (normᵉ α))) ⟩
    wvf-re (traceᵉ α) *ᵉ wvf-re (traceᵉ α) +ᵉ (-ᵉ (eis (ℤm.+ 2) 0ℤ *ᵉ wvf-re (normᵉ α)))
      ≡⟨ cong₂ (λ u v → u +ᵉ (-ᵉ v))
          (cong (λ z → z *ᵉ z) (sym (trace-sum-eq α)))
          (cong (λ z → (1ᵉ +ᵉ 1ᵉ) *ᵉ z) (sym (norm-form α))) ⟩
    (α +ᵉ conjᵉ α) *ᵉ (α +ᵉ conjᵉ α) +ᵉ (-ᵉ ((1ᵉ +ᵉ 1ᵉ) *ᵉ (α *ᵉ conjᵉ α)))
      ∎
wvf-t-rec-re α (suc (suc n)) = begin
    wvf-re (t-rec (normᵉ α) (traceᵉ α) (suc (suc n)))
      ≡⟨ wvf-re-sub (traceᵉ α ℤm.* t-rec (normᵉ α) (traceᵉ α) (suc n))
                (normᵉ α ℤm.* t-rec (normᵉ α) (traceᵉ α) n) ⟩
    wvf-re (traceᵉ α ℤm.* t-rec (normᵉ α) (traceᵉ α) (suc n))
      +ᵉ (-ᵉ wvf-re (normᵉ α ℤm.* t-rec (normᵉ α) (traceᵉ α) n))
      ≡⟨ cong₂ (λ u v → u +ᵉ (-ᵉ v))
          (sym (mul-real (traceᵉ α) (t-rec (normᵉ α) (traceᵉ α) (suc n))))
          (sym (mul-real (normᵉ α) (t-rec (normᵉ α) (traceᵉ α) n))) ⟩
    wvf-re (traceᵉ α) *ᵉ wvf-re (t-rec (normᵉ α) (traceᵉ α) (suc n))
      +ᵉ (-ᵉ (wvf-re (normᵉ α) *ᵉ wvf-re (t-rec (normᵉ α) (traceᵉ α) n)))
      ≡⟨ cong₂ (λ u v → u +ᵉ (-ᵉ v))
          (cong (λ z → wvf-re (traceᵉ α) *ᵉ z) (wvf-t-rec-re α (suc n)))
          (cong (λ z → wvf-re (normᵉ α) *ᵉ z) (wvf-t-rec-re α n)) ⟩
    wvf-re (traceᵉ α) *ᵉ traceRecᵉ α (suc n) +ᵉ (-ᵉ (wvf-re (normᵉ α) *ᵉ traceRecᵉ α n))
      ≡⟨ cong₂ (λ u v → u +ᵉ (-ᵉ v))
          (cong (λ z → z *ᵉ traceRecᵉ α (suc n)) (sym (trace-sum-eq α)))
          (cong (λ z → z *ᵉ traceRecᵉ α n) (sym (norm-form α))) ⟩
    (α +ᵉ conjᵉ α) *ᵉ traceRecᵉ α (suc n) +ᵉ (-ᵉ ((α *ᵉ conjᵉ α) *ᵉ traceRecᵉ α n))
      ∎

-- ★ 迹递推 = 本征值幂的迹：t-rec (N α) (tr α) n = tr(αⁿ⁺¹)
trace-pow : ∀ α n → wvf-re (t-rec (normᵉ α) (traceᵉ α) n) ≡ wvf-re (traceᵉ (powᵉ (suc n) α))
trace-pow α n = trans (wvf-t-rec-re α n) e
  where
  e : traceRecᵉ α n ≡ wvf-re (traceᵉ (powᵉ (suc n) α))
  e = trans (Nᵉ.traceRec-sound α (conjᵉ α) n)
        (trans (cong (λ z → powᵉ (suc n) α +ᵉ z) (conj-pow (suc n) α))
              (trace-sum-eq (powᵉ (suc n) α)))

-- ★ 落在 π = √−3 上：t-rec 3 0 n = tr(πⁿ⁺¹)
t-rec-frobα : ∀ n → t-rec (ℤm.+ 3) (ℤm.+ 0) n ≡ traceᵉ (powᵉ (suc n) frobα)
t-rec-frobα n =
  wvf-re-inj (trans (cong (λ z → wvf-re (t-rec z (traceᵉ frobα) n)) norm-frobα) (trace-pow frobα n))

--------------------------------------------------------------------------------
-- ★ 见证 ↔ Frobenius 幂 ↔ 迹递推
--------------------------------------------------------------------------------

abs-sub0 : ∀ x → ℤm.∣ x ℤm.- ℤm.0ℤ ∣ ≡ ℤm.∣ x ∣
abs-sub0 x = cong ℤm.∣_∣ (trans (cong (λ z → x ℤm.+ z) refl) (ℤp.+-identityʳ x))

-- 平方与绝对值：x² = + (∣ x ∣²)
sq-abs : ∀ x → x ℤm.* x ≡ ℤm.+ (ℤm.∣ x ∣ * ℤm.∣ x ∣)
sq-abs (+ n) = sym (ℤp.pos-* n n)
sq-abs (-[1+ n ]) = neg*neg n n

wvf-Parity : ℕ → Set
wvf-Parity n = (∃ λ k → n ≡ dub k) ⊎ (∃ λ k → n ≡ suc (dub k))

wvf-parity : ∀ n → wvf-Parity n
wvf-parity zero = inj₁ (zero , refl)
wvf-parity (suc zero) = inj₂ (zero , refl)
wvf-parity (suc (suc n)) with wvf-parity n
... | inj₁ (k , e) = inj₁ (suc k , trans (cong (λ z → suc (suc z)) e) (sym (dub-suc k)))
... | inj₂ (k , e) = inj₂ (suc k , trans (cong (λ z → suc (suc z)) e) (cong suc (sym (dub-suc k))))

wvf-abs-2-P : ∀ k → ℤm.∣ (ℤm.+ 2) ℤm.* wvf-P k ∣ ≡ 2 * pow3 k
wvf-abs-2-P k = trans (ℤp.abs-* (ℤm.+ 2) (wvf-P k)) (cong (λ n → 2 * n) (wvf-abs-P k))

even-trace-abs : ∀ k → ℤm.∣ traceᵉ (powᵉ (dub k) frobα) ∣ ≡ wt (dub k)
even-trace-abs k = begin
    ℤm.∣ traceᵉ (powᵉ (dub k) frobα) ∣
      ≡⟨ cong (λ z → ℤm.∣ traceᵉ z ∣) (pow-even k) ⟩
    ℤm.∣ (ℤm.+ 2) ℤm.* (alt k ℤm.* wvf-P k) ℤm.- 0ℤ ∣
      ≡⟨ abs-sub0 ((ℤm.+ 2) ℤm.* (alt k ℤm.* wvf-P k)) ⟩
    ℤm.∣ (ℤm.+ 2) ℤm.* (alt k ℤm.* wvf-P k) ∣
      ≡⟨ ℤp.abs-* (ℤm.+ 2) (alt k ℤm.* wvf-P k) ⟩
    2 * ℤm.∣ alt k ℤm.* wvf-P k ∣
      ≡⟨ cong (λ n → 2 * n) (abs-alt-* k (wvf-P k)) ⟩
    2 * ℤm.∣ wvf-P k ∣
      ≡⟨ cong (λ n → 2 * n) (wvf-abs-P k) ⟩
    2 * pow3 k
      ≡⟨ sym (wt-dub k) ⟩
    wt (dub k)
      ∎

even-im-abs : ∀ k → ℤm.∣ imᵉ (powᵉ (dub k) frobα) ∣ ≡ ws (dub k)
even-im-abs k = trans (cong (λ z → ℤm.∣ imᵉ z ∣) (pow-even k)) (sym (ws-dub k))

odd-trace-zero : ∀ k → traceᵉ (powᵉ (suc (dub k)) frobα) ≡ ℤm.0ℤ
odd-trace-zero k = begin
    traceᵉ (powᵉ (suc (dub k)) frobα)
      ≡⟨ cong traceᵉ (pow-odd k) ⟩
    traceᵉ (eis (alt k ℤm.* wvf-P k) (alt k ℤm.* ((ℤm.+ 2) ℤm.* wvf-P k)))
      ≡⟨ solveℓ 2 (λ x y → conᶻ (ℤm.+ 2) :*ℓ (x :*ℓ y) :-ℓ x :*ℓ (conᶻ (ℤm.+ 2) :*ℓ y) :=ℓ conᶻ 0ℤ) refl (alt k) (wvf-P k) ⟩
    ℤm.0ℤ
      ∎

odd-trace-abs : ∀ k → ℤm.∣ traceᵉ (powᵉ (suc (dub k)) frobα) ∣ ≡ wt (suc (dub k))
odd-trace-abs k = trans (cong ℤm.∣_∣ (odd-trace-zero k)) (sym (wt-suc-dub k))

odd-im-abs : ∀ k → ℤm.∣ imᵉ (powᵉ (suc (dub k)) frobα) ∣ ≡ ws (suc (dub k))
odd-im-abs k = begin
    ℤm.∣ imᵉ (powᵉ (suc (dub k)) frobα) ∣
      ≡⟨ cong (λ z → ℤm.∣ imᵉ z ∣) (pow-odd k) ⟩
    ℤm.∣ alt k ℤm.* ((ℤm.+ 2) ℤm.* wvf-P k) ∣
      ≡⟨ abs-alt-* k ((ℤm.+ 2) ℤm.* wvf-P k) ⟩
    ℤm.∣ (ℤm.+ 2) ℤm.* wvf-P k ∣
      ≡⟨ wvf-abs-2-P k ⟩
    2 * pow3 k
      ≡⟨ sym (ws-suc-dub k) ⟩
    ws (suc (dub k))
      ∎

-- ★ 见证的两个分量 = πⁿ 的（迹, 虚部）的绝对值
witness-is-Frobenius-power : ∀ n →
  wt n ≡ ℤm.∣ traceᵉ (powᵉ n frobα) ∣ × ws n ≡ ℤm.∣ imᵉ (powᵉ n frobα) ∣
witness-is-Frobenius-power n with wvf-parity n
... | inj₁ (k , e) =
  subst (λ z → wt z ≡ ℤm.∣ traceᵉ (powᵉ z frobα) ∣ × ws z ≡ ℤm.∣ imᵉ (powᵉ z frobα) ∣) (sym e)
    (sym (even-trace-abs k) , sym (even-im-abs k))
... | inj₂ (k , e) =
  subst (λ z → wt z ≡ ℤm.∣ traceᵉ (powᵉ z frobα) ∣ × ws z ≡ ℤm.∣ imᵉ (powᵉ z frobα) ∣) (sym e)
    (sym (odd-trace-abs k) , sym (odd-im-abs k))

-- ★ 见证的 t 分量 = 迹递推值的绝对值（下标差 1：t-rec 的下标 0 是 t₁）
witnessFromAlpha-matches-t-rec : ∀ n → wt (suc n) ≡ ℤm.∣ t-rec (ℤm.+ 3) (ℤm.+ 0) n ∣
witnessFromAlpha-matches-t-rec n =
  trans (proj₁ (witness-is-Frobenius-power (suc n))) (cong ℤm.∣_∣ (sym (t-rec-frobα n)))

-- ★ witness-sat 的第二条证明路线：经 Z[ω] 的范数（4·N πⁿ = tr² + 3·im²）
witness-sat-via-Frobenius : ∀ n → Sat n
witness-sat-via-Frobenius n = ℤp.+-injective (begin
    ℤm.+ (wt n * wt n + 3 * (ws n * ws n))
      ≡⟨ ℤp.pos-+ (wt n * wt n) (3 * (ws n * ws n)) ⟩
    ℤm.+ (wt n * wt n) ℤm.+ ℤm.+ (3 * (ws n * ws n))
      ≡⟨ cong₂ (λ u v → u ℤm.+ v) sq-t s3 ⟩
    traceᵉ π ℤm.* traceᵉ π ℤm.+ (ℤm.+ 3) ℤm.* (imᵉ π ℤm.* imᵉ π)
      ≡⟨ sym (four-norm π) ⟩
    (ℤm.+ 4) ℤm.* normᵉ π
      ≡⟨ cong (λ z → (ℤm.+ 4) ℤm.* z) (norm-alphaPow n) ⟩
    (ℤm.+ 4) ℤm.* ℤm.+ (pow3 n)
      ≡⟨ sym (ℤp.pos-* 4 (pow3 n)) ⟩
    ℤm.+ (4 * pow3 n)
      ∎)
  where
  π : Eisenstein
  π = powᵉ n frobα
  p : wt n ≡ ℤm.∣ traceᵉ π ∣
  p = proj₁ (witness-is-Frobenius-power n)
  q : ws n ≡ ℤm.∣ imᵉ π ∣
  q = proj₂ (witness-is-Frobenius-power n)
  sq-t : ℤm.+ (wt n * wt n) ≡ traceᵉ π ℤm.* traceᵉ π
  sq-t = trans (cong (λ z → ℤm.+ (z * z)) p) (sym (sq-abs (traceᵉ π)))
  sq-s : ℤm.+ (ws n * ws n) ≡ imᵉ π ℤm.* imᵉ π
  sq-s = trans (cong (λ z → ℤm.+ (z * z)) q) (sym (sq-abs (imᵉ π)))
  s3 : ℤm.+ (3 * (ws n * ws n)) ≡ (ℤm.+ 3) ℤm.* (imᵉ π ℤm.* imᵉ π)
  s3 = trans (ℤp.pos-* 3 (ws n * ws n)) (cong (λ z → (ℤm.+ 3) ℤm.* z) sq-s)

--------------------------------------------------------------------------------
-- §5 用一般定理重得 WeilRigidity 的闭实例
--------------------------------------------------------------------------------

wvf-norm-alpha : ∀ α → α *ᵉ conjᵉ α ≡ eis (ℤm.+ 3) 0ℤ → normᵉ α ≡ ℤm.+ 3
wvf-norm-alpha α h = wvf-eis-inj-re (trans (sym (norm-form α)) h)

wvf-trace-alpha : ∀ α t → α +ᵉ conjᵉ α ≡ eis t 0ℤ → traceᵉ α ≡ t
wvf-trace-alpha α t h = wvf-eis-inj-re (trans (sym (trace-sum-eq α)) h)

wvf-norm-E1 : normᵉ alpha-E1 ≡ ℤm.+ 3
wvf-norm-E1 = wvf-norm-alpha alpha-E1 norm-product-E1
wvf-trace-E1 : traceᵉ alpha-E1 ≡ t1-E1
wvf-trace-E1 = wvf-trace-alpha alpha-E1 t1-E1 trace-sum-E1
wvf-im-E1 : imᵉ alpha-E1 ≡ ℤm.+ 2
wvf-im-E1 = refl

wvf-norm-E2 : normᵉ alpha-E2 ≡ ℤm.+ 3
wvf-norm-E2 = wvf-norm-alpha alpha-E2 norm-product-E2
wvf-trace-E2 : traceᵉ alpha-E2 ≡ t1-E2
wvf-trace-E2 = wvf-trace-alpha alpha-E2 t1-E2 trace-sum-E2
wvf-im-E2 : imᵉ alpha-E2 ≡ ℤm.+ 1
wvf-im-E2 = refl

wvf-norm-E6 : normᵉ alpha-E6 ≡ ℤm.+ 3
wvf-norm-E6 = wvf-norm-alpha alpha-E6 norm-product-E6
wvf-trace-E6 : traceᵉ alpha-E6 ≡ t1-E6
wvf-trace-E6 = wvf-trace-alpha alpha-E6 t1-E6 trace-sum-E6
wvf-im-E6 : imᵉ alpha-E6 ≡ ℤm.+ 1
wvf-im-E6 = refl

wvf-norm-E2-9 : normᵉ alpha-E2-9 ≡ ℤm.+ 9
wvf-norm-E2-9 = wvf-eis-inj-re (trans (sym (norm-form alpha-E2-9)) norm-product-E2-9)
wvf-trace-E2-9 : traceᵉ alpha-E2-9 ≡ t2-E2
wvf-trace-E2-9 = wvf-trace-alpha alpha-E2-9 t2-E2 trace-sum-E2-9
wvf-im-E2-9 : imᵉ alpha-E2-9 ≡ ℤm.+ 3
wvf-im-E2-9 = refl

-- ★ 一般定理：本征值的 (迹, 虚部) 满足范数方程
weil-norm-from-alpha : ∀ n α t s →
  normᵉ α ≡ ℤm.+ (pow3 n) → traceᵉ α ≡ t → imᵉ α ≡ s →
  t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 n)
weil-norm-from-alpha n α t s hn ht hi =
  trans (sym (cong₂ (λ u v → u ℤm.* u ℤm.+ (ℤm.+ 3) ℤm.* (v ℤm.* v)) ht hi))
       (proj₂ (proj₂ (witnessFromAlpha n α hn)))

-- 与 WeilRigidity.weil-norm-E1 / E2 / E6 / E2-9 同一陈述，这里由一般定理给出
weil-norm-E1-from-alpha :
  t1-E1 ℤm.* t1-E1 ℤm.+ (ℤm.+ 3 ℤm.* (ℤm.+ 2 ℤm.* ℤm.+ 2)) ≡ ℤm.+ 4 ℤm.* q3
weil-norm-E1-from-alpha =
  weil-norm-from-alpha (suc zero) alpha-E1 t1-E1 (ℤm.+ 2) wvf-norm-E1 wvf-trace-E1 wvf-im-E1

weil-norm-E2-from-alpha :
  t1-E2 ℤm.* t1-E2 ℤm.+ (ℤm.+ 3 ℤm.* (ℤm.+ 1 ℤm.* ℤm.+ 1)) ≡ ℤm.+ 4 ℤm.* q3
weil-norm-E2-from-alpha =
  weil-norm-from-alpha (suc zero) alpha-E2 t1-E2 (ℤm.+ 1) wvf-norm-E2 wvf-trace-E2 wvf-im-E2

weil-norm-E6-from-alpha :
  t1-E6 ℤm.* t1-E6 ℤm.+ (ℤm.+ 3 ℤm.* (ℤm.+ 1 ℤm.* ℤm.+ 1)) ≡ ℤm.+ 4 ℤm.* q3
weil-norm-E6-from-alpha =
  weil-norm-from-alpha (suc zero) alpha-E6 t1-E6 (ℤm.+ 1) wvf-norm-E6 wvf-trace-E6 wvf-im-E6

weil-norm-E2-9-from-alpha :
  t2-E2 ℤm.* t2-E2 ℤm.+ (ℤm.+ 3 ℤm.* (ℤm.+ 3 ℤm.* ℤm.+ 3)) ≡ ℤm.+ 4 ℤm.* ℤm.+ 9
weil-norm-E2-9-from-alpha =
  weil-norm-from-alpha (suc (suc zero)) alpha-E2-9 t2-E2 (ℤm.+ 3)
    (trans wvf-norm-E2-9 refl) wvf-trace-E2-9 wvf-im-E2-9
