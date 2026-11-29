{-# OPTIONS --rewriting --guardedness #-}
module D2probe where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.Properties using (+-suc; suc-injective)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (_∘_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Application.Problems.RH.NoNormT0Even
  using (module NoNormPrelude)
open import Sovereign.Application.Problems.RH.NormClassify
  using (shape1; mul4-3out; distr-sym)
open import Sovereign.Application.Problems.RH.Mod3Core
  using (tri3-split; no-suc-mult3; sq-suc; sq3ʳ; mult3-inj; 3suc)
open NoNormPrelude using (pow3; *-comm)

--------------------------------------------------------------------------------
-- 载体（同 NormD1）
--------------------------------------------------------------------------------

solD1 : ℕ → ℕ → ℕ → Set
solD1 n x y = x * x + y * y ≡ 4 * pow3 n

--------------------------------------------------------------------------------
-- D2a. 和式 mod-3 矛盾核 mirror: suc²(3·A) ≢ 3·q
--------------------------------------------------------------------------------

nm3s2 : ∀ A q → suc (suc (3 * A)) ≡ 3 * q → ⊥
nm3s2 A zero ()
nm3s2 A (suc q') h =
  no-suc-mult3 q' A
    (sym (trans (suc-injective (suc-injective (trans h (3suc q'))))
                (cong (λ z → suc z) (*-comm q' 3))))

--------------------------------------------------------------------------------
-- D2b. x² 形状引理 r=1: x ≡ 3q+1 ⇒ x² ≡ suc(3·K₁)
--------------------------------------------------------------------------------

x1-shape : ∀ q x → x ≡ suc (q * 3) → x * x ≡ suc (3 * ((q + q) + 3 * (q * q)))
x1-shape q x ex = begin
  x * x                                                                ≡⟨ cong₂ _*_ ex ex ⟩
  suc (q * 3) * suc (q * 3)                                           ≡⟨ sq-suc (q * 3) ⟩
  suc ((q * 3) + ((q * 3) + (q * 3) * (q * 3)))                        ≡⟨ cong suc (shape1 q) ⟩
  suc (3 * ((q + q) + 3 * (q * q)))                                    ∎
  where open ≡-Reasoning

--------------------------------------------------------------------------------
-- D2c. x² 形状引理 r=2: x ≡ 3q+2 ⇒ x² ≡ suc(3·suc J)（suc⁴ 经 3suc 归一）
--------------------------------------------------------------------------------

x2-shape : ∀ q x → x ≡ suc (suc (q * 3))
         → x * x ≡ suc (3 * suc (q + (q + ((q + q) + 3 * (q * q)))))
x2-shape q x ex = tt-shifted
  where
  K1 = (q + q) + 3 * (q * q)
  J  = q + (q + K1)
  a' = suc (q * 3)
  aa : a' * a' ≡ suc (3 * K1)
  aa = trans (sq-suc (q * 3)) (cong suc (shape1 q))
  inner1 : a' + a' * a' ≡ suc (suc ((q * 3) + 3 * K1))
  inner1 = trans (cong (λ z → suc (q * 3) + z) aa)
                 (cong suc (+-suc (q * 3) (3 * K1)))
  inner2 : a' + (a' + a' * a')
         ≡ suc (suc (suc ((q * 3) + ((q * 3) + 3 * K1))))
  inner2 = trans (cong (λ z → suc (q * 3) + z) inner1)
                 (trans (cong suc (+-suc (q * 3) (suc ((q * 3) + 3 * K1))))
                        (cong (suc ∘ suc)
                              (+-suc (q * 3) ((q * 3) + 3 * K1))))
  inner3 : (q * 3) + ((q * 3) + 3 * K1) ≡ J * 3
  inner3 = trans inner3core (*-comm 3 J)
    where
    inner3core : (q * 3) + ((q * 3) + 3 * K1) ≡ 3 * J
    inner3core = begin
      q * 3 + (q * 3 + 3 * K1)
        ≡⟨ cong (λ z → q * 3 + (z + 3 * K1)) (*-comm q 3) ⟩
      q * 3 + (3 * q + 3 * K1)
        ≡⟨ cong (λ z → q * 3 + z) (distr-sym 3 q K1) ⟩
      q * 3 + 3 * (q + K1)
        ≡⟨ cong (λ z → z + 3 * (q + K1)) (*-comm q 3) ⟩
      3 * q + 3 * (q + K1)
        ≡⟨ distr-sym 3 q (q + K1) ⟩
      3 * J
      ∎
      where open ≡-Reasoning
  tt : x * x ≡ suc (suc (suc (suc (J * 3))))
  tt = trans (cong₂ _*_ ex ex)
      (trans (sq-suc a')
      (trans (cong suc inner2)
             (cong (λ z → suc (suc (suc (suc z)))) inner3)))
  tt-shifted : x * x ≡ suc (3 * suc J)
  tt-shifted = trans tt (sym (cong suc (3suc J)))

--------------------------------------------------------------------------------
-- D2d. 和式形状件
--------------------------------------------------------------------------------

-- suc(3A) + 3B ≡ suc(3·(A+B))（LHS 定义归约 suc(3A+3B) + cong）
s1s0 : ∀ A B → suc (3 * A) + 3 * B ≡ suc (3 * (A + B))
s1s0 A B = cong suc (distr-sym 3 A B)

-- 3C + suc(3K) ≡ suc(3·(C+K))
s0s1 : ∀ C K → 3 * C + suc (3 * K) ≡ suc (3 * (C + K))
s0s1 C K = trans (+-suc (3 * C) (3 * K)) (cong suc (distr-sym 3 C K))

-- suc(3A) + suc(3B) ≡ suc²(3·(A+B))
s1s1 : ∀ A B → suc (3 * A) + suc (3 * B) ≡ suc (suc (3 * (A + B)))
s1s1 A B = trans (cong suc (+-suc (3 * A) (3 * B))) (cong (suc ∘ suc) (distr-sym 3 A B))

--------------------------------------------------------------------------------
-- D2e. x ≢ 0 (mod 3) 的矛盾（对 y 三案分支）
--------------------------------------------------------------------------------

xnz1 : ∀ m q x y → solD1 (suc (suc m)) x y → x ≡ suc (q * 3) → ⊥
xnz1 m q x y h ex = R
  where
  K1 = (q + q) + 3 * (q * q)
  xx : x * x ≡ suc (3 * K1)
  xx = x1-shape q x ex
  D : x * x + y * y ≡ 3 * (4 * pow3 (suc m))
  D = trans h (mul4-3out (pow3 (suc m)))
  R : ⊥
  R with tri3-split y
  ... | inj₁ (s₀ , ey) =
    ⊥-elim (no-suc-mult3 (K1 + 3 * (s₀ * s₀)) (4 * pow3 (suc m)) B)
    where
    yy : y * y ≡ 3 * (3 * (s₀ * s₀))
    yy = trans (cong₂ _*_ ey ey) (sq3ʳ s₀)
    S : x * x + y * y ≡ suc (3 * (K1 + 3 * (s₀ * s₀)))
    S = trans (cong (λ z → z + y * y) xx)
          (trans (cong (λ z → suc (3 * K1) + z) yy)
                 (s1s0 K1 (3 * (s₀ * s₀))))
    B : suc (3 * (K1 + 3 * (s₀ * s₀))) ≡ 3 * (4 * pow3 (suc m))
    B = trans (sym S) D
  ... | inj₂ (inj₁ (q' , ey)) =
    ⊥-elim (nm3s2 (K1 + K1') (4 * pow3 (suc m)) B)
    where
    K1' = (q' + q') + 3 * (q' * q')
    yy : y * y ≡ suc (3 * K1')
    yy = x1-shape q' y ey
    S : x * x + y * y ≡ suc (suc (3 * (K1 + K1')))
    S = trans (cong (λ z → z + y * y) xx)
          (trans (cong (λ z → suc (3 * K1) + z) yy) (s1s1 K1 K1'))
    B : suc (suc (3 * (K1 + K1'))) ≡ 3 * (4 * pow3 (suc m))
    B = trans (sym S) D
  ... | inj₂ (inj₂ (q' , ey)) =
    ⊥-elim (nm3s2 (K1 + suc J') (4 * pow3 (suc m)) B)
    where
    J' = q' + (q' + ((q' + q') + 3 * (q' * q')))
    yy : y * y ≡ suc (3 * suc J')
    yy = x2-shape q' y ey
    S : x * x + y * y ≡ suc (suc (3 * (K1 + suc J')))
    S = trans (cong (λ z → z + y * y) xx)
          (trans (cong (λ z → suc (3 * K1) + z) yy) (s1s1 K1 (suc J')))
    B : suc (suc (3 * (K1 + suc J'))) ≡ 3 * (4 * pow3 (suc m))
    B = trans (sym S) D

xnz2 : ∀ m q x y → solD1 (suc (suc m)) x y → x ≡ suc (suc (q * 3)) → ⊥
xnz2 m q x y h ex = R
  where
  K1 = (q + q) + 3 * (q * q)
  J  = q + (q + K1)
  xx : x * x ≡ suc (3 * suc J)
  xx = x2-shape q x ex
  D : x * x + y * y ≡ 3 * (4 * pow3 (suc m))
  D = trans h (mul4-3out (pow3 (suc m)))
  R : ⊥
  R with tri3-split y
  ... | inj₁ (s₀ , ey) =
    ⊥-elim (no-suc-mult3 (suc J + 3 * (s₀ * s₀)) (4 * pow3 (suc m)) B)
    where
    yy : y * y ≡ 3 * (3 * (s₀ * s₀))
    yy = trans (cong₂ _*_ ey ey) (sq3ʳ s₀)
    S : x * x + y * y ≡ suc (3 * (suc J + 3 * (s₀ * s₀)))
    S = trans (cong (λ z → z + y * y) xx)
          (trans (cong (λ z → suc (3 * suc J) + z) yy)
                 (s1s0 (suc J) (3 * (s₀ * s₀))))
    B : suc (3 * (suc J + 3 * (s₀ * s₀))) ≡ 3 * (4 * pow3 (suc m))
    B = trans (sym S) D
  ... | inj₂ (inj₁ (q' , ey)) =
    ⊥-elim (nm3s2 (suc J + K1') (4 * pow3 (suc m)) B)
    where
    K1' = (q' + q') + 3 * (q' * q')
    yy : y * y ≡ suc (3 * K1')
    yy = x1-shape q' y ey
    S : x * x + y * y ≡ suc (suc (3 * (suc J + K1')))
    S = trans (cong (λ z → z + y * y) xx)
          (trans (cong (λ z → suc (3 * suc J) + z) yy) (s1s1 (suc J) K1'))
    B : suc (suc (3 * (suc J + K1'))) ≡ 3 * (4 * pow3 (suc m))
    B = trans (sym S) D
  ... | inj₂ (inj₂ (q' , ey)) =
    ⊥-elim (nm3s2 (suc J + suc J') (4 * pow3 (suc m)) B)
    where
    J' = q' + (q' + ((q' + q') + 3 * (q' * q')))
    yy : y * y ≡ suc (3 * suc J')
    yy = x2-shape q' y ey
    S : x * x + y * y ≡ suc (suc (3 * (suc J + suc J')))
    S = trans (cong (λ z → z + y * y) xx)
          (trans (cong (λ z → suc (3 * suc J) + z) yy) (s1s1 (suc J) (suc J')))
    B : suc (suc (3 * (suc J + suc J'))) ≡ 3 * (4 * pow3 (suc m))
    B = trans (sym S) D

--------------------------------------------------------------------------------
-- D2f. y ≢ 0 (mod 3) 的矛盾（x ≡ t₀·3 已定; y = 3q+1 / 3q+2 两案）
--------------------------------------------------------------------------------

ynz1 : ∀ m t₀ q x y → solD1 (suc (suc m)) x y
     → x ≡ t₀ * 3 → y ≡ suc (q * 3) → ⊥
ynz1 m t₀ q x y h ex ey =
  ⊥-elim (no-suc-mult3 (3 * (t₀ * t₀) + K1) (4 * pow3 (suc m)) B)
  where
  K1 = (q + q) + 3 * (q * q)
  xx : x * x ≡ 3 * (3 * (t₀ * t₀))
  xx = trans (cong₂ _*_ ex ex) (sq3ʳ t₀)
  yy : y * y ≡ suc (3 * K1)
  yy = x1-shape q y ey
  S : x * x + y * y ≡ suc (3 * (3 * (t₀ * t₀) + K1))
  S = trans (cong₂ _+_ xx yy) (s0s1 (3 * (t₀ * t₀)) K1)
  D : x * x + y * y ≡ 3 * (4 * pow3 (suc m))
  D = trans h (mul4-3out (pow3 (suc m)))
  B : suc (3 * (3 * (t₀ * t₀) + K1)) ≡ 3 * (4 * pow3 (suc m))
  B = trans (sym S) D

ynz2 : ∀ m t₀ q x y → solD1 (suc (suc m)) x y
     → x ≡ t₀ * 3 → y ≡ suc (suc (q * 3)) → ⊥
ynz2 m t₀ q x y h ex ey =
  ⊥-elim (no-suc-mult3 (3 * (t₀ * t₀) + suc J') (4 * pow3 (suc m)) B)
  where
  J' = q + (q + ((q + q) + 3 * (q * q)))
  xx : x * x ≡ 3 * (3 * (t₀ * t₀))
  xx = trans (cong₂ _*_ ex ex) (sq3ʳ t₀)
  yy : y * y ≡ suc (3 * suc J')
  yy = x2-shape q y ey
  S : x * x + y * y ≡ suc (3 * (3 * (t₀ * t₀) + suc J'))
  S = trans (cong₂ _+_ xx yy) (s0s1 (3 * (t₀ * t₀)) (suc J'))
  D : x * x + y * y ≡ 3 * (4 * pow3 (suc m))
  D = trans h (mul4-3out (pow3 (suc m)))
  B : suc (3 * (3 * (t₀ * t₀) + suc J')) ≡ 3 * (4 * pow3 (suc m))
  B = trans (sym S) D

--------------------------------------------------------------------------------
-- D2g. r=0 双剥层 + 递降核
--------------------------------------------------------------------------------

sol-nextD1 : ∀ m t₀ s₀ x y → solD1 (suc (suc m)) x y
           → x ≡ t₀ * 3 → y ≡ s₀ * 3 → solD1 m t₀ s₀
sol-nextD1 m t₀ s₀ x y h ex ey =
  mult3-inj (t₀ * t₀ + s₀ * s₀) (4 * pow3 m)
    (mult3-inj (3 * (t₀ * t₀ + s₀ * s₀)) (3 * (4 * pow3 m)) R)
  where
  sqx : x * x ≡ 3 * (3 * (t₀ * t₀))
  sqx = trans (cong₂ _*_ ex ex) (sq3ʳ t₀)
  sqy : y * y ≡ 3 * (3 * (s₀ * s₀))
  sqy = trans (cong₂ _*_ ey ey) (sq3ʳ s₀)
  A0 : x * x + y * y ≡ 3 * (3 * (t₀ * t₀)) + 3 * (3 * (s₀ * s₀))
  A0 = cong₂ _+_ sqx sqy
  B : 3 * (3 * (t₀ * t₀)) + 3 * (3 * (s₀ * s₀))
      ≡ 3 * (3 * (t₀ * t₀ + s₀ * s₀))
  B = trans (distr-sym 3 (3 * (t₀ * t₀)) (3 * (s₀ * s₀)))
            (cong (3 *_) (distr-sym 3 (t₀ * t₀) (s₀ * s₀)))
  P : x * x + y * y ≡ 3 * (3 * (t₀ * t₀ + s₀ * s₀))
  P = trans A0 B
  D : 4 * pow3 (suc (suc m)) ≡ 3 * (3 * (4 * pow3 m))
  D = trans (mul4-3out (pow3 (suc m))) (cong (3 *_) (mul4-3out (pow3 m)))
  Q : x * x + y * y ≡ 3 * (3 * (4 * pow3 m))
  Q = trans h D
  R : 3 * (3 * (t₀ * t₀ + s₀ * s₀)) ≡ 3 * (3 * (4 * pow3 m))
  R = trans (sym P) Q

descentD1 : ∀ m x y → solD1 (suc (suc m)) x y
          → Σ ℕ (λ t₀ → x ≡ t₀ * 3 × Σ ℕ (λ s₀ → y ≡ s₀ * 3 × solD1 m t₀ s₀))
descentD1 m x y h with tri3-split x
descentD1 m x y h | inj₁ (t₀ , ex) with tri3-split y
descentD1 m x y h | inj₁ (t₀ , ex) | inj₁ (s₀ , ey) =
  t₀ , ex , s₀ , ey , sol-nextD1 m t₀ s₀ x y h ex ey
descentD1 m x y h | inj₁ (t₀ , ex) | inj₂ (inj₁ (q , ey)) =
  ⊥-elim (ynz1 m t₀ q x y h ex ey)
descentD1 m x y h | inj₁ (t₀ , ex) | inj₂ (inj₂ (q , ey)) =
  ⊥-elim (ynz2 m t₀ q x y h ex ey)
descentD1 m x y h | inj₂ (inj₁ (q , ex)) = ⊥-elim (xnz1 m q x y h ex)
descentD1 m x y h | inj₂ (inj₂ (q , ex)) = ⊥-elim (xnz2 m q x y h ex)
