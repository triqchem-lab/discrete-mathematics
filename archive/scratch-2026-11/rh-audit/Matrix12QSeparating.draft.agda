{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix12QSeparating
-- M15-N1: 144-下界维数论证锚点——ℚ 载体分离泛函（self 方向）
--
-- 数学背景: 每个基向量 E_{ik} 都有分离泛函 ℓ_{ik} = 1ℚ 于其上。
-- 载体: stdlib Data.Rational (ℚ, 0 postulate 域)。
-- 诚实边界: away 方向与 Steinitz 交换引理 [候选级待续]。

module Sovereign.Algebra.LinearAlgebra.Matrix12QSeparating where

open import Data.Nat using (ℕ; zero; suc)

open import Data.Bool using (Bool; true; false)
open import Data.Fin using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ-injective)
open import Data.Vec using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
open import Relation.Nullary using (yes; no)

open import Sovereign.Algebra.Spectral.DCCayleyGraph using (Matrix12)

eqN : ℕ → ℕ → Bool
eqN zero zero = true
eqN zero (suc _) = false
eqN (suc _) zero = false
eqN (suc x) (suc y) = eqN x y

eqN-refl : ∀ x → eqN x x ≡ true
eqN-refl zero = refl
eqN-refl (suc x) = eqN-refl x

qδ : Bool → Bool → ℚ
qδ true true = 1ℚ
qδ _ _ = 0ℚ

E^Q : Fin 12 → Fin 12 → Matrix12 ℚ
E^Q ii kk = tabulate (λ r → tabulate (λ c →
  qδ (eqN (toℕ r) (toℕ ii)) (eqN (toℕ c) (toℕ kk))))

ℓ : Fin 12 → Fin 12 → Matrix12 ℚ → ℚ
ℓ i k M = lookup (lookup M i) k

self : ∀ (i k : Fin 12) → ℓ i k (E^Q i k) ≡ 1ℚ
self i k =
  trans (cong (λ row → lookup row k)
              (lookup∘tabulate (λ r → tabulate (λ c →
                qδ (eqN (toℕ r) (toℕ i)) (eqN (toℕ c) (toℕ k))))) i)
  (trans (lookup∘tabulate (λ c → qδ (eqN (toℕ i) (toℕ i)) (eqN (toℕ c) (toℕ k)))) k
         refl)
