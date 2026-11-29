module Mini11 where
open import Data.Nat using (ℕ; _*_)
open import Data.Integer using (ℤ; +_)
  renaming (_+_ to _+ℤ_; _*_ to _*ℤ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

T1 : ∀ q b → (((+ 4) *ℤ (+ q)) *ℤ (b *ℤ b)) ≡ (((+ 4) *ℤ (+ q)) *ℤ (b *ℤ b))
T1 q b = refl
