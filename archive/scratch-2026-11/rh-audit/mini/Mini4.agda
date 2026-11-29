module Mini4 where
open import Data.Nat using (ℕ; _*_)
open import Data.Integer using (ℤ; +_; _≡_)
  renaming (_+_ to _+ℤ_; _*_ to _*ℤ_)
open import Relation.Binary.PropositionalEquality using (_≡_)
postulate
  prem : ∀ t q c → (t *ℤ t) +ℤ (+ c) ≡ (+ 4) *ℤ (+ q)
