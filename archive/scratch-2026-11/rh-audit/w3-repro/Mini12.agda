module Mini12 where
open import Data.Nat using (ℕ; _*_)
open import Data.Integer using (ℤ; +_)
  renaming (_+_ to _+ℤ_; _*_ to _*ℤ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Data.Integer.Properties using (*-distribʳ-+)

postulate
  prem : ∀ t q c → ((t *ℤ t) +ℤ (+ c)) ≡ ((+ 4) *ℤ (+ q))

T1 : ∀ t q c b → ((t *ℤ t) +ℤ (+ c)) *ℤ (b *ℤ b)
        ≡ ((+ 4) *ℤ (+ q)) *ℤ (b *ℤ b)
T1 t q c b = cong (λ w → w *ℤ (b *ℤ b)) (prem t q c)
