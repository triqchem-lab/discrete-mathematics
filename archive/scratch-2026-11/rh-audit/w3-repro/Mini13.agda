module Mini13 where
open import Data.Nat using (ℕ; _*_)
open import Data.Integer using (ℤ; +_)
  renaming (_+_ to _+ℤ_; _*_ to _*ℤ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Data.Integer.Properties using (*-distribʳ-+)

postulate
  prem : ∀ t q c → ((t *ℤ t) +ℤ (+ c)) ≡ ((+ 4) *ℤ (+ q))

T2 : ∀ t q c b → (((+ 4) *ℤ (+ q)) *ℤ (b *ℤ b))
        ≡ ((t *ℤ t) *ℤ (b *ℤ b)) +ℤ ((+ c) *ℤ (b *ℤ b))
T2 t q c b =
  trans (cong (λ w → w *ℤ (b *ℤ b)) (sym (prem t q c)))
        (*-distribʳ-+ (b *ℤ b) (t *ℤ t) (+ c))
