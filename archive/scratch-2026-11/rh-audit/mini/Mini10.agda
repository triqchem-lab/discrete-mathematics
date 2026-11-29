module Mini10 where
open import Data.Nat using (ℕ; _*_)
open import Data.Integer using (ℤ; +_)
  renaming (_+_ to _+ℤ_; _*_ to _*ℤ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Data.Integer.Properties using (*-distribʳ-+)

S2 : ∀ t q c a b → ((+ 4) *ℤ (+ q)) ≡ ((t *ℤ t) +ℤ (+ c))
   → (((+ 4) *ℤ (+ q)) *ℤ (b *ℤ b))
   ≡ ((t *ℤ t) *ℤ (b *ℤ b)) +ℤ ((+ c) *ℤ (b *ℤ b))
S2 t q c a b prem =
  trans (cong (λ w → w *ℤ (b *ℤ b)) prem)
        (*-distribʳ-+ (b *ℤ b) (t *ℤ t) (+ c))
