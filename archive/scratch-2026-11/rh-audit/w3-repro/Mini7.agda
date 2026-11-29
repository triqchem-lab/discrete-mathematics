module Mini7 where
open import Data.Nat using (ℕ; _*_)
open import Data.Integer as ℤI using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open Data.Integer.Properties using (*-distribʳ-+)
open ℤI renaming (_+_ to _+ℤ_; _*_ to _*ℤ_)

S2 : ∀ t q c a b → (t *ℤ t) +ℤ (+ c) ≡ ((+ 4) *ℤ (+ q))
   → ((t *ℤ t) *ℤ (b *ℤ b)) +ℤ ((+ c) *ℤ (b *ℤ b))
   ≡ (((+ 4) *ℤ (+ q)) *ℤ (b *ℤ b))
S2 t q c a b prem =
  trans (sym (*-distribʳ-+ (b *ℤ b) (t *ℤ t) (+ c)))
        (cong (λ w → w *ℤ (b *ℤ b)) prem)
