module Mini5 where
open import Data.Nat using (ℕ; _*_)
open import Data.Integer using (ℤ; +_)
  renaming (_+_ to _+ℤ_; _*_ to _*ℤ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Data.Integer.Properties using (*-distribʳ-+)
test1 : ∀ a b c → ((+ c) *ℤ (b *ℤ b)) ≡ ((+ c) *ℤ (b *ℤ b))
test1 a b c = refl
test2 : ∀ t q c a b → (t *ℤ t) *ℤ (b *ℤ b) +ℤ ((+ c) *ℤ (b *ℤ b))
     ≡ ((+ 4) *ℤ (+ q)) *ℤ (b *ℤ b)
test2 t q c a b = cong (_*ℤ (b *ℤ b)) prem
  where postulate prem : (t *ℤ t) +ℤ (+ c) ≡ (+ 4) *ℤ (+ q)
