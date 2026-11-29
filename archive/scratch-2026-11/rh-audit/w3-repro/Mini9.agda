module Mini9 where
open import Data.Nat using (ℕ; _*_)
open import Data.Integer using (ℤ; +_)
  renaming (_+_ to _+ℤ_; _*_ to _*ℤ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

T1 : ∀ (b : ℤ) (w : ℤ) → (w *ℤ (b *ℤ b)) ≡ (w *ℤ (b *ℤ b))
T1 b w = refl

T2 : ∀ t c b (prem : ((t *ℤ t) +ℤ (+ c)) ≡ ((+ 4) *ℤ (+ q0))) → ((prem-prem b t c prem) ≡ (prem-prem b t c prem))
  where postulate q0 : ℕ
        prem-prem : ∀ b t c (h : ((t *ℤ t) +ℤ (+ c)) ≡ ((+ 4) *ℤ (+ q0))) → ℤ
        prem-prem b t c h = (t *ℤ t) *ℤ (b *ℤ b)
