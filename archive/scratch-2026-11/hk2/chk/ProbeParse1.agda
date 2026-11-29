{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module ProbeParse1 where
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)

f₁ : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit
f₁ a b c d e f g h i = (((a ⊗ e) ⊗ i) ⊕ ((b ⊗ f) ⊗ g) ⊕ ((c ⊗ d) ⊗ h)) ⊕ negate (((c ⊗ e) ⊗ g) ⊕ ((b ⊗ d) ⊗ i) ⊕ ((a ⊗ f) ⊗ h))

f₂ : Trit → Trit → Trit
f₂ a e i = ((a ⊗ e) ⊗ i) ⊕ ((a ⊗ e) ⊗ i)

f₃ : Trit → Trit → Trit → Trit
f₃ a e h i = ((a ⊗ e) ⊗ i) ⊕ ((a ⊗ f₂) ⊗ h)

f₄ : Trit → Trit → Trit → Trit → Trit
f₄ a d e i = ((a ⊗ e) ⊗ i) ⊕ ((d ⊗ e) ⊗ i) ⊕ ((a ⊗ d) ⊗ i)
