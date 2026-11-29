{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module ProbeParse2 where
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)

f₅ : Trit → Trit → Trit → Trit
f₅ a b g = ((a ⊗ b) ⊗ g) ⊕ ((b ⊗ a) ⊗ g) ⊕ ((a ⊗ a) ⊗ g)

f₆ : Trit → Trit → Trit → Trit
f₆ a c g = ((a ⊗ c) ⊗ g) ⊕ ((c ⊗ a) ⊗ g) ⊕ ((a ⊗ a) ⊗ g)

f₇ : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit
f₇ p q r s t u v w z = (((p ⊗ t) ⊗ z) ⊕ ((q ⊗ u) ⊗ v) ⊕ ((r ⊗ s) ⊗ w)) ⊕ negate (((r ⊗ t) ⊗ v) ⊕ ((q ⊗ s) ⊗ z) ⊕ ((p ⊗ u) ⊗ w))

f₈ : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit
f₈ a b c d e f g h i = (((a ⊗ e) ⊗ i) ⊕ ((b ⊗ f) ⊗ g) ⊕ ((c ⊗ d) ⊗ h)) ⊕ negate (((c ⊗ e) ⊗ g) ⊕ ((b ⊗ d) ⊗ i) ⊕ ((a ⊗ f) ⊗ h))
