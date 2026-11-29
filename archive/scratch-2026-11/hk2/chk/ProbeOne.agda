{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module ProbeOne where
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; _⊕_; _⊗_; negate)
r6 : ∀ (x : Trit) → (negate x ⊕ x) ≡ T₀
r6 x = refl
