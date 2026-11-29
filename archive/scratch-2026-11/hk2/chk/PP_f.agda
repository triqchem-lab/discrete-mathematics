{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module PP_f where
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)
f : Trit → Trit → Trit
f f a = ((a ⊗ f) ⊗ f) ⊕ ((f ⊗ a) ⊗ f) ⊕ ((a ⊗ a) ⊗ f)
