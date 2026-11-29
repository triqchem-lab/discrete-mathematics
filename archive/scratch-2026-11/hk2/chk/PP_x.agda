{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module PP_x where
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)
f : Trit → Trit → Trit
f x a = ((a ⊗ x) ⊗ x) ⊕ ((x ⊗ a) ⊗ x) ⊕ ((a ⊗ a) ⊗ x)
