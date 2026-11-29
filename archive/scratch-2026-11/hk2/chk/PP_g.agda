{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module PP_g where
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)
f : Trit → Trit → Trit
f g a = ((a ⊗ g) ⊗ g) ⊕ ((g ⊗ a) ⊗ g) ⊕ ((a ⊗ a) ⊗ g)
