{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module PP_i where
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)
f : Trit → Trit → Trit
f i a = ((a ⊗ i) ⊗ i) ⊕ ((i ⊗ a) ⊗ i) ⊕ ((a ⊗ a) ⊗ i)
