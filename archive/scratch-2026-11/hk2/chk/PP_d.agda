{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module PP_d where
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)
f : Trit → Trit → Trit
f d a = ((a ⊗ d) ⊗ d) ⊕ ((d ⊗ a) ⊗ d) ⊕ ((a ⊗ a) ⊗ d)
