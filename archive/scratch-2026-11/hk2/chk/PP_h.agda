{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module PP_h where
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)
f : Trit → Trit → Trit
f h a = ((a ⊗ h) ⊗ h) ⊕ ((h ⊗ a) ⊗ h) ⊕ ((a ⊗ a) ⊗ h)
