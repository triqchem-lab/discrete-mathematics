{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module PP_e where
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)
f : Trit → Trit → Trit
f e a = ((a ⊗ e) ⊗ e) ⊕ ((e ⊗ a) ⊗ e) ⊕ ((a ⊗ a) ⊗ e)
