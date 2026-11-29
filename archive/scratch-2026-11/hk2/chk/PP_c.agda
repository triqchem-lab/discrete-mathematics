{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module PP_c where
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)
f : Trit → Trit → Trit
f c a = ((a ⊗ c) ⊗ c) ⊕ ((c ⊗ a) ⊗ c) ⊕ ((a ⊗ a) ⊗ c)
