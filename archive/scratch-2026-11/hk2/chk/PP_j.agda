{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module PP_j where
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)
f : Trit → Trit → Trit
f j a = ((a ⊗ j) ⊗ j) ⊕ ((j ⊗ a) ⊗ j) ⊕ ((a ⊗ a) ⊗ j)
