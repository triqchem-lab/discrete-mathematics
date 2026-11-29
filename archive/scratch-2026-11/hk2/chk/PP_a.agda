{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module PP_a where
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)
f : Trit → Trit → Trit
f a a = ((a ⊗ a) ⊗ a) ⊕ ((a ⊗ a) ⊗ a) ⊕ ((a ⊗ a) ⊗ a)
