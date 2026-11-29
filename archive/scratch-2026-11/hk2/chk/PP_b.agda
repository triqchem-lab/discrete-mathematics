{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module PP_b where
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)
f : Trit → Trit → Trit
f b a = ((a ⊗ b) ⊗ b) ⊕ ((b ⊗ a) ⊗ b) ⊕ ((a ⊗ a) ⊗ b)
