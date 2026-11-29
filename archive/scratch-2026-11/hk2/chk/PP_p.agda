{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module PP_p where
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)
f : Trit → Trit → Trit
f b a = (((a ⊗ b) ⊗ b) ⊕ ((b ⊗ a) ⊗ b)) ⊕ ((a ⊗ a) ⊗ b)
g : Trit → Trit → Trit
g b a = ((a ⊗ (b ⊗ b)) ⊕ ((b ⊗ a) ⊗ b)) ⊕ (a ⊗ (a ⊗ b))
