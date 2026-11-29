{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module PP_q where
open import Data.Nat using (_+_)
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)
f : Trit → Trit → Trit
f a b = a ⊕ b
bad : Trit → Trit → Trit → Trit
bad a b c = a ⊕ b ⊕ c
