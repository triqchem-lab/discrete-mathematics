{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module ProbeP4 where
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≤_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
e : Fin 2 → ℕ
e zero = 1
e (suc zero) = 0
