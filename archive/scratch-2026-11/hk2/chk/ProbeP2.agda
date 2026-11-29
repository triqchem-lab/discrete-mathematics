{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module ProbeP2 where
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≤_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
e₁ : Fin 2 → ℕ
e₁ fzero = 1
e₁ (fsuc fzero) = 0
f : Fin 7 → Fin 2 → Fin 2 → ℕ
f (fzero) fzero fsuc fzero = 2
f _ _ _ = 0
