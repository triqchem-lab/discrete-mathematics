{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module ProbeP where
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
f : Fin 2 → Fin 2 → Set
f fzero (fsuc fzero) = Fin 2
f _ _ = Fin 1
g : Fin 7 → Fin 2 → Set
g (fsuc (fsuc fzero)) (fsuc fzero) = Fin 2
g _ _ = Fin 1
