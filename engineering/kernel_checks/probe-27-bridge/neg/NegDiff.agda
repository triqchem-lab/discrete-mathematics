{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegDiff where
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.Reach27 using (diff3; succN)
-- 错误引理：声称从 0 走一步能到 2
wrong-diff : succN (diff3 fzero (fsuc fzero)) fzero ≡ (fsuc (fsuc fzero))
wrong-diff = refl
