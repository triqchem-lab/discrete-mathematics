{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegAlgebraOrder where
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_,_)
open import Relation.Nullary using (isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.State27 using (decEqState27)
open import Sovereign.Logic.Transition27 using (frob27; stepAt27)
open import Sovereign.Logic.Relation27 using (Rel27; rel27-from-pred; rel27-compose)
open import Sovereign.Logic.Rel27Algebra using (rel27-converse)

one₃ : Fin 3
one₃ = fsuc fzero

step2-table : Rel27
step2-table = rel27-from-pred (λ s t → isYes (decEqState27 (stepAt27 one₃ s) t))

frob-table : Rel27
frob-table = rel27-from-pred (λ s t → isYes (decEqState27 (frob27 s) t))

-- 错误的律：反序律把次序写反（(R ∘ S)⌝ ≡ R⌝ ∘ S⌝；正确的是 S⌝ ∘ R⌝）。
-- 坐标步进与 Frobenius 不可交换，内核整表计算必须报否。
wrong-converse-compose :
  rel27-converse (rel27-compose step2-table frob-table) ≡
  rel27-compose (rel27-converse step2-table) (rel27-converse frob-table)
wrong-converse-compose = refl
