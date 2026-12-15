{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegReach where
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.State27 using (State27)
open import Sovereign.Logic.Transition27 using (stepAt27)
-- 错误引理：声称第 1 个坐标的步进会改第 0 个坐标
wrong-step : stepAt27 (fsuc fzero) (fzero , fzero , fzero) ≡ (fsuc fzero , fzero , fzero)
wrong-step = refl
