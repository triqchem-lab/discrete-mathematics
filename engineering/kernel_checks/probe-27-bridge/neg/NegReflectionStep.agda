{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegReflectionStep where

open import Data.Fin using (Fin)
open import Data.Fin.Properties using (all?)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.State27 using (State27; decEqState27)
open import Sovereign.Logic.Transition27 using (stepAt27)
open import Sovereign.Logic.TransInv27 using (neg27)
open import Sovereign.Logic.Orbit11 using (decAllState27)
open import Sovereign.Logic.Relation27 using (isYes-holds)

-- 错误的断言：反射与单步交换。实际上反射把「+1 步」变成「−1 步」（= 连步两次），
-- 内核判定必须报否。正确版本 neg27-step : neg27 (stepAt27 j s) ≡ stepAt27 j (stepAt27 j (neg27 s))。
wrong-step : ∀ (j : Fin 3) (s : State27) → neg27 (stepAt27 j s) ≡ stepAt27 j (neg27 s)
wrong-step =
  isYes-holds
    (all? λ j →
      decAllState27
        (λ s → neg27 (stepAt27 j s) ≡ stepAt27 j (neg27 s))
        (λ s → decEqState27 (neg27 (stepAt27 j s)) (stepAt27 j (neg27 s))))
    refl
