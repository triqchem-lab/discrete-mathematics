{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegReflectionTrich where

open import Data.Nat using (_<_)
open import Data.Fin using (toℕ)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (_⊎?_)
open import Sovereign.Logic.State27 using (State27; st27-code)
open import Sovereign.Logic.TransInv27 using (neg27)
open import Sovereign.Logic.Orbit11 using (decAllState27)
open import Sovereign.Logic.Relation27 using (isYes-holds)
open import Sovereign.Logic.Reflection27 using (neg27-fixed?; neg27-lower?)

-- 错误的断言：三分手可以去掉第三种（「neg27 s 较小」）——每个状态要么不动、要么自己较小。
-- 编码较大的一半不满足 → 内核判定必须报否。正确版本 neg27-trich 有第三种。
wrong-trich : ∀ s → (neg27 s ≡ s) ⊎ (toℕ (st27-code s) < toℕ (st27-code (neg27 s)))
wrong-trich =
  isYes-holds
    (decAllState27
      (λ s → (neg27 s ≡ s) ⊎ (toℕ (st27-code s) < toℕ (st27-code (neg27 s))))
      (λ s → neg27-fixed? s ⊎? neg27-lower? s))
    refl
