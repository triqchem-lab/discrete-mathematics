{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegOrbit11Missing where
open import Data.Nat using (ℕ)
open import Data.Bool using (if_then_else_)
open import Data.List using (List; []; _∷_; length; concatMap; filter; allFin)
open import Data.Vec using (Vec; lookup; tabulate)
open import Data.Fin using (Fin; zero) renaming (suc to fsuc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product using (_,_)
open import Relation.Nullary.Decidable.Core using (isYes)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.State27 using (State27; decEqState27)
open import Sovereign.Logic.Transition27 using (f0; f1; f2)
open import Sovereign.Logic.Relation27 using (decBoolEq; isYes-holds)
open import Sovereign.Logic.Orbit11 using (Orbit11; cells; decAllState27; ≡ℕ?)

o2 : Fin 11
o2 = fsuc (fsuc zero)

-- 错表：把下标 2 的不动点 (2,0,0) 换成 (2,1,0)。
bad-cells : Vec (List State27) 11
bad-cells =
  tabulate (λ i → if isYes (i ≟ o2) then ((f2 , f1 , f0) ∷ []) else lookup cells i)

bad-members : Fin 11 → List State27
bad-members o = lookup bad-cells o

bad-all : List State27
bad-all = concatMap bad-members (allFin 11)

-- 错误的全称命题：声称错表里每个状态仍恰出现一次。
-- 内核对 27 个状态逐个计数：(2,0,0) 是 0 次，(2,1,0) 是 2 次（它本来是循环 3 的成员）→ 必须报否。
wrong-once : ∀ s → length (filter (decEqState27 s) bad-all) ≡ 1
wrong-once =
  isYes-holds
    (decAllState27
      (λ s → length (filter (decEqState27 s) bad-all) ≡ 1)
      (λ s → ≡ℕ? (length (filter (decEqState27 s) bad-all)) 1))
    refl
