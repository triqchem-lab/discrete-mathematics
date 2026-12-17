{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegOrbit11Twice where
open import Data.Bool using (Bool; true; if_then_else_)
open import Data.List using (List; []; _∷_; allFin)
open import Data.Vec using (Vec; lookup; tabulate)
open import Data.Fin using (Fin; zero) renaming (suc to fsuc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product using (_,_)
open import Data.Empty using (⊥)
open import Relation.Nullary using (Dec)
open import Relation.Nullary.Decidable.Core using (isYes; _→?_)
open import Data.List.Relation.Unary.Any using (Any; any?)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.State27 using (State27; decEqState27)
open import Sovereign.Logic.Transition27 using (f0)
open import Sovereign.Logic.Relation27 using (decBoolEq; isYes-holds)
open import Sovereign.Logic.Orbit11 using (Orbit11; cells; firstOr; decAllState27; decAllFin11)

o1 : Fin 11
o1 = fsuc zero

-- 错表：把下标 1 的不动点 (1,0,0) 换成 (0,0,0)。原点于是落在下标 0 和下标 1 两个格子里。
bad-cells : Vec (List State27) 11
bad-cells =
  tabulate (λ i → if isYes (i ≟ o1) then ((f0 , f0 , f0) ∷ []) else lookup cells i)

bad-members : Fin 11 → List State27
bad-members o = lookup bad-cells o

bad-inMembers : State27 → Fin 11 → Bool
bad-inMembers s o = isYes (any? (decEqState27 s) (bad-members o))

bad-classify27 : State27 → Fin 11
bad-classify27 s = firstOr (bad-inMembers s) zero (allFin 11)

-- 错误的全称命题：声称含 s 的轨道仍然唯一。
-- 取 s = 原点、o = 下标 1：它在格子里，但 bad-classify27 先取到下标 0，1 ≢ 0 → 必须报否。
wrong-unique : ∀ s o → bad-inMembers s o ≡ true → o ≡ bad-classify27 s
wrong-unique =
  isYes-holds
    (decAllState27
      (λ s → ∀ o → bad-inMembers s o ≡ true → o ≡ bad-classify27 s)
      (λ s →
        decAllFin11
          (λ o → bad-inMembers s o ≡ true → o ≡ bad-classify27 s)
          (λ o → decBoolEq (bad-inMembers s o) true →? o ≟ bad-classify27 s)))
    refl
