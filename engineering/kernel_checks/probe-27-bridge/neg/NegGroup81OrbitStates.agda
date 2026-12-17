{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegGroup81OrbitStates where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Algebra.GroupTheory.BurnsideMain using (numOrbitsOf)
open import Sovereign.Logic.Group81 using (G81; A81)

-- 错误的断言：27 个状态在转移群 G81 的作用下有 2 条轨道。
-- 内核数出来是 1 → 必须报否。正确版本是 Group81.numOrbits-of-states。
wrong-orbit-states : numOrbitsOf G81 A81 ≡ 2
wrong-orbit-states = refl
