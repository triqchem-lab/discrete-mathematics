{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegGroup81OrbitCells where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Algebra.GroupTheory.BurnsideMain using (numOrbitsOf)
open import Sovereign.Logic.Group81 using (G81; A81²)

-- 错误的断言：729 个格子在 G81 的对角作用下有 10 条轨道（少数了一条）。
-- 内核数出来是 11 → 必须报否。正确版本是 Group81.numOrbits-of-cells。
wrong-orbit-cells : numOrbitsOf G81 A81² ≡ 10
wrong-orbit-cells = refl
