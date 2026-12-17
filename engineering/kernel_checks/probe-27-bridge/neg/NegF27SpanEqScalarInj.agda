{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegF27SpanEqScalarInj where

open import Data.List using (List)
open import Data.Product using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Fin using (Fin)
open import Sovereign.Base.Trit using (Trit)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (I₃)
open import Sovereign.Logic.F27Copies using (Trip3; all-trip; span-par)
open import Sovereign.Logic.F27SpanEq using (span-par-inj)

-- 错误的断言：以 I₃ 为生成元的那一份（N = N² = I₃）参数化也是单射。
-- 真相：span-par I₃ I₃ (x , y , z) = (x + y + z)·I₃，27 个参数只给出 3 个矩阵，
--       判据 span-distinct? I₃ I₃ 由内核算出 false → 必须报否。
wrong-scalar-inj : ∀ (s s′ : Trip3) → s ∈ all-trip → s′ ∈ all-trip →
                   (∀ (p q : Fin 3) → span-par I₃ I₃ s p q ≡ span-par I₃ I₃ s′ p q) →
                   s ≡ s′
wrong-scalar-inj s s′ s∈ s′∈ eq = span-par-inj I₃ I₃ refl s s′ s∈ s′∈ eq
