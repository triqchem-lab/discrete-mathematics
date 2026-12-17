{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegF27ScalarDistinct where

open import Data.Bool using (true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (I₃)
open import Sovereign.Logic.F27Copies using (span-distinct?)

-- 错误的断言：以 I₃ 为生成元时，27 个参数给出的成员两两不同。
-- 实际只有 3 个不同的矩阵（x·I）→ 必须报否。两两不同确实需要「生成元没有特征值」。
wrong-scalar-distinct : span-distinct? I₃ I₃ ≡ true
wrong-scalar-distinct = refl
