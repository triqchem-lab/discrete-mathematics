{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegF27ScalarNoEig where

open import Data.Bool using (true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.List using (all)
open import Sovereign.Algebra.LinearAlgebra.Matrix3F27GF3 using (N₃; N²₃)
open import Sovereign.Logic.F27Copies using (all-trip; span-par; no-eigᵐ)

-- 错误的断言：库里那一份 F27 的 27 个成员（含 3 个纯量元）全部无 F₃ 特征值。
-- 纯量元 x·I 以 x 为特征值 → 必须报否。正确版本是 F27Copies.F27-nonscalar-noEig（只对 24 个非纯量元）。
wrong-scalar-no-eig : all (λ s → no-eigᵐ (span-par N₃ N²₃ s)) all-trip ≡ true
wrong-scalar-no-eig = refl
