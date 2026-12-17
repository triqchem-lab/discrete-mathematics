{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegF27TransposeInCopy where

open import Data.Bool using (true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (tr₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3F27GF3 using (N₃; N²₃)
open import Sovereign.Logic.F27Copies using (in-span?)

-- 错误的断言：N₃ 的转置属于 N₃ 生成的那一份 F27。
-- 转置无特征值、但生成的是另一份 → 必须报否。
wrong-transpose-in-copy : in-span? N₃ N²₃ (tr₃ N₃) ≡ true
wrong-transpose-in-copy = refl
