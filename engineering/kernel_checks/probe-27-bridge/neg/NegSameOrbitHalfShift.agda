{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegSameOrbitHalfShift where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (T₀; T₁; T₂)
open import Sovereign.Logic.OrbitCount27 using (noEig)

-- 错误的断言：对角线整体平移只做前两位（漏掉 (2 , 2) 位）。
--   M = (0 , 0 , 1 , 0 , 1 , 1 , 1 , 1 , 0)（表里 0 号代表元）无特征值；半平移后有特征值。
--   两边分别是 true 与 false——内核必须报否，恰好一个 [UnequalTerms]。
wrong-half-shift : noEig T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀ ≡ noEig T₁ T₀ T₁ T₁ T₂ T₁ T₁ T₁ T₀
wrong-half-shift = refl
