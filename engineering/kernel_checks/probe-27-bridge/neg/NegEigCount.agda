{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegEigCount where
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.PlaneEig27 using (eigRepCount)
-- 错误数值：第二个枚举计数不是 575
wrong-eig-count : eigRepCount ≡ 575
wrong-eig-count = refl
