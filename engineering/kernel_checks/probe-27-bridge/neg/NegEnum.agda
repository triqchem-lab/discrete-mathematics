{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegEnum where
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.MatrixEnum27 using (invCount)
wrong-inv : invCount ≡ 11233
wrong-inv = refl
