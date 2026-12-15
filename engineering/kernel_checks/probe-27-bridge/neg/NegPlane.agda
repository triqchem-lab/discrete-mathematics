{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegPlane where
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.MatrixEnum27 using (planeRepCount)
wrong-plane : planeRepCount ≡ 575
wrong-plane = refl
