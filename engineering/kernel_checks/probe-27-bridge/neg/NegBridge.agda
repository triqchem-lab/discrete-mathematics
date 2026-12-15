{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegBridge where
open import Data.Nat using (_*_; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.MatrixEnum27 using (invCount; planeRepCount)
wrong-bridge : invCount * planeRepCount ≡ 7 * 808704
wrong-bridge = refl
