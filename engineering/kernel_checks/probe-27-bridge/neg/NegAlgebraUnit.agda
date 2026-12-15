{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegAlgebraUnit where
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.Relation27 using (rel27-compose; rel27-id; rel27-zero)

-- 错误的律：把恒等关系说成复合的零元（id ∘ id 是恒等表，不是零表）。
wrong-zero : rel27-compose rel27-id rel27-id ≡ rel27-zero
wrong-zero = refl
