{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegAlgebraAbsorb where
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.Relation27 using (rel27-union; rel27-intersect; rel27-zero; rel27-full)

-- 错误的律：把吸收律 R ∪ (R ∩ S) ≡ R 写成 R ∪ (R ∩ S) ≡ S（取 R = 满、S = 零即反例：
-- 左边是满表，右边是零表）。
wrong-absorb : rel27-union rel27-full (rel27-intersect rel27-full rel27-zero) ≡ rel27-zero
wrong-absorb = refl
