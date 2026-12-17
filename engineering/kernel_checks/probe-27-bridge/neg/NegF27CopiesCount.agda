{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegF27CopiesCount where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.F27Copies using (copies)

-- 错误的断言：自身就是代表元的无特征值矩阵有 143 个。
-- 内核数出来是 144 → 必须报否。正确版本是 F27Copies.copies-144。
wrong-copies : copies ≡ 143
wrong-copies = refl
