{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegReflectionFixedCount where

open import Data.List using (length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.Reflection27 using (neg27-fixed-list)

-- 错误的断言：反射 neg27 有 3 个不动点（把「Frobenius 有 3 个不动点」错记到了反射上）。
-- 内核数出来是 1 → 必须报否。正确版本是 neg27-fixed-count : length neg27-fixed-list ≡ 1。
wrong-fixed-count : length neg27-fixed-list ≡ 3
wrong-fixed-count = refl
