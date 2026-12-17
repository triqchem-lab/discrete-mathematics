{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegBijCountTamper where

open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.F27Copies using (copies)
open import Sovereign.Logic.NrmCount27 using (nrmCount)
open import Sovereign.Logic.PlaneBij27 using (sumConst)

-- 错误的断言：规范坐标的个数是 808,703（少了一个）。
--   Logic.PlaneBij27.canon-count 数的是「表里每一份（copies = 144）各加一遍 nrmCount = 5,616」；
--   这个数不是 144 × 5,616 就说明计数写错。内核把 sumConst copies nrmCount 归约成 808,704——
--   内核必须报否，恰好一个 [UnequalTerms]。
wrong-count : sumConst copies nrmCount ≡ 808703
wrong-count = refl
