{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegBijSumConst where

open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.PlaneBij27 using (sumConst)

-- 错误的断言：144 个位置各数 2 遍的和是 289（多算了一个）。
--   Logic.PlaneBij27.canon-count 的计数是对 144 个 k 各加一遍 nrmCount；求和写错就不再是 144 × nrmCount。
--   内核算出 288——内核必须报否，恰好一个 [UnequalTerms]。
wrong-sum : sumConst 144 2 ≡ 289
wrong-sum = refl
