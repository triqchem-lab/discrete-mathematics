{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegF27RepsIdxWrong where

open import Data.Fin using (#_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.F27Copies using (span-rep-param)
open import Sovereign.Logic.F27Reps using (repOf; repOf²; rep-index)

-- 错误的断言：第 0 个代表元的下标表查询结果是 1。
-- 真相：查到的是它自己的下标 0（F27Reps 的 reps-idx 对全部 144 个成立）→ 必须报否。
--       （下标表由 gen_reps.py 按 7 个分量的键生成；这条控制查的是「表与 reps 的次序对得上」。）
wrong-idx : rep-index (repOf (# 0)) (repOf² (# 0)) (span-rep-param (repOf (# 0)) (repOf² (# 0))) ≡ (# 1)
wrong-idx = refl
