{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegF27RepsSepSelf where

open import Data.Bool using (Bool; true; not)
open import Data.Fin using (#_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.F27Copies using (in-span?)
open import Sovereign.Logic.F27Reps using (repOf; repOf²)

-- 错误的断言：分离矩阵的第 0 格（第 0 份对自己）也是 true。
-- 真相：每个代表元属于自己那一份（F27Reps 的 repOf-self），所以这一格是 false；
--       内核算出 in-span? 为 true，not … ≡ true 是 false ≡ true → 必须报否。
--       （说明两两分离那条事实不是空转：对角线上确实是 false，靠的是「下标不同」这个前提。）
wrong-sep-self : not (in-span? (repOf (# 0)) (repOf² (# 0)) (repOf (# 0))) ≡ true
wrong-sep-self = refl
