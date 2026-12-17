{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegSubShift where
open import Data.Product using (_,_)
open import Data.Fin using () renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.State27 using (State27)
open import Sovereign.Logic.TransInv27 using (add27; neg27; origin27)

e1 : State27
e1 = fsuc fzero , fzero , fzero

-- 错误的断言：把 sub27-shift「(t + u) − (s + u) ≡ t − s」的右边写成 t + u。
-- 取 t = 0、s = u = e1：左边是 e1 − 2·e1 = −e1 = (2,0,0)，右边是 e1 = (1,0,0) → 内核计算必须报否。
wrong-shift : add27 (add27 origin27 e1) (neg27 (add27 e1 e1)) ≡ add27 origin27 e1
wrong-shift = refl
