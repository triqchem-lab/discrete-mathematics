{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegFrobInvSingle where

open import Data.Bool using (Bool)
open import Data.Product using (_,_)
open import Data.Fin using () renaming (zero to fzero; suc to fsuc)
open import Relation.Nullary.Decidable.Core using (isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.State27 using (State27; decEqState27)
open import Sovereign.Logic.Transition27 using (frob27)

-- 差集 D = {(0,1,0)}：只有一个点。
D : State27 → Bool
D d = isYes (decEqState27 d (fzero , fsuc fzero , fzero))

-- 错误的断言：D frob 不变。frob27 (010) = 210 ≠ 010，
-- 所以 D (frob27 010) = false ≠ true = D 010 → 内核计算必须报否。
-- frobInv-diff← 的结论（差集 frob 不变）以 FrobInv27 (diffRel27 D) 为前提，对这样的 D 不成立。
wrong-frob-const : D (frob27 (fzero , fsuc fzero , fzero)) ≡ D (fzero , fsuc fzero , fzero)
wrong-frob-const = refl
