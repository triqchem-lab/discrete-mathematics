{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegTransInvClassify where
open import Data.Bool using (_∧_)
open import Data.Product using (_,_)
open import Data.Fin using () renaming (zero to fzero; suc to fsuc)
open import Relation.Nullary.Decidable.Core using (isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.State27 using (State27; decEqState27)
open import Sovereign.Logic.Relation27 using (Rel27; rel27-from-pred)
open import Sovereign.Logic.TransInv27 using (diffRel27; relDiff27)

e1 : State27
e1 = fsuc fzero , fzero , fzero

-- 只有 (原点, e1) 一个真格的关系。它不平移不变。
single : Rel27
single =
  rel27-from-pred (λ s t → isYes (decEqState27 s (fzero , fzero , fzero)) ∧ isYes (decEqState27 t e1))

-- 错误的断言：不带「平移不变」这个前提，声称每个关系都等于由自己原点那一行造出的关系。
-- 原点行是 {e1}，造出来的是「t − s = e1」的关系（27 个真格），与只有 1 个真格的 single 不等
-- → 内核整表计算必须报否。正确版本 trans-inv-classify 以「平移不变」为前提。
wrong-classify : diffRel27 (relDiff27 single) ≡ single
wrong-classify = refl
