{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegTryte729NoCarryOut where

open import Data.Nat using (suc; _+_; _*_)
open import Data.Bool using (Bool; true; false)
open import Data.Fin using (Fin; combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Logic.State27 using (st27-code)
open import Sovereign.Logic.Tryte729Split
  using (State9; State81; lin9; lin81; carry→ℕ; split729; join729; trite→fin; fin→trite;
         inc9; inc81; inc729; incTryte; head27; tail27; Tryte₆)

-- 错误的断言：首 = 80（全 2）加 1 的进位输出是 false。真值是 true：高 4 trit 满 81 要向 729 进位。
-- 内核必须报否，恰好一个 [UnequalTerms]。
no-carry-out : proj₁ (inc81 (fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero)))) ≡ false
no-carry-out = refl
