{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegTryte729CarryWeight81 where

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

-- 错误的断言：首加 1 时「新读数 + 9·进位 = 原读数 + 1」。对首 = 80：左边 0 + 9 = 9，右边 81。
-- 进位输出要按满 81 算（Logic.Tryte729Table.inc81-toℕ）。内核必须报否，恰好一个 [UnequalTerms]。
wrong-carry-weight-81 : lin81 (proj₂ (inc81 (fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))))) + 9 * carry→ℕ (proj₁ (inc81 (fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))))) ≡ suc (lin81 (fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))))
wrong-carry-weight-81 = refl
