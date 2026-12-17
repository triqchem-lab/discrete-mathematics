{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegTryte729WrongSplit where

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

-- 错误的断言：242 的首是 (0 , 2,2,1)。真值是 (0 , 2,2,2)：242 = 9·26 + 8。
-- Logic.Tryte729Split.split729 用 stdlib 的 Fin 乘积双射（首 = k / 9，赞 = k % 9），
-- Logic.Tryte729Table.split-trite 对 729 个 Tryte 逐个证明「拆分就是按数字读」。
-- 内核必须报否，恰好一个 [UnequalTerms]。
wrong-split : split729 (trite→fin (T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ [])) ≡ ((fzero , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc fzero)) , (fsuc (fsuc fzero) , fsuc (fsuc fzero)))
wrong-split = refl
