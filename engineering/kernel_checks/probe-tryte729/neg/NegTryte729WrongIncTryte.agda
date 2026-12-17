{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegTryte729WrongIncTryte where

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

-- 错误的断言：incTryte 给 100 的结果是 (0,1,0,2,1,1)（在倒数第二位上加 1）。真值是 (0,1,0,2,0,2)：加在最后一位。
-- 内核必须报否，恰好一个 [UnequalTerms]。
wrong-incTryte : incTryte (T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ []) ≡ T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ T₁ ∷ []
wrong-incTryte = refl
