{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegTryte729WrongDecode where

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

-- 错误的断言：编码再解码，100 回来是 (0,1,0,2,0,2)。真值是原来的 (0,1,0,2,0,1)。
-- 内核必须报否，恰好一个 [UnequalTerms]。
wrong-decode : fin→trite (trite→fin (T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ [])) ≡ T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₂ ∷ []
wrong-decode = refl
