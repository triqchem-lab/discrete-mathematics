{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegTryte729WrongPair27 where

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

-- 错误的断言：combine (后 3 位的编码) (前 3 位的编码) = 整个 6 位的编码。
-- 真值里 combine 的第一个分量是前 3 位（权重 27）：对 1 来说是 combine 1 0 = 27，不是 1。
-- 内核必须报否，恰好一个 [UnequalTerms]。
wrong-pair27 : combine (st27-code (tail27 (T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₁ ∷ []))) (st27-code (head27 (T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₁ ∷ []))) ≡ trite→fin (T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₁ ∷ [])
wrong-pair27 = refl
