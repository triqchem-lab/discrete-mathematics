{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegTryte729WrongBoundary where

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

-- 错误的断言：81 的首是 (0 , 1,0,0)，即把首当成 3 位、方位的权重当成 27。
-- 真值是 (1 , 0,0,0)：4+2 拆分里首是 4 位，方位的权重是 81。
-- 内核必须报否，恰好一个 [UnequalTerms]。
wrong-boundary : split729 (trite→fin (T₁ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ [])) ≡ ((fzero , (fsuc fzero , fzero , fzero)) , (fzero , fzero))
wrong-boundary = refl
