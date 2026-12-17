{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegTrie4Split4+2 where

open import Data.Nat using (_+_; _*_; _^_)
open import Data.Fin using (combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; tritToFin3)
open import Sovereign.Logic.State27 using (st27-code)
open import Sovereign.Logic.Tryte729Split using (vec→fin; lin; st81-code; high4→st81)
open import Sovereign.Logic.TernaryTrie4 using (code₃; code₄; level₄; toState27)

-- 错误的断言：4+2 分解律里低 2 位的码被换了（后缀 (2,1) = 7 被写成 (2,2) = 8）：313 被写成 314。
-- Logic.TernaryTrie4.code-split-4+2：vec→fin 6 (p ++ r) = combine (vec→fin 4 p) (vec→fin 2 r)。
-- 内核必须报否，恰好一个 [UnequalTerms]。
wrong-split-4+2 : vec→fin 6 (T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ T₂ ∷ T₁ ∷ []) ≡ combine (vec→fin 4 (T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ [])) (vec→fin 2 (T₂ ∷ T₂ ∷ []))
wrong-split-4+2 = refl
