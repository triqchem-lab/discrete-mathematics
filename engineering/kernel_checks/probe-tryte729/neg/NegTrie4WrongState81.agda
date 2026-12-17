{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegTrie4WrongState81 where

open import Data.Nat using (_+_; _*_; _^_)
open import Data.Fin using (combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; tritToFin3)
open import Sovereign.Logic.State27 using (st27-code)
open import Sovereign.Logic.Tryte729Split using (vec→fin; lin; st81-code; high4→st81)
open import Sovereign.Logic.TernaryTrie4 using (code₃; code₄; level₄; toState27)

-- 错误的断言：State81 (1, (0,2,1)) 的编码等于叶子 (1,0,2,2) 的编码（34 被写成 35）。
-- Logic.TernaryTrie4.st81-code-trie：State81 的编码就是叶子的 Fin 81 编码。内核必须报否，恰好一个 [UnequalTerms]。
wrong-state81 : st81-code (high4→st81 (T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ [])) ≡ code₄ (T₁ ∷ T₀ ∷ T₂ ∷ T₂ ∷ [])
wrong-state81 = refl
