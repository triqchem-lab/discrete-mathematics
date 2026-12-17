{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegTrie4WrongCode3 where

open import Data.Nat using (_+_; _*_; _^_)
open import Data.Fin using (combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; tritToFin3)
open import Sovereign.Logic.State27 using (st27-code)
open import Sovereign.Logic.Tryte729Split using (vec→fin; lin; st81-code; high4→st81)
open import Sovereign.Logic.TernaryTrie4 using (code₃; code₄; level₄; toState27)

-- 错误的断言：第 3 层的路径 (1,0,2) 与 (1,1,0) 编码相同（11 与 12）。
-- Logic.TernaryTrie4.path-code-injective 说等长路径码相同就是同一条路径。内核必须报否，恰好一个 [UnequalTerms]。
wrong-code₃ : code₃ (T₁ ∷ T₀ ∷ T₂ ∷ []) ≡ code₃ (T₁ ∷ T₁ ∷ T₀ ∷ [])
wrong-code₃ = refl
