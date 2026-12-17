{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegTrie4WrongLevel4 where

open import Data.Nat using (_+_; _*_; _^_)
open import Data.Fin using (combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; tritToFin3)
open import Sovereign.Logic.State27 using (st27-code)
open import Sovereign.Logic.Tryte729Split using (vec→fin; lin; st81-code; high4→st81)
open import Sovereign.Logic.TernaryTrie4 using (code₃; code₄; level₄; toState27)

-- 错误的断言：第 4 层展开时家的数字被换了——(1,0,2) 接 2 的编码，被写成 (1,0,2) 接 1 的（34，而真是 35）。
-- Logic.TernaryTrie4.level₄：前三层的 State27 编码 × 3 + 家。内核必须报否，恰好一个 [UnequalTerms]。
wrong-level₄ : vec→fin 4 (T₁ ∷ T₀ ∷ T₂ ∷ T₂ ∷ []) ≡ combine (st27-code (toState27 (T₁ ∷ T₀ ∷ T₂ ∷ []))) (tritToFin3 T₁)
wrong-level₄ = refl
