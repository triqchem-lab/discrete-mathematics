{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegTrie4PrefixShared where

open import Data.Nat using (_+_; _*_; _^_)
open import Data.Fin using (combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; tritToFin3)
open import Sovereign.Logic.State27 using (st27-code)
open import Sovereign.Logic.Tryte729Split using (vec→fin; lin; st81-code; high4→st81)
open import Sovereign.Logic.TernaryTrie4 using (code₃; code₄; level₄; toState27)

-- 错误的断言：前缀 (0,1) 与 (1,0) 有公共叶子（接同一个后缀 (2,) 之后是同一个 3 位路径）。
-- Logic.TernaryTrie4.prefix-separate：公共叶子的两条路径前缀相同。(0,1,2) 是 5，(1,0,2) 是 11。
-- 内核必须报否，恰好一个 [UnequalTerms]。
wrong-shared-leaf : (T₀ ∷ T₁ ∷ []) ++ (T₂ ∷ []) ≡ (T₁ ∷ T₀ ∷ []) ++ (T₂ ∷ [])
wrong-shared-leaf = refl
