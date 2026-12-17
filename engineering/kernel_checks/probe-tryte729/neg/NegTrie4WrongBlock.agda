{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegTrie4WrongBlock where

open import Data.Nat using (_+_; _*_; _^_)
open import Data.Fin using (combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; tritToFin3)
open import Sovereign.Logic.State27 using (st27-code)
open import Sovereign.Logic.Tryte729Split using (vec→fin; lin; st81-code; high4→st81)
open import Sovereign.Logic.TernaryTrie4 using (code₃; code₄; level₄; toState27)

-- 错误的断言：长度 2 的前缀下面一块是 27 个叶子（权重写成 3^3），而不是 9 个（3^2）。
-- 对前缀 (1,0)、后缀 (2,1)：按 3^3 读是 3·27 + 7 = 88，按 3^2 读是 3·9 + 7 = 34（Logic.TernaryTrie4.lin-split）。
-- 内核必须报否，恰好一个 [UnequalTerms]。
wrong-block : lin 4 (T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ []) ≡ lin 2 (T₁ ∷ T₀ ∷ []) * 3 ^ 3 + lin 2 (T₂ ∷ T₁ ∷ [])
wrong-block = refl
