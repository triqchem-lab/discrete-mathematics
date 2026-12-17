{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegFieldWrongCode where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Vec using ([]; _∷_)
open import Sovereign.Base.Trit using (T₀; T₁; T₂)
open import Sovereign.Logic.Tryte729Split using (trite→fin)
open import Sovereign.Logic.TryteIsaField

-- 错误的断言：字 w0 第 1 个字段的编码是 101（真值是 100：数字串 010201）。
-- Logic.TryteIsaField.field-code₁：字段的编码就是它的数字串的 Fin 729 编码。内核必须报否，恰好一个 [UnequalTerms]。
w0 : Word₂₁
w0 = T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₀ ∷ T₁ ∷ []

wrong-code : field-code₁ w0 ≡ trite→fin (T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₁ ∷ T₁ ∷ [])
wrong-code = refl
