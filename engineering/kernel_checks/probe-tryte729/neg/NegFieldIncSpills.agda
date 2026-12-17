{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegFieldIncSpills where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Vec using ([]; _∷_)
open import Sovereign.Base.Trit using (T₀; T₁; T₂)
open import Sovereign.Logic.Tryte729Split using (incTryte)
open import Sovereign.Logic.TryteIsaField

-- 错误的断言：给第 1 个字段加 1，第 2 个字段也跟着加了 1（进位越过了字段边界）。
-- Logic.TryteIsaField.fields-inc₁：只有第 1 个字段变。内核必须报否，恰好一个 [UnequalTerms]。
w0 : Word₂₁
w0 = T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₀ ∷ T₁ ∷ []

wrong-spill : tryte₂ (inc₁ w0) ≡ incTryte (T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ [])
wrong-spill = refl
