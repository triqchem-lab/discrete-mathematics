{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegFieldCtrlNotLast where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Vec using (Vec; []; _∷_)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Logic.TryteIsaField

-- 错误的断言：控制字段是字的头 3 位（而不是末 3 位），读出来与 ctrl 一样。
-- Logic.TryteIsaField.ctrl：控制字段是第 18–20 位。内核必须报否，恰好一个 [UnequalTerms]。
ctrl′ : Word₂₁ → Vec Trit 3
ctrl′ (a ∷ b ∷ c ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ []) = a ∷ b ∷ c ∷ []

w0 : Word₂₁
w0 = T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₀ ∷ T₁ ∷ []

wrong-ctrl : ctrl′ w0 ≡ ctrl w0
wrong-ctrl = refl
