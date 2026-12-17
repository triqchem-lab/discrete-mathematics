{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegFieldWrongBoundary where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Vec using ([]; _∷_)
open import Sovereign.Base.Trit using (T₀; T₁; T₂)
open import Sovereign.Logic.Tryte729Split using (Tryte₆)
open import Sovereign.Logic.TryteIsaField

-- 错误的断言：第 2 个字段从第 5 位开始读（边界左移一位），读出来与 tryte₂ 一样。
-- Logic.TryteIsaField.tryte₂：第 2 个字段是第 6–11 位。内核必须报否，恰好一个 [UnequalTerms]。
tryte₂′ : Word₂₁ → Tryte₆
tryte₂′ (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ []) = g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ []

w0 : Word₂₁
w0 = T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₀ ∷ T₁ ∷ []

wrong-boundary : tryte₂′ w0 ≡ tryte₂ w0
wrong-boundary = refl
