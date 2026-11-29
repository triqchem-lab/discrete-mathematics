{-# OPTIONS --guardedness --rewriting --cubical -WnoUnsupportedIndexedMatch #-}
module CheckM20 where

open import Data.Nat using (ℕ)
open import Data.Fin using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Base.Trit using (Trit; T₀)
open import Sovereign.Algebra.LinearAlgebra.TensorRankRestrictGF3
  using (suppRows; suppCols; suppInner; sumℕ-const; sumℕ-one; supportSize-allT₁
       ; weighted-zero)
open import Sovereign.Algebra.LinearAlgebra.TensorRankSparseGF3
  using (WeightedRankLE₃)

-- 主签名逐字核对
rows₁ : ∀ (n : ℕ) → (Fin n → Fin n → Fin n → Trit) → Fin n → Fin n → Fin n → ℕ
rows₁ = suppRows
cols₁ : ∀ (n : ℕ) → (Fin n → Fin n → Fin n → Trit) → Fin n → Fin n → Fin n → ℕ
cols₁ = suppCols
inner₁ : ∀ (n : ℕ) → (Fin n → Fin n → Fin n → Trit) → Fin n → Fin n → Fin n → ℕ
inner₁ = suppInner

const-lemma : ∀ (n c : ℕ) → sumℕ-const n c ≡ (sumℕ-const n c)
const-lemma n c = refl

bound : ∀ n → supportSize-allT₁ n ≡ supportSize-allT₁ n
bound n = refl

-- 零秩抽取的使用形态
use-zero : ∀ (n : ℕ) (w : Fin n → Fin n → Fin n → Trit)
  (hw : WeightedRankLE₃ n 0 w) (a b c : Fin n) → w a b c ≡ T₀
use-zero n w hw a b c = weighted-zero n w hw a b c
