{-# OPTIONS --guardedness --rewriting --cubical -WnoUnsupportedIndexedMatch #-}
module CheckM19 where

open import Data.Nat using (ℕ)
open import Data.Fin using (Fin)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Base.Trit using (Trit; T₁)
open import Sovereign.Algebra.LinearAlgebra.TensorRankSparseGF3
  using (WeightedRankLE₃; wmm; suppInd; supportSize₃; rankLE₃→weighted
       ; sentinel-support-1; sentinel-support-2; sentinel-mm-1)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (RankLE₃)

-- 主签名逐字核对
weighted : ∀ (n r : ℕ) → RankLE₃ n r → WeightedRankLE₃ n r (λ a b c → T₁)
weighted = rankLE₃→weighted

suppSize : ∀ (n : ℕ) → (Fin n → Fin n → Fin n → Trit) → ℕ
suppSize = supportSize₃

supp-ind : Trit → ℕ
supp-ind = suppInd

s1 : supportSize₃ 1 (λ _ _ _ → T₁) ≡ 1
s1 = sentinel-support-1

s2 : supportSize₃ 2 (λ _ _ _ → T₁) ≡ 8
s2 = sentinel-support-2

s3 : wmm 1 (λ _ _ _ → T₁) (Data.Fin.zero , Data.Fin.zero)
      (Data.Fin.zero , Data.Fin.zero) (Data.Fin.zero , Data.Fin.zero) ≡ T₁
s3 = sentinel-mm-1
