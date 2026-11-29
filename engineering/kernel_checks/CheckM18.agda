{-# OPTIONS --guardedness --rewriting --cubical -WnoUnsupportedIndexedMatch #-}
module CheckM18 where

open import Data.Nat using (ℕ; _*_)
open import Data.Product using (_×_; _,_)
open import Data.Fin using (Fin; zero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Algebra.LinearAlgebra.TensorRankCircuitGF3
  using (Cir; mulCount; eval; Computes; RankLERect; rankLE₃→rect
       ; bilinearize; bilinearize-square; gateTotal; schoolbook; schoolbook-computes
       ; schoolbook-mulCount; schoolbook-gateTotal)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (RankLE₃; mm)

-- 主签名逐字核对
b₃ : (I J K : ℕ) → Set
b₃ = bilinearize

bsq : (n : ℕ) → Set
bsq = bilinearize-square

rect : ∀ n r → RankLE₃ n r → RankLERect n n n r
rect = rankLE₃→rect

sentinel-count : mulCount (schoolbook (zero , zero)) ≡ 1
sentinel-count = schoolbook-mulCount

sentinel-total : gateTotal schoolbook ≡ 1
sentinel-total = schoolbook-gateTotal

inhabitant : Computes 1 1 1 schoolbook
inhabitant = schoolbook-computes
