{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module ProbeCnt where
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; z≤n)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec)
open import Data.Product using (_×_; _,_)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (_≟ₜ_)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3
open RankLE using (ra)
L : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) 23
L = rankLE₃→idx 3 23 rank-laderman
x₀ : Pos 3
x₀ = fzero , fzero
P₀ : Fin 23 → Set
P₀ i = ra L i x₀ ≡ T₀
P₀? : (i : Fin 23) → Dec (P₀ i)
P₀? i = ra L i x₀ ≟ₜ T₀
probe : yesCnt P₀? ≡ zero
probe = refl
