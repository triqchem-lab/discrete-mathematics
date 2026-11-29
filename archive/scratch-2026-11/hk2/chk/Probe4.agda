{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module Probe4 where
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankHK2GF3

-- R 在闭点处的值
p1 : ∀ (u v : Fin 4 → Trit) → R u v (fsuc fzero) fzero (fsuc (fsuc fzero)) ≡ T₀
p1 u v = refl

p2 : ∀ (u v : Fin 4 → Trit) → R u v fzero fzero (fsuc (fsuc fzero)) ≡ T₂
p2 u v = refl

-- Fin 1 上的和会归约吗
p3 : ∀ (g : Fin 1 → Trit) → sumFin g ≡ (g fzero ⊕ T₀)
p3 g = refl

-- lam₃ 在 Fin 1 的指标上
p4 : ∀ (u v : Fin 4 → Trit) (i : Fin 1) → W (ResSpan.u) → Set
p4 = ?
