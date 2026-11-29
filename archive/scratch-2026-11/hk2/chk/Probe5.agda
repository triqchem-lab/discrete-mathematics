{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module Probe5 where
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.LinearAlgebra.TensorRankHK2GF3

x1 x2 : Fin 2
x1 = fsuc fzero
x2 = fzero

-- N1: WR lam₃ 的和结构归约成嵌套式
n1 : ∀ u v y → WR (lam₃ u v) u v y ≡
     ((R u v fzero y ix₂) ⊕ T₀) ⊕
     ((((u ix₂) ⊗ (R u v x1 y ix₂)) ⊕ (((v ix₂) ⊗ (R u v x1 y ix₃)) ⊕ T₀)) ⊕ T₀)
n1 u v y = refl

n2 : ∀ u v y → WR (lam₄ u v) u v y ≡
     ((R u v fzero y ix₃) ⊕ T₀) ⊕
     ((((u ix₃) ⊗ (R u v x1 y ix₂)) ⊕ (((v ix₃) ⊗ (R u v x1 y ix₃)) ⊕ T₀)) ⊕ T₀)
n2 u v y = refl

n3 : ∀ u v y → WR lam₁ u v y ≡ (R u v x1 y ix₂) ⊕ T₀
n3 u v y = refl

n4 : ∀ u v y → WR lam₂ u v y ≡ (R u v x1 y ix₃) ⊕ T₀
n4 u v y = refl

-- R 在各点的值
r00 : ∀ u v → R u v fzero fzero ix₂ ≡ T₂
r00 u v = refl
r01 : ∀ u v → R u v fzero (fsuc fzero) ix₂ ≡ T₀
r01 u v = refl
r02 : ∀ u v → R u v fzero (fsuc (fsuc fzero)) ix₂ ≡ (negate (u ix₂)) ⊕ T₀
r02 u v = refl
r03 : ∀ u v → R u v fzero (fsuc (fsuc (fsuc fzero))) ix₂ ≡ (negate (v ix₂)) ⊕ T₀
r03 u v = refl
r13 : ∀ u v → R u v fzero (fsuc (fsuc (fsuc fzero))) ix₃ ≡ negate (v ix₃)
r13 u v = refl
r11 : ∀ u v → WR lam₄ u v (fsuc (fsuc fzero)) ≡
      ((negate (v ix₃) ⊕ T₀) ⊕ T₀) ⊕ ((((u ix₃) ⊗ T₁) ⊕ (((v ix₃) ⊗ T₀) ⊕ T₀)) ⊕ T₀)
r11 u v = refl
