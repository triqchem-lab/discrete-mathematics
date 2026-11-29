{-# OPTIONS --rewriting --guardedness --cubical #-}
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (B₅)
e0000 : (B₅ fzero fzero fzero) ≡ T₀
e0000 = refl
e0001 : (B₅ fzero fzero fzero) ≡ T₁
e0001 = refl
e0002 : (B₅ fzero fzero fzero) ≡ T₂
e0002 = refl
e0010 : (B₅ fzero fzero (fsuc fzero)) ≡ T₀
e0010 = refl
e0011 : (B₅ fzero fzero (fsuc fzero)) ≡ T₁
e0011 = refl
e0012 : (B₅ fzero fzero (fsuc fzero)) ≡ T₂
e0012 = refl
e0020 : (B₅ fzero fzero (fsuc (fsuc fzero))) ≡ T₀
e0020 = refl
e0021 : (B₅ fzero fzero (fsuc (fsuc fzero))) ≡ T₁
e0021 = refl
e0022 : (B₅ fzero fzero (fsuc (fsuc fzero))) ≡ T₂
e0022 = refl
e0100 : (B₅ fzero (fsuc fzero) fzero) ≡ T₀
e0100 = refl
e0101 : (B₅ fzero (fsuc fzero) fzero) ≡ T₁
e0101 = refl
e0102 : (B₅ fzero (fsuc fzero) fzero) ≡ T₂
e0102 = refl
e0110 : (B₅ fzero (fsuc fzero) (fsuc fzero)) ≡ T₀
e0110 = refl
e0111 : (B₅ fzero (fsuc fzero) (fsuc fzero)) ≡ T₁
e0111 = refl
e0112 : (B₅ fzero (fsuc fzero) (fsuc fzero)) ≡ T₂
e0112 = refl
e0120 : (B₅ fzero (fsuc fzero) (fsuc (fsuc fzero))) ≡ T₀
e0120 = refl
e0121 : (B₅ fzero (fsuc fzero) (fsuc (fsuc fzero))) ≡ T₁
e0121 = refl
e0122 : (B₅ fzero (fsuc fzero) (fsuc (fsuc fzero))) ≡ T₂
e0122 = refl
e0200 : (B₅ fzero (fsuc (fsuc fzero)) fzero) ≡ T₀
e0200 = refl
e0201 : (B₅ fzero (fsuc (fsuc fzero)) fzero) ≡ T₁
e0201 = refl
e0202 : (B₅ fzero (fsuc (fsuc fzero)) fzero) ≡ T₂
e0202 = refl
e0210 : (B₅ fzero (fsuc (fsuc fzero)) (fsuc fzero)) ≡ T₀
e0210 = refl
e0211 : (B₅ fzero (fsuc (fsuc fzero)) (fsuc fzero)) ≡ T₁
e0211 = refl
e0212 : (B₅ fzero (fsuc (fsuc fzero)) (fsuc fzero)) ≡ T₂
e0212 = refl
e0220 : (B₅ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ≡ T₀
e0220 = refl
e0221 : (B₅ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ≡ T₁
e0221 = refl
e0222 : (B₅ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ≡ T₂
e0222 = refl
e1000 : (B₅ (fsuc fzero) fzero fzero) ≡ T₀
e1000 = refl
e1001 : (B₅ (fsuc fzero) fzero fzero) ≡ T₁
e1001 = refl
e1002 : (B₅ (fsuc fzero) fzero fzero) ≡ T₂
e1002 = refl
e1010 : (B₅ (fsuc fzero) fzero (fsuc fzero)) ≡ T₀
e1010 = refl
e1011 : (B₅ (fsuc fzero) fzero (fsuc fzero)) ≡ T₁
e1011 = refl
e1012 : (B₅ (fsuc fzero) fzero (fsuc fzero)) ≡ T₂
e1012 = refl
e1020 : (B₅ (fsuc fzero) fzero (fsuc (fsuc fzero))) ≡ T₀
e1020 = refl
e1021 : (B₅ (fsuc fzero) fzero (fsuc (fsuc fzero))) ≡ T₁
e1021 = refl
e1022 : (B₅ (fsuc fzero) fzero (fsuc (fsuc fzero))) ≡ T₂
e1022 = refl
e1100 : (B₅ (fsuc fzero) (fsuc fzero) fzero) ≡ T₀
e1100 = refl
e1101 : (B₅ (fsuc fzero) (fsuc fzero) fzero) ≡ T₁
e1101 = refl
e1102 : (B₅ (fsuc fzero) (fsuc fzero) fzero) ≡ T₂
e1102 = refl
e1110 : (B₅ (fsuc fzero) (fsuc fzero) (fsuc fzero)) ≡ T₀
e1110 = refl
e1111 : (B₅ (fsuc fzero) (fsuc fzero) (fsuc fzero)) ≡ T₁
e1111 = refl
e1112 : (B₅ (fsuc fzero) (fsuc fzero) (fsuc fzero)) ≡ T₂
e1112 = refl
e1120 : (B₅ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero))) ≡ T₀
e1120 = refl
e1121 : (B₅ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero))) ≡ T₁
e1121 = refl
e1122 : (B₅ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero))) ≡ T₂
e1122 = refl
e1200 : (B₅ (fsuc fzero) (fsuc (fsuc fzero)) fzero) ≡ T₀
e1200 = refl
e1201 : (B₅ (fsuc fzero) (fsuc (fsuc fzero)) fzero) ≡ T₁
e1201 = refl
e1202 : (B₅ (fsuc fzero) (fsuc (fsuc fzero)) fzero) ≡ T₂
e1202 = refl
e1210 : (B₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero)) ≡ T₀
e1210 = refl
e1211 : (B₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero)) ≡ T₁
e1211 = refl
e1212 : (B₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero)) ≡ T₂
e1212 = refl
e1220 : (B₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ≡ T₀
e1220 = refl
e1221 : (B₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ≡ T₁
e1221 = refl
e1222 : (B₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ≡ T₂
e1222 = refl
