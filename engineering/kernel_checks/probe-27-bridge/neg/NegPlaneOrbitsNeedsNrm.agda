{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegPlaneOrbitsNeedsNrm where

open import Data.Bool using (true)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Sovereign.Base.Trit using (T₀; T₁; T₂; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃; det₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.F27Copies using (span-distinct?)
open import Sovereign.Logic.OrbitCount27 using (mk)
open import Sovereign.Logic.PlaneCanon27 using (SamePlane)
open import Sovereign.Logic.PlaneOrbits27 using (nrm?; samePlane-act-scale)

-- 前提里为真的部分：r = R₀ = mk T₀ 0 1 0 1 1 1 1 0，Y = R₀ 归一化，Y′ = 2·R₀ 可逆；
--   Y′ 是 Y 整体乘 2（2 ≠ 0），所以 Y 与 Y′ 左乘给出同一个平面
R₀ : Mat₃
R₀ = mk T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀

R₀² : Mat₃
R₀² = mm₃ R₀ R₀

dist : span-distinct? R₀ R₀² ≡ true
dist = refl

Y′ : Mat₃
Y′ p q = T₂ ⊗ (R₀ p q)

det-Y′ : det₃ Y′ ≢ T₀
det-Y′ = λ ()

nrm-Y : nrm? R₀ ≡ true
nrm-Y = refl

same-plane : SamePlane (mm₃ R₀ I₃) (mm₃ R₀ R₀) (mm₃ Y′ I₃) (mm₃ Y′ R₀)
same-plane = samePlane-act-scale T₂ R₀ R₀ (λ ())

-- 错误的断言：去掉 nrm-orbit-inj 的前提「Y′ 归一化」。Y′ = 2·R₀ 的首个非零分量是 2，
--            其它前提都成立，结论却是 R₀ = 2·R₀：(0 , 2) 位上左边是 T₁、右边是 T₂。
--       内核必须报否——恰好一个 [UnequalTerms]。
wrong-nrm-dropped : R₀ fzero (fsuc (fsuc fzero)) ≡ T₂ ⊗ (R₀ fzero (fsuc (fsuc fzero)))
wrong-nrm-dropped = refl
