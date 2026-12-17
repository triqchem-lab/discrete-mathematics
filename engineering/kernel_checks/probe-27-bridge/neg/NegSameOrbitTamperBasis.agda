{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegSameOrbitTamperBasis where

open import Data.Fin using () renaming (zero to fzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (T₀; T₁; _⊕_; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.F27Reps using (repOf; repOf²)
open import Sovereign.Logic.PlaneCanon27 using (lin₂)
open import Sovereign.Logic.PlaneOrbits27 using (x′-of; a-of; b-of; cube-c₀; cube-c₁; cube-c₂)
open import Sovereign.Logic.PlaneSameOrbit27 using (N₀-of; Z-of; α-of; β-of)

-- 错误的断言：基变换公式里 α 的 s、t 写反（篡改基）。Z 不动。
--   k = 0、y = z = 1 时 x′ = 0、a = 2、b = 2；s = 0、t = 1 时公式在 (0 , 0) 位给出 2，
--   而 s·I + t·N₀ 的 (0 , 0) 位是 1——内核必须报否，恰好一个 [UnequalTerms]。
R = repOf fzero

N₀ = N₀-of R (repOf² fzero) T₁ T₁

Z = Z-of R (repOf² fzero) (cube-c₀ fzero) (cube-c₁ fzero) (cube-c₂ fzero) T₁ T₁

x′ = x′-of T₁ T₁ (cube-c₁ fzero) (cube-c₂ fzero)

a = a-of T₁ (cube-c₀ fzero)

b = b-of T₁ T₁ (cube-c₂ fzero)

wrong-swapped-basis :
  lin₂ (α-of T₁ T₀ a b x′ T₁) (β-of T₀ T₁ a b x′ T₁) Z (mm₃ Z R) fzero fzero ≡
  lin₂ T₀ T₁ I₃ N₀ fzero fzero
wrong-swapped-basis = refl
