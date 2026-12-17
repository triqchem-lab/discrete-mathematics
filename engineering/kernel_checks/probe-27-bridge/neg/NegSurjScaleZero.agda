{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegSurjScaleZero where

open import Data.Bool using (Bool; true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Logic.OrbitCount27 using (mk)
open import Sovereign.Logic.PlaneOrbits27 using (nrm?)
open import Sovereign.Logic.PlaneSurj27

Y₀ : Mat₃
Y₀ = mk T₂ T₀ T₀ T₀ T₁ T₀ T₀ T₀ T₁

-- 错误的断言：整体数乘的数取 T₀（去掉「c ≠ 0」这个前提），得到的零矩阵也说成归一化。
--   零矩阵 9 个坐标都是 T₀，首个非零分量是 T₀，nrm? 被内核算成 false——内核必须报否，恰好一个 [UnequalTerms]。
wrong-scale-by-zero : nrm? (λ φ ψ → T₀ ⊗ (Y₀ φ ψ)) ≡ true
wrong-scale-by-zero = refl
