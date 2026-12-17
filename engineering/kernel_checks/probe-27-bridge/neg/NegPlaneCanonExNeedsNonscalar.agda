{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegPlaneCanonExNeedsNonscalar where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (T₀; T₁; T₂)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Logic.OrbitCount27 using (mk)
open import Sovereign.Logic.MatrixEnum27 using (firstNonZero)
open import Sovereign.Logic.PlaneCanon27 using (shrink; coords₈)

-- 错误的断言：纯量矩阵 N = 2·I 满足存在性 canon-ex 的前提「N − N₁₁·I ≠ 0」。
-- 真相：2·I − 2·I 是零矩阵，8 个坐标全是零，首个非零分量是 T₀。
--       内核把左边归约成 T₀，与 T₁ 不等，必须报否——恰好一个 [UnequalTerms]。
--       这说明 canon-ex 的前提真的排除了与 I 线性相关的 N（那种 N 张成不出平面）。
N₂ : Mat₃
N₂ = mk T₂ T₀ T₀ T₀ T₂ T₀ T₀ T₀ T₂

wrong-shrink-scalar : firstNonZero (coords₈ (shrink N₂)) ≡ T₁
wrong-shrink-scalar = refl
