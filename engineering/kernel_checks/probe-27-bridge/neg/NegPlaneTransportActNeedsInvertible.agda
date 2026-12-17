{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegPlaneTransportActNeedsInvertible where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (T₀; T₁)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.OrbitCount27 using (mk)
open import Sovereign.Logic.PlaneCanon27 using (lin₂; GoodPair; allInv→GoodPair)

-- 前提里为真的部分：span{I, R₀} 全可逆（R₀ = mk T₀ 0 1 0 1 1 1 1 0，字典序第一个 goodRep）
R₀ : Mat₃
R₀ = mk T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀

good : GoodPair I₃ R₀
good = allInv→GoodPair T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀ refl

-- 奇异矩阵
E₁₁ : Mat₃
E₁₁ = mk T₁ T₀ T₀ T₀ T₀ T₀ T₀ T₀ T₀

-- 错误的断言：去掉 GoodPair-act 的前提「det₃ X ≢ T₀」，以为左乘奇异矩阵也保持全可逆。
-- 真相：E₁₁·I = E₁₁ 是左乘之后平面的第一个生成元，它的行列式是 T₀。全可逆要求平面上只有零组合是奇异的，
--       而 (a , b) = (1 , 0) 不是零组合。内核把左边归约成 T₀，与 T₁ 不等，必须报否——恰好一个 [UnequalTerms]。
wrong-act-singular : det₃ (lin₂ T₁ T₀ (mm₃ E₁₁ I₃) (mm₃ E₁₁ R₀)) ≡ T₁
wrong-act-singular = refl
