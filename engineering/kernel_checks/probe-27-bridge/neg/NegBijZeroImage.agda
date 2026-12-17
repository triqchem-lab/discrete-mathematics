{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegBijZeroImage where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (det₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.PlaneBij27

-- 错误的断言：零矩阵左乘 I 的行列式是 1。
--   Logic.PlaneBij27.Canon 要求 Y 可逆（det₃ Y ≢ T₀），像才是全可逆平面；去掉这个条件，零矩阵落在每个平面里。
--   内核算出 det₃ (0·I) = T₀——内核必须报否，恰好一个 [UnequalTerms]。
wrong-zero-image : det₃ (mm₃ (λ p q → T₀) I₃) ≡ T₁
wrong-zero-image = refl
