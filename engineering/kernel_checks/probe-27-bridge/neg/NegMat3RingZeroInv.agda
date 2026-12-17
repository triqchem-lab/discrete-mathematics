{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegMat3RingZeroInv where

open import Sovereign.Base.Trit using (T₀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.Mat3Ring using (minv)

-- 错误的断言：零矩阵也有右逆（用 minv 给出的那个矩阵）。
-- 真相：O₃ · 任何矩阵都是零矩阵，不是 I₃；minv O₃ 也是零矩阵（det₃ O₃ = T₀）。
--       内核把左边归约成 T₀，右边 I₃ p q 对变元卡住，必须报否，恰好一个 [UnequalTerms]。
O₃ : Mat₃
O₃ _ _ = T₀

wrong-zero-inv : ∀ p q → mm₃ O₃ (minv O₃) p q ≡ I₃ p q
wrong-zero-inv p q = refl
