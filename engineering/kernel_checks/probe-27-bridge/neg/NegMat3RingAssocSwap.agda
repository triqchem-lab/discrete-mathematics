{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegMat3RingAssocSwap where

open import Relation.Binary.PropositionalEquality using (_≡_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.Mat3Ring using (mm₃-assoc)

-- 错误的断言：(A·B)·C = B·(A·C)（把结合律中间的两个因子对调），拿结合律的证明去顶。
-- 真相：对变元 A B C，两边不是同一个矩阵（例如 A、B 是矩阵单位 E₀₁、E₁₂、C = I₃ 时，左边 (E₀₁·E₁₂)·I₃ = E₀₂，
--       右边 E₁₂·(E₀₁·I₃) = 0；M₃(F₃) 不交换）。
--       内核必须报否；用正确的 mm₃-assoc 去证它，两侧只差因子的位置，应当恰好一个 [UnequalTerms]。
wrong-assoc-swap : ∀ A B C p q → mm₃ (mm₃ A B) C p q ≡ mm₃ B (mm₃ A C) p q
wrong-assoc-swap A B C p q = mm₃-assoc A B C p q
