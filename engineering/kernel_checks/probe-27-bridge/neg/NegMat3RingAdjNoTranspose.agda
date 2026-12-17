{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegMat3RingAdjNoTranspose where

open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Sovereign.Base.Trit using (Trit; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.Mat3Ring using (cof₃; adj₃; mm₃-adjʳ)

-- 错误的断言：伴随矩阵不转置（直接用余子式矩阵）也给出 det·I，拿正确的逆恒等式去顶。
-- 真相：adj₃ M 的 (i, j) 元是 cof₃ M j i；对变元 M，cof₃ M i j 与 cof₃ M j i 卡在变元上、不相等。
--       内核必须报否；用 mm₃-adjʳ 去证它，两侧的两个矩阵不同，应当恰好一个 [UnequalTerms]。
wrong-adj-no-transpose : ∀ M p q → mm₃ M (λ i j → cof₃ M i j) p q ≡ (det₃ M) ⊗ I₃ p q
wrong-adj-no-transpose M p q = mm₃-adjʳ M p q
