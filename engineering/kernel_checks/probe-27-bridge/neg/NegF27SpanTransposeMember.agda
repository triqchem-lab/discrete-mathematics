{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegF27SpanTransposeMember where

open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (T₀; T₁)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (tr₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3F27GF3 using (N₃; N²₃)
open import Sovereign.Logic.F27Span using (InSpan; F27-coef)

-- 错误的断言（命题层）：N₃ 的转置是 M40 那一份的成员，见证取参数 (0, 1, 0)。
-- 真相是 F27Span.tr₃-N₃∉：InSpan N₃ N²₃ (tr₃ N₃) → ⊥。
-- 位置 (0, 1) 上转置是 N₃ (1, 0) = T₁，见证是 N₃ (0, 1) = T₀ → 必须报否。
wrong-transpose-member : InSpan N₃ N²₃ (tr₃ N₃)
wrong-transpose-member = F27-coef T₀ T₁ T₀ , λ (i , j) → refl
