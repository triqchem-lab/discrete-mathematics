{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegF27SpanEqNoHyp where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Logic.F27Gen using (genN; genN²; genR; genR²; N-in-S-rep; N²-in-S-rep)
open import Sovereign.Logic.F27Span using (InSpan)
open import Sovereign.Logic.F27SpanEq using (InSpan-nest)

-- 错误的断言：去掉「N 无特征值」这个前提，仍有 S(N) ⊆ S(rep N)。
-- 真相：N 落在 S(rep N) 里这一条本身就对 10,092 个矩阵为假（Python 全枚举）→ 必须报否。
wrong-S⊆rep-no-hyp : ∀ a b c d e f g h i (M : Mat₃) →
                     InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M →
                     InSpan (genR a b c d e f g h i) (genR² a b c d e f g h i) M
wrong-S⊆rep-no-hyp a b c d e f g h i M m =
  InSpan-nest (genN a b c d e f g h i) (genN² a b c d e f g h i)
              (genR a b c d e f g h i) (genR² a b c d e f g h i)
              (N-in-S-rep a b c d e f g h i refl) (N²-in-S-rep a b c d e f g h i refl) M m
