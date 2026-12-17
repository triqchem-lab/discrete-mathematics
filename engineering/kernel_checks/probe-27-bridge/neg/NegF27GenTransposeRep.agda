{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegF27GenTransposeRep where

open import Data.Bool using (true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (_→?_)
open import Sovereign.Base.Trit using (Trit)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (tr₃)
open import Sovereign.Logic.OrbitCount27 using (noEig)
open import Sovereign.Logic.Relation27 using (decBoolEq; isYes-holds)
open import Sovereign.Logic.F27Copies using (in-span?; decAllTrit⁹)
open import Sovereign.Logic.F27Gen using (genN; genR; genR²)

-- 错误的断言：对全部无特征值的 N，N 的转置也落在 S(rep N) 里。
-- 真相：对 3,264 个无特征值的矩阵这是假的（Python 全枚举）→ 必须报否。
wrong-transpose-in-rep : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
                         in-span? (genR a b c d e f g h i) (genR² a b c d e f g h i)
                                  (tr₃ (genN a b c d e f g h i)) ≡ true
wrong-transpose-in-rep =
  isYes-holds
    (decAllTrit⁹
      (λ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
         in-span? (genR a b c d e f g h i) (genR² a b c d e f g h i)
                  (tr₃ (genN a b c d e f g h i)) ≡ true)
      (λ a b c d e f g h i →
         decBoolEq (noEig a b c d e f g h i) true →?
         decBoolEq (in-span? (genR a b c d e f g h i) (genR² a b c d e f g h i)
                             (tr₃ (genN a b c d e f g h i))) true))
    refl
