{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegF27GenNoHyp where

open import Data.Bool using (true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit)
open import Sovereign.Logic.Relation27 using (decBoolEq; isYes-holds)
open import Sovereign.Logic.F27Copies using (in-span?; decAllTrit⁹)
open import Sovereign.Logic.F27Gen using (genN; genN²; genR; genR²)

-- 错误的断言：去掉「N 无特征值」这个前提，N 仍落在 S(rep N) 里。
-- 真相：对 10,092 个有特征值的矩阵这是假的（Python 全枚举 19,683 个）→ 必须报否。
wrong-no-hyp : ∀ a b c d e f g h i →
               in-span? (genR a b c d e f g h i) (genR² a b c d e f g h i) (genN a b c d e f g h i) ≡ true
wrong-no-hyp =
  isYes-holds
    (decAllTrit⁹
      (λ a b c d e f g h i →
         in-span? (genR a b c d e f g h i) (genR² a b c d e f g h i) (genN a b c d e f g h i) ≡ true)
      (λ a b c d e f g h i →
         decBoolEq (in-span? (genR a b c d e f g h i) (genR² a b c d e f g h i) (genN a b c d e f g h i)) true))
    refl
