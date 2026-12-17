{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegNrmCount5617 where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Logic.NrmCount27 using (nrmCount)

-- 错误的断言：归一化可逆矩阵的计数写成 5,617。
--            内核把 nrmCount（对 3⁹ 个矩阵逐项求和）归约成 5,616，与 5,617 不等，必须报否——恰好一个 [UnequalTerms]。
wrong-nrm-count : nrmCount ≡ 5617
wrong-nrm-count = refl
