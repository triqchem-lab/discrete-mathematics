{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegPlaneCanonGoodSingular where

open import Data.Bool using (true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (T₀; T₁)
open import Sovereign.Logic.MatrixEnum27 using (allInv-IN)

-- 错误的断言：N = mk T₀ 0 0 0 0 0 0 1 0 是规范的（首个非零分量为 1），就说 span{I, N} 全可逆。
-- 真相：Python 全枚举（examples_planecanon.py）：这是字典序第一个「规范但含奇异元」的 N，
--       奇异元在 (a , b) = (0, 1)、(0, 2)、(1, 2)、(2, 1)。allInv-IN 的 8 个合取项里有一个是 false。
--       内核必须报否——恰好一个 [UnequalTerms]。这说明 GoodPair / allInv-IN 的 8 个条件不是空转：
--       规范性管不了全可逆。
wrong-allInv-singular : allInv-IN T₀ T₀ T₀ T₀ T₀ T₀ T₁ T₀ ≡ true
wrong-allInv-singular = refl
