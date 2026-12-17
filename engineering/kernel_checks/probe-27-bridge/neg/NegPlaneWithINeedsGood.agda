{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegPlaneWithINeedsGood where

open import Data.Bool using (true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (T₀; T₁)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃; I₃)
open import Sovereign.Logic.OrbitCount27 using (mk)
open import Sovereign.Logic.PlaneCanon27 using (lin₂; InPl; InPl-U; canonRepᵐ)

-- N = mk T₀ 0 0 0 0 0 0 1 0：(1 , 1) 位是 0，其余 8 个坐标里首个非零分量是 1
N : Mat₃
N = mk T₀ T₀ T₀ T₀ T₀ T₀ T₀ T₁ T₀

-- 前提里为真的部分：N 是规范代表元，I 在平面 span{I, N} 里
canon : canonRepᵐ N ≡ true
canon = refl

in-plane : InPl I₃ N I₃
in-plane = InPl-U I₃ N

-- 错误的断言：去掉 plane-with-I 的前提 GoodPair U V。N 是规范代表元、I ∈ span{I, N} 都是真的，
--            于是以为过 I 的平面 span{I, N} 也全可逆。
-- 真相：0·I + 1·N = N 的行列式是 T₀——这个平面里有非零的奇异元，GoodPair I₃ N 为假。
--       内核把左边归约成 T₀，与 T₁ 不等，必须报否——恰好一个 [UnequalTerms]。
wrong-with-I-not-good : det₃ (lin₂ T₀ T₁ I₃ N) ≡ T₁
wrong-with-I-not-good = refl
