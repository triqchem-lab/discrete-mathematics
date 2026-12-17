{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegPlaneTransportExNeedsInvertible where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Sovereign.Base.Trit using (T₀; T₁)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.OrbitCount27 using (mk)
open import Sovereign.Logic.PlaneCanon27 using (lin₂; GoodPair; InPl; InPl-lin; allInv→GoodPair)

-- 前提里为真的部分：span{I, R₀} 全可逆（R₀ = mk T₀ 0 1 0 1 1 1 1 0，字典序第一个 goodRep），
-- 零矩阵 O₃ 在这个平面里
R₀ : Mat₃
R₀ = mk T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀

good : GoodPair I₃ R₀
good = allInv→GoodPair T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀ refl

O₃ : Mat₃
O₃ _ _ = T₀

in-plane : InPl I₃ R₀ O₃
in-plane = InPl-lin I₃ R₀ T₀ T₀

-- 错误的断言：去掉 through-X-ex 的前提「det₃ X ≢ T₀」。零矩阵 O₃ 在每个平面里，span{I, R₀} 也全可逆，
--            于是以为存在规范代表元 r 使 span{I, R₀} = span{O₃, O₃·r}，特别地 R₀ ∈ span{O₃, O₃·r}。
-- 真相：span{O₃, O₃·r} = {O₃}，R₀ 不在里面。内核把 lin₂ T₁ T₀ O₃ (O₃·R₀) 的 (1 , 3) 位归约成 T₀，
--       与 R₀ 的 (1 , 3) 位 T₁ 不等，必须报否——恰好一个 [UnequalTerms]。
wrong-ex-zero : lin₂ T₁ T₀ O₃ (mm₃ O₃ R₀) fzero (fsuc (fsuc fzero)) ≡ R₀ fzero (fsuc (fsuc fzero))
wrong-ex-zero = refl
