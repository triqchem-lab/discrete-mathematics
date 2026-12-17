{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegPlaneOrbitsNeedsZr where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Sovereign.Base.Trit using (T₀; T₁)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.OrbitCount27 using (mk)
open import Sovereign.Logic.PlaneCanon27 using (lin₂; InPl; InPl-V)

-- 前提里为真的部分：R₀ = mk T₀ 0 1 0 1 1 1 1 0 在过 I 的平面 span{I, R₀} 里，而且它不是纯量矩阵
R₀ : Mat₃
R₀ = mk T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀

in-plane : InPl I₃ R₀ R₀
in-plane = InPl-V I₃ R₀

-- 错误的断言：去掉 stab-scalar 的前提「Z·r 也在平面里」。Z = R₀ 在平面里，
--            但 R₀·R₀ 不在 span{I, R₀} 里：(1 , 2) 位上 a·I + b·R₀ 恒为 T₀，而 R₀·R₀ 的 (1 , 2) 位是 T₁。
--       内核把左边归约成 T₀，与 T₁ 不等，必须报否——恰好一个 [UnequalTerms]。
wrong-square-in-plane : lin₂ T₁ T₁ I₃ R₀ fzero (fsuc fzero) ≡ (mm₃ R₀ R₀) fzero (fsuc fzero)
wrong-square-in-plane = refl
