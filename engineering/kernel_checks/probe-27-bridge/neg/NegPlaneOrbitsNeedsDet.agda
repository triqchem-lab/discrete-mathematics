{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegPlaneOrbitsNeedsDet where

open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.F27Reps using (repOf)
open import Sovereign.Logic.PlaneCanon27 using (SamePlane)
open import Sovereign.Logic.PlaneTransport27 using (SamePlane-gen-eq₂)

-- 前提里为真的部分：Y = Y′ = 零矩阵。零矩阵左乘任何矩阵都是零矩阵（逐位归约成 T₀），
--   所以四个生成元逐位相同，「同一个平面」对任何 k、k′ 都成立（两边都是 {零矩阵}）
O : Mat₃
O p q = T₀

same-plane : SamePlane (mm₃ O I₃) (mm₃ O (repOf fzero)) (mm₃ O I₃) (mm₃ O (repOf (fsuc fzero)))
same-plane =
  SamePlane-gen-eq₂ (mm₃ O I₃) (mm₃ O (repOf fzero)) (mm₃ O I₃) (mm₃ O (repOf (fsuc fzero)))
    (λ p q → refl) (λ p q → refl)

-- 错误的断言：去掉 orbit-rep-inj 的前提「Y′ 可逆」，取 k = 0、k′ = 1、Y = Y′ = O。
--            「同一个平面」为真（见上），det O 却是 T₀，结论 0 = 1 是假的。
--       内核必须报否——恰好一个 [UnequalTerms]。
wrong-det-dropped : (fzero {n = 143}) ≡ fsuc fzero
wrong-det-dropped = refl
