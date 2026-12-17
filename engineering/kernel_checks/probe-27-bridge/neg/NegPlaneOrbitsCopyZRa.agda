{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegPlaneOrbitsCopyZRa where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_,_)
open import Sovereign.Base.Trit using (T₀; T₁; T₂)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.F27Copies using (span-par)
open import Sovereign.Logic.F27Reps using (repOf; repOf²)
open import Sovereign.Logic.OrbitCount27 using (mk)
open import Sovereign.Logic.PlaneCanon27 using (lin₂)

-- 前提里为真的部分：R = repOf 0，N = R + R²，Z = 0·I + 1·N = N。内核能直接算出 Z·R = 2·I + 2·N
R : Mat₃
R = repOf fzero

N : Mat₃
N = span-par R (repOf² fzero) (T₀ , T₁ , T₁)

true-equation : mm₃ (lin₂ T₀ T₁ I₃ N) R fzero fzero ≡ (lin₂ T₀ T₂ I₃ N) fzero fzero
true-equation = refl

-- 错误的断言：把 Z·R 的 I 分量去掉（a 写成 T₀）。
--            Z·R 的 (0 , 0) 位是 T₁，而 0·I + 2·N 的 (0 , 0) 位是 T₂。
--       内核必须报否——恰好一个 [UnequalTerms]。
wrong-drop-a : mm₃ (lin₂ T₀ T₁ I₃ N) R fzero fzero ≡ (lin₂ T₀ T₀ I₃ N) fzero fzero
wrong-drop-a = refl
