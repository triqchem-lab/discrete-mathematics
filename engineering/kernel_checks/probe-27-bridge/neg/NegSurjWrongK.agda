{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegSurjWrongK where

open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.OrbitCount27 using (mk)
open import Sovereign.Logic.PlaneCanon27 using (GoodPair)
open import Sovereign.Logic.F27Reps using (repOf)
open import Sovereign.Logic.PlaneSurj27 using (orbit-surj)

-- 平面由 (Y₀ , Y₀·repOf 1) 生成：它在第 1 份的轨道里
Y₀ : Mat₃
Y₀ = mk T₂ T₀ T₀ T₀ T₁ T₀ T₀ T₀ T₁

W₁ : Mat₃
W₁ = mm₃ Y₀ (repOf (fsuc fzero))

good : GoodPair Y₀ W₁
good T₀ T₀ hz = refl , refl
good T₀ T₁ ()
good T₀ T₂ ()
good T₁ T₀ ()
good T₁ T₁ ()
good T₁ T₂ ()
good T₂ T₀ ()
good T₂ T₁ ()
good T₂ T₂ ()

-- 错误的断言：满射给出的 k 是 0 号（把所在的那一份说错）。
--   内核算出 k = 1——内核必须报否，恰好一个 [UnequalTerms]。
wrong-k : proj₁ (proj₁ (orbit-surj Y₀ W₁ good)) ≡ fzero
wrong-k = refl
