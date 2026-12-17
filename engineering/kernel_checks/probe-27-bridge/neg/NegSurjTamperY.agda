{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegSurjTamperY where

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

-- 平面由 (Y₀ , Y₀·R₀) 生成；Y₀ 可逆但没有归一化（9 个坐标里首个非零分量是 T₂）
Y₀ : Mat₃
Y₀ = mk T₂ T₀ T₀ T₀ T₁ T₀ T₀ T₀ T₁

V₀ : Mat₃
V₀ = mm₃ Y₀ (repOf fzero)

good : GoodPair Y₀ V₀
good T₀ T₀ hz = refl , refl
good T₀ T₁ ()
good T₀ T₂ ()
good T₁ T₀ ()
good T₁ T₁ ()
good T₁ T₂ ()
good T₂ T₀ ()
good T₂ T₁ ()
good T₂ T₂ ()

-- 错误的断言：满射给出的 Y 就是 Y₀（把「按首个非零分量归一化」这一步去掉）。
--   内核算出的 Y 是 2·Y₀，(0 , 0) 位是 T₁；Y₀ 的这一位是 T₂——内核必须报否，恰好一个 [UnequalTerms]。
wrong-tampered-Y : proj₂ (proj₁ (orbit-surj Y₀ V₀ good)) fzero fzero ≡ T₂
wrong-tampered-Y = refl
