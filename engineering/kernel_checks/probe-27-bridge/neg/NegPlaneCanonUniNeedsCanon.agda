{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegPlaneCanonUniNeedsCanon where

open import Data.Bool using (true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃)
open import Sovereign.Logic.OrbitCount27 using (mk)
open import Sovereign.Logic.PlaneCanon27 using (SamePlane; SamePlane-scale; canonRepᵐ)

-- 错误的断言：R₀ 的 2 倍也是规范代表元。
-- 真相：R₀ = mk T₀ 0 1 0 1 1 1 1 0 是规范代表元（字典序第一个 goodRep）；2·R₀ 与 R₀ 张成同一平面
--       （SamePlane-scale，下面先证），但它的 8 个坐标里首个非零分量是 2，不是 1。
--       如果它也算规范代表元，唯一性 canon-uni 会推出 R₀ = 2·R₀。
--       内核把 canonRepᵐ R₂ 归约成 false，必须报否——恰好一个 [UnequalTerms]。
R₀ : Mat₃
R₀ = mk T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀

R₂ : Mat₃
R₂ p q = T₂ ⊗ (R₀ p q)

-- 同一平面：这是真的
same-plane : SamePlane I₃ R₀ I₃ R₂
same-plane = SamePlane-scale I₃ R₀ T₂ (λ ())

-- 规范代表元判据：这是假的
wrong-canon-scaled : canonRepᵐ R₂ ≡ true
wrong-canon-scaled = refl
