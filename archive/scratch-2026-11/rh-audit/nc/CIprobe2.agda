{-# OPTIONS --rewriting --guardedness #-}
module CIprobe2 where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Application.Problems.RH.CurveF3
open import Sovereign.Application.Problems.RH.CountF3

xshift : CurveF3 → Trit → CurveF3
xshift (mkC a₂ a₄ a₆) r =
  mkC a₂
      (((T₂ ⊗ r) ⊗ a₂) ⊕ a₄)
      ((((r ⊗ r) ⊗ r) ⊕ ((r ⊗ r) ⊗ a₂)) ⊕ ((r ⊗ a₄) ⊕ a₆))

-- 分量级归约探针
p1 : xshift c000 T₁ ≡ mkC T₀ T₀ T₁
p1 = refl

p2 : discF3 (mkC T₀ T₀ T₁) ≡ discF3 (mkC T₀ T₀ T₀)
p2 = refl

p3 : discF3 (xshift c000 T₁) ≡ discF3 c000
p3 = refl

p4 : pointsE (xshift c000 T₁) ≡ pointsE c000
p4 = refl
p5 : pointsE (xshift c020 T₁) ≡ pointsE c020
p5 = refl
p6 : discF3 (xshift c020 T₁) ≡ discF3 c020
p6 = refl
p7 : pointsE (xshift c010 T₁) ≡ pointsE c010
p7 = refl
p8 : pointsE (xshift c021 T₁) ≡ pointsE c021
p8 = refl
p9 : pointsE (xshift c001 T₁) ≡ pointsE c001
p9 = refl
p10 : pointsE (xshift c002 T₁) ≡ pointsE c002
p10 = refl
