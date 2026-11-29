{-# OPTIONS --rewriting --guardedness #-}
module CIprobe where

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
