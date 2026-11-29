{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module ProbeRed where
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)

-- 中性项上的归约行为: 每条若 exit=0 即「定义等价」
r1 : ∀ (x : Trit) → (T₀ ⊗ x) ≡ T₀
r1 x = refl
r2 : ∀ (x : Trit) → (T₁ ⊗ x) ≡ x
r2 x = refl
r3 : ∀ (x : Trit) → (x ⊗ T₀) ≡ T₀
r3 x = refl
r4 : ∀ (x : Trit) → (T₀ ⊕ x) ≡ x
r4 x = refl
r5 : ∀ (x : Trit) → (x ⊕ T₀) ≡ x
r5 x = refl
r6 : ∀ (x : Trit) → (T₂ ⊗ x) ≡ (T₂ ⊗ x)
r6 x = refl
