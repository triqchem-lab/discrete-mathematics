{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module ProbeRed2 where
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate; ⊗-zeroˡ; ⊗-zeroʳ)

r2 : ∀ (x : Trit) → (T₁ ⊗ x) ≡ x
r2 x = refl

t1 : ∀ (x y : Trit) → ((T₁ ⊗ x) ⊕ (T₀ ⊗ y)) ≡ ((T₁ ⊗ x) ⊕ T₀)
t1 x y = cong (λ e → (T₁ ⊗ x) ⊕ e) (⊗-zeroˡ y)

t2 : ∀ (x y : Trit) → ((T₁ ⊗ x) ⊕ (T₀ ⊗ y)) ≡ (x ⊕ (T₀ ⊗ y))
t2 x y = refl

t3 : ∀ (x y : Trit) → (x ⊕ (T₀ ⊗ y)) ≡ x
t3 x y = cong (λ e → x ⊕ e) (⊗-zeroˡ y)

t4 : ∀ (x y : Trit) → ((T₁ ⊗ x) ⊕ (T₀ ⊗ y)) ≡ x
t4 x y = trans (cong₂ (λ p q → p ⊕ q) refl (⊗-zeroˡ y)) refl

t5 : ∀ (x y : Trit) → (x ⊕ T₀) ≡ x
t5 x y = refl
