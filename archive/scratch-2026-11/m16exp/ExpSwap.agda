{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module ExpSwap where
open import Data.Nat using (ℕ; zero; suc)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; _⊕_; _⊗_; ⊗-zeroˡ; ⊗-assoc; ⊗-distribʳ-⊕; ⊗-distribˡ-⊕)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong; sumFin-zero)
open import Sovereign.Algebra.LinearAlgebra.GF3RankNullity using (sumFin-add)

cong₁ : ∀ a y z → y ≡ z → (a ⊕ y) ≡ (a ⊕ z)
cong₁ a y z e = cong (λ t → a ⊕ t) e

sumFin-distrʳ : ∀ {r} (u v c : Fin r → Trit) →
  sumFin (λ i → ((u i ⊕ v i) ⊗ c i)) ≡
  (sumFin (λ i → (u i ⊗ c i))) ⊕ (sumFin (λ i → (v i ⊗ c i)))
sumFin-distrʳ u v c =
  trans (sumFin-cong (λ i → ⊗-distribʳ-⊕ (u i) (v i) (c i)))
        (sumFin-add (λ i → (u i ⊗ c i)) (λ i → (v i ⊗ c i)))

-- V2: 零子句显式给出隐式
v2 : ∀ m r (g : Fin m → Fin r → Trit) (c : Fin r → Trit) →
  sumFin (λ i → ((sumFin (λ q → g q i)) ⊗ c i)) ≡
  sumFin (λ q → sumFin (λ i → ((g q i) ⊗ c i)))
v2 zero r g c =
  trans (sumFin-cong {n = r} {g = λ i → ((sumFin (λ q → g q i)) ⊗ (c i))} {h = λ i → T₀}
                     (λ i → ⊗-zeroˡ (c i)))
        (sumFin-zero {n = r})
v2 (suc m) r g c =
  trans (sumFin-distrʳ (λ i → g fzero i) (λ i → sumFin (λ q → g (fsuc q) i)) c)
    (trans (cong₁ (sumFin (λ i → ((g fzero i) ⊗ (c i))))
                  (sumFin (λ i → ((sumFin (λ q → g (fsuc q) i)) ⊗ (c i))))
                  (sumFin (λ q → sumFin (λ i → ((g (fsuc q) i) ⊗ (c i)))))
                  (v2 m r (λ q i → g (fsuc q) i) c))
          refl)
