{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module Probe1 where
open import Data.Nat using (ℕ)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; ⊗-assoc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (sumFin-swap₃)

sumFin-scale : ∀ {r} (k : Trit) (u : Fin r → Trit) →
  sumFin (λ i → (k ⊗ (u i))) ≡ k ⊗ sumFin u
sumFin-scale = ?

s1 : ∀ p q (u : Fin p → Trit) (v : Fin q → Fin p → Trit) (w : Fin q → Trit) →
  sumFin (λ i → (u i) ⊗ sumFin (λ j → ((v j i) ⊗ (w j)))) ≡
  sumFin (λ i → sumFin (λ j → ((u i) ⊗ ((v j i) ⊗ (w j)))))
s1 p q u v w = sumFin-cong (λ i → sym (sumFin-scale (u i) (λ j → (v j i) ⊗ (w j))))

s2 : ∀ p q (u : Fin p → Trit) (v : Fin q → Fin p → Trit) (w : Fin q → Trit) →
  sumFin (λ i → sumFin (λ j → ((u i) ⊗ ((v j i) ⊗ (w j))))) ≡
  sumFin (λ i → sumFin (λ j → (((u i) ⊗ (v j i)) ⊗ (w j))))
s2 p q u v w = sumFin-cong (λ i → sumFin-cong (λ j → sym (⊗-assoc (u i) (v j i) (w j))))

s3 : ∀ p q (u : Fin p → Trit) (v : Fin q → Fin p → Trit) (w : Fin q → Trit) →
  sumFin (λ i → sumFin (λ j → (((u i) ⊗ (v j i)) ⊗ (w j)))) ≡
  sumFin (λ j → (sumFin (λ i → ((u i) ⊗ (v j i)))) ⊗ (w j))
s3 p q u v w = sym (sumFin-swap₃ p q (λ i j → (u i) ⊗ (v j i)) w)

tot : ∀ p q (u : Fin p → Trit) (v : Fin q → Fin p → Trit) (w : Fin q → Trit) →
  sumFin (λ i → (u i) ⊗ sumFin (λ j → ((v j i) ⊗ (w j)))) ≡
  sumFin (λ j → (sumFin (λ i → ((u i) ⊗ (v j i)))) ⊗ (w j))
tot p q u v w = trans (s1 p q u v w) (trans (s2 p q u v w) (s3 p q u v w))

tot2 : ∀ p q (u : Fin p → Trit) (v : Fin q → Fin p → Trit) (w : Fin q → Trit) →
  sumFin (λ i → (u i) ⊗ sumFin (λ j → ((v j i) ⊗ (w j)))) ≡
  sumFin (λ j → (sumFin (λ i → ((u i) ⊗ (v j i)))) ⊗ (w j))
tot2 p q u v w =
  trans (sumFin-cong (λ i → sym (sumFin-scale (u i) (λ j → (v j i) ⊗ (w j)))))
        (trans (sumFin-cong (λ i → sumFin-cong (λ j → sym (⊗-assoc (u i) (v j i) (w j))))))
               (sym (sumFin-swap₃ p q (λ i j → (u i) ⊗ (v j i)) w))
