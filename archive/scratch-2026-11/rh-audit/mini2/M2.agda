module M2 where
open import Data.Nat using (ℕ; zero; suc; toℕ)
open import Data.Fin using (Fin; toℕ)
open import Data.Vec using (Vec; lookup; tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Product using (_×_; _,_)

valN : ℕ → ℕ → ℕ → ℕ → ℕ
valN ii kk r c = c

E : Fin 12 → Fin 12 → Vec (Vec ℕ 12) 12
E ii kk = tabulate (λ r → tabulate (λ c → valN (toℕ ii) (toℕ kk) (toℕ r) (toℕ c)))

E-at : ∀ (i k r c : Fin 12)
    → lookup c (lookup r (E i k)) ≡ valN (toℕ i) (toℕ k) (toℕ r) (toℕ c)
E-at i k r c =
  trans (cong (λ row → lookup c row)
              (lookup∘tabulate (λ r' → tabulate (λ c' → valN (toℕ i) (toℕ k) (toℕ r') (toℕ c'))) r))
        (lookup∘tabulate (λ c' → valN (toℕ i) (toℕ k) (toℕ r) (toℕ c')) c)
