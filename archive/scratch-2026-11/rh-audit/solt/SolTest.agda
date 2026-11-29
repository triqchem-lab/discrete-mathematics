module SolTest where
open import Data.Nat using (ℕ; _+_; _*_; _^_)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:*_; _:+_; con; _:=_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

b : ∀ G p → 2 * (8 * G * p) ≡ 16 * G * p
b G p = solve 2 (λ G′ p′ → con 2 :* ((con 8 :* G′) :* p′) := (con 16 :* G′) :* p′) refl G p

c : ∀ G p → 2 * (8 * G * p) ≡ 16 * G * p
c G p = solve 2 (λ G′ p′ → con 2 :* (con 8 :* G′ :* p′) := con 16 :* (G′ :* p′)) refl G p

d : ∀ G p → 16 * G * p ≡ 2 * (8 * G * p)
d G p = solve 2 (λ G′ p′ → (con 16 :* G′) :* p′ := con 2 :* ((con 8 :* G′) :* p′)) refl G p
