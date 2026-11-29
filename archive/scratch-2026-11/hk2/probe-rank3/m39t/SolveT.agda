{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module SolveT where
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)

t1 : ∀ q x → ((q ⊗ (T₂ ⊗ x)) ≡ negate (q ⊗ x))
t1 = TritSolver.solve 2 (λ q x → (q :* (conₜ T₂ :* x)) := :- (q :* x)) refl

t2 : ∀ a be → (((T₁ ⊗ a) ⊕ (T₀ ⊗ be)) ≡ a)
t2 = TritSolver.solve 2 (λ a be → ((conₜ T₁) :* a) :+ ((conₜ T₀) :* be) := a) refl
