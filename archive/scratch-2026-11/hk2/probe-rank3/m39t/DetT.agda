{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module DetT where
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃; det₉)

T₃ : Mat₃ → Mat₃
T₃ A i j = A j i

det-ᵀ : ∀ (A : Mat₃) → (det₃ (T₃ A)) ≡ (det₃ A)
t1 : ∀ (A : Mat₃) → (T₃ A fzero fzero) ≡ (A fzero fzero)
t1 A = refl

t2 : ∀ (A : Mat₃) → (det₃ (T₃ A)) ≡ det₉ (A fzero fzero) (A (fsuc fzero) fzero) (A (fsuc (fsuc fzero)) fzero) (A fzero (fsuc fzero)) (A (fsuc fzero) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))
t2 A = refl

det-ᵀ A =
  TritSolver.solve 9
    (λ a b c d e f g h i →
     ((((a :* e) :* i) :+ ((d :* h) :* c)) :+ ((g :* b) :* f)) :+
     :- ((((g :* e) :* c) :+ ((d :* b) :* i)) :+ ((a :* h) :* f))
     :=
     ((((a :* e) :* i) :+ ((b :* f) :* g)) :+ ((c :* d) :* h)) :+
     :- ((((c :* e) :* g) :+ ((b :* d) :* i)) :+ ((a :* f) :* h)))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero)))
    (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero)))
    (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))
