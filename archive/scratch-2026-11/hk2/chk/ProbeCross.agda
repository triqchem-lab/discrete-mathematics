{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module ProbeCross where

open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)

xminor : Mat₃ → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Trit
xminor A r c p q = (A r c ⊗ A p q) ⊕ negate (A p c ⊗ A r q)

-- BEGIN cross-det —— 由 engineering/oracle_matrix_rank3_gf3.py --emit-cross 生成, 勿手改
-- 位置 (r, c) = (0, 0)
cross-det-0-0 : ∀ (A : Mat₃) →
  ((xminor A fzero fzero (fsuc fzero) (fsuc fzero) ⊗ xminor A fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ⊕ negate (xminor A fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) ⊗ xminor A fzero fzero (fsuc (fsuc fzero)) (fsuc fzero))) ≡ (A fzero fzero ⊗ det₃ A)
cross-det-0-0 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₁ :* x₅) :+ :- (x₄ :* x₂)) :* ((x₁ :* x₉) :+ :- (x₇ :* x₃))) :+ :- (((x₁ :* x₆) :+ :- (x₄ :* x₃)) :* ((x₁ :* x₈) :+ :- (x₇ :* x₂))) :=
     (x₁ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (0, 1)  奇合: 右边带负号
cross-det-0-1 : ∀ (A : Mat₃) →
  ((xminor A fzero (fsuc fzero) (fsuc fzero) fzero ⊗ xminor A fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ⊕ negate (xminor A fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) ⊗ xminor A fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero)) ≡ negate (A fzero (fsuc fzero) ⊗ det₃ A)
cross-det-0-1 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₂ :* x₄) :+ :- (x₅ :* x₁)) :* ((x₂ :* x₉) :+ :- (x₈ :* x₃))) :+ :- (((x₂ :* x₆) :+ :- (x₅ :* x₃)) :* ((x₂ :* x₇) :+ :- (x₈ :* x₁))) :=
     :- (x₂ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (0, 2)
cross-det-0-2 : ∀ (A : Mat₃) →
  ((xminor A fzero (fsuc (fsuc fzero)) (fsuc fzero) fzero ⊗ xminor A fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero)) ⊕ negate (xminor A fzero (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) ⊗ xminor A fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero)) ≡ (A fzero (fsuc (fsuc fzero)) ⊗ det₃ A)
cross-det-0-2 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₃ :* x₄) :+ :- (x₆ :* x₁)) :* ((x₃ :* x₈) :+ :- (x₉ :* x₂))) :+ :- (((x₃ :* x₅) :+ :- (x₆ :* x₂)) :* ((x₃ :* x₇) :+ :- (x₉ :* x₁))) :=
     (x₃ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (1, 0)  奇合: 右边带负号
cross-det-1-0 : ∀ (A : Mat₃) →
  ((xminor A (fsuc fzero) fzero fzero (fsuc fzero) ⊗ xminor A (fsuc fzero) fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ⊕ negate (xminor A (fsuc fzero) fzero fzero (fsuc (fsuc fzero)) ⊗ xminor A (fsuc fzero) fzero (fsuc (fsuc fzero)) (fsuc fzero))) ≡ negate (A (fsuc fzero) fzero ⊗ det₃ A)
cross-det-1-0 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₄ :* x₂) :+ :- (x₁ :* x₅)) :* ((x₄ :* x₉) :+ :- (x₇ :* x₆))) :+ :- (((x₄ :* x₃) :+ :- (x₁ :* x₆)) :* ((x₄ :* x₈) :+ :- (x₇ :* x₅))) :=
     :- (x₄ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (1, 1)
cross-det-1-1 : ∀ (A : Mat₃) →
  ((xminor A (fsuc fzero) (fsuc fzero) fzero fzero ⊗ xminor A (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ⊕ negate (xminor A (fsuc fzero) (fsuc fzero) fzero (fsuc (fsuc fzero)) ⊗ xminor A (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) fzero)) ≡ (A (fsuc fzero) (fsuc fzero) ⊗ det₃ A)
cross-det-1-1 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₅ :* x₁) :+ :- (x₂ :* x₄)) :* ((x₅ :* x₉) :+ :- (x₈ :* x₆))) :+ :- (((x₅ :* x₃) :+ :- (x₂ :* x₆)) :* ((x₅ :* x₇) :+ :- (x₈ :* x₄))) :=
     (x₅ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (1, 2)  奇合: 右边带负号
cross-det-1-2 : ∀ (A : Mat₃) →
  ((xminor A (fsuc fzero) (fsuc (fsuc fzero)) fzero fzero ⊗ xminor A (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero)) ⊕ negate (xminor A (fsuc fzero) (fsuc (fsuc fzero)) fzero (fsuc fzero) ⊗ xminor A (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero)) ≡ negate (A (fsuc fzero) (fsuc (fsuc fzero)) ⊗ det₃ A)
cross-det-1-2 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₆ :* x₁) :+ :- (x₃ :* x₄)) :* ((x₆ :* x₈) :+ :- (x₉ :* x₅))) :+ :- (((x₆ :* x₂) :+ :- (x₃ :* x₅)) :* ((x₆ :* x₇) :+ :- (x₉ :* x₄))) :=
     :- (x₆ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (2, 0)
cross-det-2-0 : ∀ (A : Mat₃) →
  ((xminor A (fsuc (fsuc fzero)) fzero fzero (fsuc fzero) ⊗ xminor A (fsuc (fsuc fzero)) fzero (fsuc fzero) (fsuc (fsuc fzero))) ⊕ negate (xminor A (fsuc (fsuc fzero)) fzero fzero (fsuc (fsuc fzero)) ⊗ xminor A (fsuc (fsuc fzero)) fzero (fsuc fzero) (fsuc fzero))) ≡ (A (fsuc (fsuc fzero)) fzero ⊗ det₃ A)
cross-det-2-0 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₇ :* x₂) :+ :- (x₁ :* x₈)) :* ((x₇ :* x₆) :+ :- (x₄ :* x₉))) :+ :- (((x₇ :* x₃) :+ :- (x₁ :* x₉)) :* ((x₇ :* x₅) :+ :- (x₄ :* x₈))) :=
     (x₇ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (2, 1)  奇合: 右边带负号
cross-det-2-1 : ∀ (A : Mat₃) →
  ((xminor A (fsuc (fsuc fzero)) (fsuc fzero) fzero fzero ⊗ xminor A (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero))) ⊕ negate (xminor A (fsuc (fsuc fzero)) (fsuc fzero) fzero (fsuc (fsuc fzero)) ⊗ xminor A (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) fzero)) ≡ negate (A (fsuc (fsuc fzero)) (fsuc fzero) ⊗ det₃ A)
cross-det-2-1 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₈ :* x₁) :+ :- (x₂ :* x₇)) :* ((x₈ :* x₆) :+ :- (x₅ :* x₉))) :+ :- (((x₈ :* x₃) :+ :- (x₂ :* x₉)) :* ((x₈ :* x₄) :+ :- (x₅ :* x₇))) :=
     :- (x₈ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 位置 (r, c) = (2, 2)
cross-det-2-2 : ∀ (A : Mat₃) →
  ((xminor A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero fzero ⊗ xminor A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero)) ⊕ negate (xminor A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero (fsuc fzero) ⊗ xminor A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) fzero)) ≡ (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) ⊗ det₃ A)
cross-det-2-2 A =
  TritSolver.solve 9
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →
     (((x₉ :* x₁) :+ :- (x₃ :* x₇)) :* ((x₉ :* x₅) :+ :- (x₆ :* x₈))) :+ :- (((x₉ :* x₂) :+ :- (x₃ :* x₈)) :* ((x₉ :* x₄) :+ :- (x₆ :* x₇))) :=
     (x₉ :* ((((((x₁ :* x₅) :* x₉) :+ ((x₂ :* x₆) :* x₇) :+ ((x₃ :* x₄) :* x₈)) :+
     :- (((x₃ :* x₅) :* x₇) :+ ((x₂ :* x₄) :* x₉) :+ ((x₁ :* x₆) :* x₈)))))))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero))) (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero))) (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- END cross-det
