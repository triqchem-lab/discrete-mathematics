{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module Sovereign.Algebra.LinearAlgebra.ProbeS where
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; _⊕_; _⊗_)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)

-- 探针 1: 结论能否写成左嵌
p1 : ∀ cc mm dd → ((cc ⊗ mm) ⊗ dd) ≡ ((cc ⊗ mm) ⊗ dd)
p1 cc mm dd = TritSolver.solve 3 (λ x y z → (x :* y) :* z := (x :* y) :* z) refl cc mm dd

-- 探针 2: 结论能否写成右嵌
p2 : ∀ cc mm dd → (cc ⊗ (mm ⊗ dd)) ≡ ((cc ⊗ mm) ⊗ dd)
p2 cc mm dd = TritSolver.solve 3 (λ x y z → (x :* (y :* z)) := (x :* y) :* z) refl cc mm dd

-- 探针 3: 原子本身是乘积时
p3 : ∀ cc mm dd → ((cc ⊗ mm) ⊗ dd) ≡ (cc ⊗ (mm ⊗ dd))
p3 cc mm dd = TritSolver.solve 3 (λ x y z → (x :* y) :* z := x :* (y :* z)) refl cc mm dd
