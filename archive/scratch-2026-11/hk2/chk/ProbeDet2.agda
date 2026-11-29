{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module ProbeDet2 where

open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (oneIf)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)

i₀ i₁ i₂ : Fin 3
i₀ = fzero
i₁ = fsuc fzero
i₂ = fsuc (fsuc fzero)

det₉ : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit
det₉ a b c d e f g h i =
  ((((a ⊗ e) ⊗ i) ⊕ ((b ⊗ f) ⊗ g)) ⊕ ((c ⊗ d) ⊗ h)) ⊕
  negate ((((c ⊗ e) ⊗ g) ⊕ ((b ⊗ d) ⊗ i)) ⊕ ((a ⊗ f) ⊗ h))

det₃ : (Fin 3 → Fin 3 → Trit) → Trit
det₃ A = det₉ (A i₀ i₀) (A i₀ i₁) (A i₀ i₂) (A i₁ i₀) (A i₁ i₁) (A i₁ i₂) (A i₂ i₀) (A i₂ i₁) (A i₂ i₂)

-- BEGIN det-solver —— 由 engineering/oracle_matrix_rank3_gf3.py --emit-solver 生成, 勿手改
-- 秩一矩阵的行列式为零（6 个变量）
det₃-rank₁ : ∀ (u v : Fin 3 → Trit) → det₃ (λ i j → u i ⊗ v j) ≡ T₀
det₃-rank₁ u v =
  TritSolver.solve 6
    (λ x₁ x₂ x₃ x₄ x₅ x₆ →
     (((x₁ :* x₄) :* (x₂ :* x₅)) :* (x₃ :* x₆)
   :+ ((x₁ :* x₅) :* (x₂ :* x₆)) :* (x₃ :* x₄)
   :+ ((x₁ :* x₆) :* (x₂ :* x₄)) :* (x₃ :* x₅)
     ) :+
   :-      (((x₁ :* x₆) :* (x₂ :* x₅)) :* (x₃ :* x₄)
   :+ ((x₁ :* x₅) :* (x₂ :* x₄)) :* (x₃ :* x₆)
   :+ ((x₁ :* x₄) :* (x₂ :* x₆)) :* (x₃ :* x₅)
     ) :=
     conₜ T₀)
    refl
    (u fzero) (u (fsuc fzero)) (u (fsuc (fsuc fzero)))
    (v fzero) (v (fsuc fzero)) (v (fsuc (fsuc fzero)))

-- ★ 两个秩一矩阵之和的行列式为零（12 个变量）
det₃-sum₂ : ∀ (u₀ u₁ v₀ v₁ : Fin 3 → Trit) → det₃ (λ i j → (u₀ i ⊗ v₀ j) ⊕ (u₁ i ⊗ v₁ j)) ≡ T₀
det₃-sum₂ u₀ u₁ v₀ v₁ =
  TritSolver.solve 12
    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ →
     ((((x₁ :* x₇) :+ (x₄ :* x₁₀)) :* ((x₂ :* x₈) :+ (x₅ :* x₁₁))) :* ((x₃ :* x₉) :+ (x₆ :* x₁₂))
   :+ (((x₁ :* x₈) :+ (x₄ :* x₁₁)) :* ((x₂ :* x₉) :+ (x₅ :* x₁₂))) :* ((x₃ :* x₇) :+ (x₆ :* x₁₀))
   :+ (((x₁ :* x₉) :+ (x₄ :* x₁₂)) :* ((x₂ :* x₇) :+ (x₅ :* x₁₀))) :* ((x₃ :* x₈) :+ (x₆ :* x₁₁))
     ) :+
   :-      ((((x₁ :* x₉) :+ (x₄ :* x₁₂)) :* ((x₂ :* x₈) :+ (x₅ :* x₁₁))) :* ((x₃ :* x₇) :+ (x₆ :* x₁₀))
   :+ (((x₁ :* x₈) :+ (x₄ :* x₁₁)) :* ((x₂ :* x₇) :+ (x₅ :* x₁₀))) :* ((x₃ :* x₉) :+ (x₆ :* x₁₂))
   :+ (((x₁ :* x₇) :+ (x₄ :* x₁₀)) :* ((x₂ :* x₉) :+ (x₅ :* x₁₂))) :* ((x₃ :* x₈) :+ (x₆ :* x₁₁))
     ) :=
     conₜ T₀)
    refl
    (u₀ fzero) (u₀ (fsuc fzero)) (u₀ (fsuc (fsuc fzero)))
    (u₁ fzero) (u₁ (fsuc fzero)) (u₁ (fsuc (fsuc fzero)))
    (v₀ fzero) (v₀ (fsuc fzero)) (v₀ (fsuc (fsuc fzero)))
    (v₁ fzero) (v₁ (fsuc fzero)) (v₁ (fsuc (fsuc fzero)))
-- END det-solver
det₃-oneIf : det₃ oneIf ≡ T₁
det₃-oneIf = refl
