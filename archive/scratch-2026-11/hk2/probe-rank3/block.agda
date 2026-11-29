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
