
--------------------------------------------------------------------------------
-- §6 ★ 退化: 限制到由系数给出的子空间
--------------------------------------------------------------------------------

-- 子空间 span{B′ 0, …}, B′ k = Σₘ (s k m)·B m。T_B 限制到它之后仍是 r 项分解。
degen : ∀ {d d′ r} (B : Fin d → Mat₃) (B′ : Fin d′ → Mat₃) (s : Fin d′ → Fin d → Trit) →
  (∀ k i j → (par B (s k)) i j ≡ (B′ k) i j) →
  RankLE (Fin d → Trit) (Pos 3) (Out 3) (TB B) r → RankLE (Fin d′ → Trit) (Pos 3) (Out 3) (TB B′) r
degen B B′ s eq ρ = rank-coef B′ (rank-cong h (rank-restrict (ix B) s (rank-ix B ρ)))
  where
  h : ∀ k y z → (sumFin (λ m → (s k m) ⊗ (ix B m y z))) ≡ (ix B′ k y z)
  h k y z = trans (sym (TB-ix B (s k) y z)) (SL-cong (par B (s k)) (B′ k) y z (eq k))

--------------------------------------------------------------------------------
-- §7 查表小引理
--------------------------------------------------------------------------------

-- vec₃（Trit 上的三点查表）库内已有: TensorRankLadermanPiecesGF3, 本件 import 复用。

-- 任意类型上的三点查表
pick₃ : ∀ {A : Set} → A → A → A → Fin 3 → A
pick₃ x₀ x₁ x₂ fzero = x₀
pick₃ x₀ x₁ x₂ (fsuc fzero) = x₁
pick₃ x₀ x₁ x₂ (fsuc (fsuc fzero)) = x₂

-- 一个向量由它的三个分量确定
vec-ext : ∀ (a : Fin 3 → Trit) (a₀ a₁ a₂ : Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  (a (fsuc (fsuc fzero))) ≡ a₂ → ∀ (k : Fin 3) → (a k) ≡ (vec₃ a₀ a₁ a₂ k)
vec-ext a a₀ a₁ a₂ e₀ e₁ e₂ fzero = e₀
vec-ext a a₀ a₁ a₂ e₀ e₁ e₂ (fsuc fzero) = e₁
vec-ext a a₀ a₁ a₂ e₀ e₁ e₂ (fsuc (fsuc fzero)) = e₂

-- 三个分量都为零的向量处处为零
all-zero : ∀ (a : Fin 3 → Trit) → (a fzero) ≡ T₀ → (a (fsuc fzero)) ≡ T₀ → (a (fsuc (fsuc fzero))) ≡ T₀ →
  ∀ (k : Fin 3) → (a k) ≡ T₀
all-zero a e₀ e₁ e₂ fzero = e₀
all-zero a e₀ e₁ e₂ (fsuc fzero) = e₁
all-zero a e₀ e₁ e₂ (fsuc (fsuc fzero)) = e₂

-- 分量逐个成比例 ⟹ 与候选成比例
tab-eq : ∀ (a₀ a₁ a₂ μ : Trit) (w : Fin 3 → Trit) → (a₀ ≡ (μ ⊗ (w fzero))) → (a₁ ≡ (μ ⊗ (w (fsuc fzero)))) →
  (a₂ ≡ (μ ⊗ (w (fsuc (fsuc fzero))))) → ∀ (k : Fin 3) → (vec₃ a₀ a₁ a₂ k) ≡ (μ ⊗ (w k))
tab-eq a₀ a₁ a₂ μ w e₀ e₁ e₂ fzero = e₀
tab-eq a₀ a₁ a₂ μ w e₀ e₁ e₂ (fsuc fzero) = e₁
tab-eq a₀ a₁ a₂ μ w e₀ e₁ e₂ (fsuc (fsuc fzero)) = e₂
