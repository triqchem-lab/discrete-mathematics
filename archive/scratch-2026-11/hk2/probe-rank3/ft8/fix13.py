p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("module Walk (N L d : ℕ) (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) (L′ : ℕ)\n            (ρ′ : RankLE (Fin d) Y Z T L′) (cl : Fin L′ → Fin N) (μ : Fin L′ → Trit)\n            (inv0 : ∀ i k → (ra ρ′ i k) ≡ ((μ i) ⊗ (ω (cl i) k))) where\n\n",
  "module Walk (N d : ℕ) (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) (L′ : ℕ)\n            (ρ′ : RankLE (Fin d) Y Z T L′) (cl : Fin L′ → Fin N) (μ : Fin L′ → Trit)\n            (inv0 : ∀ i k → (ra ρ′ i k) ≡ ((μ i) ⊗ (ω (cl i) k))) where\n\n  -- 声明 L: 恰好比分解的项数多一\n  L : ℕ\n  L = suc L′\n\n"),
 ("  open Walk N (suc L′) d ω Y Z T L′ ρ cl μ inv0\n", "  open Walk N d ω Y Z T L′ ρ cl μ inv0\n"),
 ("-- 固定一个恰有 L−1 项的分解 ρ′", "-- 固定一个恰有 L′ = L−1 项的分解 ρ′"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
