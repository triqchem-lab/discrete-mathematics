p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("  go : ∀ r″ → RankLE (Fin e′) Y Z (λ c′ y z → sumFin (λ k → (A′ c′ k) ⊗ (T k y z))) r″ →\n       (cl″ : Fin r″ → Fin N) (μ″ : Fin r″ → Trit) →\n       (∀ i c′ → (ra ρ″ i c′) ≡ ((μ″ i) ⊗",
  "  go : ∀ r″ (ρ₁ : RankLE (Fin e′) Y Z (λ c′ y z → sumFin (λ k → (A′ c′ k) ⊗ (T k y z))) r″) →\n       (cl″ : Fin r″ → Fin N) (μ″ : Fin r″ → Trit) →\n       (∀ i c′ → (ra ρ₁ i c′) ≡ ((μ″ i) ⊗"),
 ("  go (suc r″) ρ₁ cl₁ μ₁ inv₁ bnd₁ = ≤-trans hstep", "  go (suc r″) ρ₂ cl₁ μ₁ inv₁ bnd₁ = ≤-trans hstep"),
 ("    hstep = sound {N} {L} {d} ω Y Z T n₁ (suc j) e′ A′ (suc (toℕ i′)) sub (suc r″) ρ₁ cl₁ μ₁ inv₁ bnd₁ (s≤s z≤n)\n",
  "    hstep = sound {N} {L} {d} ω Y Z T n₁ (suc j) e′ A′ (suc (toℕ i′)) sub (suc r″) ρ₂ cl₁ μ₁ inv₁ bnd₁ (s≤s z≤n)\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:70]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
