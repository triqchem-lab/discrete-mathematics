p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
    ("  (∀ (a : Fin d → Trit) → a ≢ (λ _ → T₀) → Σ (Fin N) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω i k))))) →\n",
     "  (∀ (a : Fin d → Trit) → Σ (Fin d) (λ k → (a k) ≢ T₀)) → Σ (Fin N) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω i k))))) →\n"),
    ("  a≢0 : a ≢ (λ _ → T₀)\n  a≢0 eq = nz-ra (cong (λ f → f k₀) eq)\n\n  step : Σ (Fin N) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω i k))))\n  step = cov a a≢0\n",
     "  step : Σ (Fin N) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω i k))))\n  step = cov a (k₀ , nz-ra)\n"),
    ("-- T 非零; 每个非零向量 a 都与某条候选 ω i 成比例;", "-- T 非零; 每个有一个非零分量的向量 a 都与某条候选 ω i 成比例;"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('ok')
