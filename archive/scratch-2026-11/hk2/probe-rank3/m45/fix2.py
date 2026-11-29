p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
    ("rows-bound {r = r} T ρ rows inj = lin-dim φ inj′\n", "rows-bound {X} {Y} {Z} {r} {b} T ρ rows inj = lin-dim φ inj′\n"),
    ("  φ : (Fin _ → Trit) → (Fin r → Trit)\n", "  φ : (Fin b → Trit) → (Fin r → Trit)\n"),
    ("          (trans (sumFin-swap-lin _ r (λ j → (κ j) ⊕ negate (κ' j)) (λ i j → ra ρ i (rows j)) (λ i → R i y z))\n",
     "          (trans (sumFin-swap-lin b r (λ j → (κ j) ⊕ negate (κ' j)) (λ i j → ra ρ i (rows j)) (λ i → R i y z))\n"),
    ("bt₁ T ω A b orth hyp cov k₀ y₀ z₀ nz zero ρ = ⊥-elim (nz (sym (rank-eq ρ k₀ y₀ z₀)))\n",
     "bt₁ {d} {e} {N} {Y} {Z} T ω A b orth hyp cov k₀ y₀ z₀ nz zero ρ = ⊥-elim (nz (sym (rank-eq ρ k₀ y₀ z₀)))\n"),
    ("bt₁ T ω A b orth hyp cov k₀ y₀ z₀ nz (suc r) ρ = s≤s (hyp i r ρ′)\n",
     "bt₁ {d} {e} {N} {Y} {Z} T ω A b orth hyp cov k₀ y₀ z₀ nz (suc r) ρ = s≤s (hyp i r ρ′)\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('ok')
