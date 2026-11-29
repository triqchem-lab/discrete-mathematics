p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
a = "  ρ₀ = rank-cong (λ c y z → sumFin-δ (λ k → T k y z) c) ρ\n"
assert s.count(a) == 2
s = s.replace(a, "  ρ₀ = rank-cong (λ c y z → sym (sumFin-δ (λ k → T k y z) c)) ρ\n")
a = "(λ c → trans (pr c) (cong (λ v → m ⊗ v) (sumFin-δ (λ k → ω q k) c)))\n"
assert s.count(a) == 1
s = s.replace(a, "(λ c → trans (pr c) (cong (λ v → m ⊗ v) (sym (sumFin-δ (λ k → ω q k) c))))\n")
open(p, 'w', encoding='utf-8').write(s)
