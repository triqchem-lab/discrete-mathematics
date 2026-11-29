p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
a = "N (toℕ<n n₁) L′ refl (s≤s z≤n) tree ρ₀)\n"
assert s.count(a) == 1
s = s.replace(a, "N (toℕ<n n₁) L′ refl tree ρ₀)\n")
open(p, 'w', encoding='utf-8').write(s)
