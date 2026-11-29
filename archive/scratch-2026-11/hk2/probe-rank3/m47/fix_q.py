p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
a = "(L ∸ suc j) (m+[n∸m]≡n (<⇒≤ hl)) hl sub ρ₀)\n"
assert s.count(a) == 1
s = s.replace(a, "(L ∸ suc j) (m+[n∸m]≡n (<⇒≤ hl)) sub ρ₀)\n")
open(p, 'w', encoding='utf-8').write(s)
