p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
    ("    trans (sumFin-cong (λ j → cong (λ q → ((κ j) ⊕ negate (κ' j)) ⊗ q) (rank-eq ρ (rows j) y z)))\n",
     "    trans (sumFin-cong (λ j → cong (λ q → ((κ j) ⊕ negate (κ' j)) ⊗ q) (sym (rank-eq ρ (rows j) y z))))\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:70]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('ok')
