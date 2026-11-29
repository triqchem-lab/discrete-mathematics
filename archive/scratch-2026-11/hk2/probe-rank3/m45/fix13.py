p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
    ("    h′ i = trans (cong (λ q → (φ κ i) ⊕ negate q) (h i)) (TritSolver.solve 1 (λ x → (x :+ :- x) := conₜ T₀) refl (φ κ' i))\n",
     "    h′ i = trans (cong (λ q → q ⊕ negate (φ κ' i)) (h i)) (TritSolver.solve 1 (λ x → (x :+ :- x) := conₜ T₀) refl (φ κ' i))\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:70]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('ok')
