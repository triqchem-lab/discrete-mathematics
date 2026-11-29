p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("  hj′ = subst (λ q → j + q ≤ j) (sym (n≤0⇒n≡0 (hyp ρ))) (≤-reflexive (sym (+-identityʳ j)))\n",
  "  hj′ = subst (λ q → j + q ≤ j) (sym (n≤0⇒n≡0 (hyp ρ))) (≤-reflexive (+-identityʳ j))\n"),
 ("  hLj = sym (trans hf (sym (+-identityʳ j)))\n", "  hLj = sym (trans (sym (+-identityʳ j)) hf)\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:70]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
