p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("  go (suc r″) ρ₂ cl₁ μ₁ inv₁ bnd₁ = ≤-trans hstep (≤-reflexive (sym (+-suc j r″)))\n    where\n    hstep : L ≤ suc j + r″\n",
  "  go (suc r″) ρ₂ cl₁ μ₁ inv₁ bnd₁ = ≤-trans hstep (≤-reflexive (sym (+-suc j (suc r″))))\n    where\n    hstep : L ≤ suc j + suc r″\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:70]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
