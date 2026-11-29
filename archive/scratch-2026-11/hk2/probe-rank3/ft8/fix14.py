p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("    chain = ≤-trans hcl (≤-trans (+-monoˡ-≤ m (hyp rest)) (≤-reflexive (m+[n∸m]≡n m≤)))\n",
  "    chain = ≤-trans hcl (≤-trans (+-monoʳ-≤ m (hyp rest)) (≤-reflexive (m+[n∸m]≡n m≤)))\n"),
 ("m≤n⇒m≤1+n; +-monoˡ-≤; +-identityʳ;", "m≤n⇒m≤1+n; +-monoʳ-≤; +-identityʳ;"),
 ("m≤n⇒m≤1+n·+-monoˡ-≤·+-identityʳ·", "m≤n⇒m≤1+n·+-monoʳ-≤·+-identityʳ·"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
