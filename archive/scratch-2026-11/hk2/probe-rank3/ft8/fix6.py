p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("≤-trans (h t′) (≰⇒> nq)", "≤-trans (h t′) (≰⇒≥ nq)"),
 ("m+[n∸m]≡n; ≰⇒>; _≤?_)\n", "m+[n∸m]≡n; ≰⇒>; ≰⇒≥; _≤?_)\n"),
 ("m+[n∸m]≡n·≰⇒>·_≤?_", "m+[n∸m]≡n·≰⇒>·≰⇒≥·_≤?_"),
]
for a, b in pairs:
    assert s.count(a) == 1, a
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
