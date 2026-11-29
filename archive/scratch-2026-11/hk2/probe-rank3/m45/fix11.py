p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
    ("                                   (TritSolver.solve 3 (λ aa m w → (aa :* (m :* w)) := (m :* (aa :* w))) refl (A j k) μ (ω k))))\n",
     "                                   (TritSolver.solve 3 (λ m aa w → (aa :* (m :* w)) := (m :* (aa :* w))) refl μ (A j k) (ω k))))\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:70]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('ok')
