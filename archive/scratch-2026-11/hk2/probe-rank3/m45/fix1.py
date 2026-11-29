p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
    ("      trans (sumFin-combine 3 3 (λ j → (κ j) ⊗ (TH x (rows j) (k' , k₀)))))\n",
     "      trans (sumFin-combine 3 3 (λ j → (κ j) ⊗ (TH x (rows j) (k' , k₀))))\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('ok')
