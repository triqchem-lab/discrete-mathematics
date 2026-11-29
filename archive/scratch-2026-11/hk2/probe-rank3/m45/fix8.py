p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
    ("rank-ix {d} B ρ = rank-cong h (rank-pull (Fin d) (TB B) (λ k → δc k) ρ)\n",
     "rank-ix {d} {Y} {Z} {r} B ρ = rank-cong h (rank-pull (Fin d) (TB B) (λ k → δc k) ρ)\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:70]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('ok')
