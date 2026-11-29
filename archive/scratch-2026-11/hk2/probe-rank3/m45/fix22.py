p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("  (∀ i r → RankLE (Fin e) Y Z (λ j y z → sumFin (λ k → (A i j k) ⊗ (T k y z))) r → b ≤ r) →\n",
  "  (∀ i {r} → RankLE (Fin e) Y Z (λ j y z → sumFin (λ k → (A i j k) ⊗ (T k y z))) r → b ≤ r) →\n"),
 ("nz (suc r) ρ = s≤s (hyp i r ρ′)\n", "nz (suc r) ρ = s≤s (hyp i ρ′)\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('m45_s1', s.count('\n') + 1, '行')
