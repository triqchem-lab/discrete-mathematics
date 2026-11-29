p = '/tmp/hk2/probe-rank3/m47/m47_s1.agda'
s = open(p, encoding='utf-8').read()
a = "            BT N L d ω Y Z T (suc j) e′ (λ c′ k → sumFin (λ c → (S c′ c) ⊗ (A c k))) (suc (toℕ i′))))) →\n"
assert s.count(a) == 1
s = s.replace(a, "            BT N L d ω Y Z T (suc j) e′ (λ c′ k → sumFin (λ c → (S c′ c) ⊗ (A c k))) (suc (toℕ i′)))) →\n")
open(p, 'w', encoding='utf-8').write(s)
