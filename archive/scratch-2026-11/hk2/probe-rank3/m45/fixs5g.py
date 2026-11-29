p = '/tmp/hk2/probe-rank3/m45/gen/s5.py'
s = open(p, encoding='utf-8').read()
a = "  bound : ∀ r → RankLE (Fin e) (Pos 3) (Out 3) TH r → 9 ≤ r\n"
assert s.count(a) == 1
s = s.replace(a, "  bound : ∀ {r} → RankLE (Fin e) (Pos 3) (Out 3) TH r → 9 ≤ r\n")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
