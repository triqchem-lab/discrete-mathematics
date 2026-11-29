p = '/tmp/hk2/probe-rank3/m43/gen_m43.py'
s = open(p, encoding='utf-8').read()
pairs = [
    ("R(ROWEXP(C0, C1, C0), 'be'), 'e1',", "R(ROWEXP(C0, C1, C0), 'be'), R('e1', 'be'),"),
    ("R(ROWEXP(C0, C0, C1), P('ge', 'se')), 'e2',", "R(ROWEXP(C0, C0, C1), P('ge', 'se')), R('e2', P('ge', 'se')),"),
]
for a, b in pairs:
    assert s.count(a) == 1, (a, s.count(a))
    s = s.replace(a, b)
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok', len(s.encode()))
