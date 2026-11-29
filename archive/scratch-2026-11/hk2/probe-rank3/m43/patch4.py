p = '/tmp/hk2/probe-rank3/m43/gen_m43.py'
s = open(p, encoding='utf-8').read()
pairs = [
    ("""          CG(L('t', TP(RHS0, 't')), '(row₁ κ a b)'),""",
     """          CG(L('t', TP(RHS0, TP('t', SUMT2))), '(row₁ κ a b)'),"""),
    ("""          CG(L('t', TP(TP(RHS0, RHS1), 't')), '(row₂ κ a b)'),""",
     """          CG(L('t', TP(RHS0, TP(RHS1, 't'))), '(row₂ κ a b)'),"""),
    ("""                P(P(P(R('e0', R(C2, 'A')), ':- ' + R('d', 'se')), R('e1', 'B')), R('d', P('G', 'se'))),""",
     """                P(P(R('e0', R(C2, 'A')), ':- ' + R('d', 'se')), P(R('e1', 'B'), R('d', P('G', 'se')))),"""),
]
for a, b in pairs:
    assert s.count(a) == 1, (a[:60], s.count(a))
    s = s.replace(a, b)
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok', len(s.encode()))
