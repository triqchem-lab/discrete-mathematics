import os
p = os.path.expanduser('~/work/checks/CheckTensorRankForced3b.agda')
s = open(p, encoding='utf-8').read()
for a, b in ((" :* ", " ⊗ "), (" :+ ", " ⊕ ")):
    pass
L = s.split('\n')
def AA(*xs):
    o = xs[0]
    for x in xs[1:]:
        o = '(' + o + ' ⊗ ' + x + ')'
    return o
def AP(*xs):
    o = xs[0]
    for x in xs[1:]:
        o = '(' + o + ' ⊕ ' + x + ')'
    return o
C0, C1, C2 = '(c fzero)', '(c (fsuc fzero))', '(c (fsuc (fsuc fzero)))'
stmts = [
    '  eq₀ : %s ≡ %s' % (AP(AA(C0, 'T₂'), AA(C1, 'T₀'), AA(C2, 'T₀')), AA(C0, 'T₂')),
    '  eq₁ : %s ≡ %s' % (AP(AA(C0, 'T₀'), AA(C1, 'T₁'), AA(C2, 'T₀')), C1),
    '  eq₂ : %s ≡ %s' % (AP(AA(C0, 'T₀'), AA(C1, 'T₀'), AA(C2, 'T₁')), C2),
]
for num, new in zip('₀₁₂', stmts):
    idx = [k for k, l in enumerate(L) if l.startswith('  eq%s : ' % num)]
    assert len(idx) == 1, (num, idx)
    L[idx[0]] = new
idx = [k for k, l in enumerate(L) if l.startswith('  h₀ : ')]
assert len(idx) == 1, idx
L[idx[0]] = '  h₀ : %s ≡ T₀' % AA(C0, 'T₂')
s = '\n'.join(L)
# 自检: 类型签名与语句里不许有环层算符
for l in s.split('\n'):
    if l.lstrip().startswith('--') or 'TritSolver.solve' in l or 'conₜ' in l:
        continue
    assert ' :* ' not in l and ' :+ ' not in l and ':- ' not in l, l
d = 0
for n, l in enumerate(s.split('\n'), 1):
    c = l.split('--')[0]
    d += c.count('(') - c.count(')')
    assert d >= 0, (n, l)
assert d == 0, d
with open(p, 'w', encoding='utf-8') as fh:
    fh.write(s)
print('bytes', len(s.encode('utf-8')))
