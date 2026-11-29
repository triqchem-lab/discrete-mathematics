import os
p = os.path.expanduser('~/work/checks/CheckTensorRankForced3b.agda')
s = open(p, encoding='utf-8').read()


def tree(op, *xs):
    o = xs[0]
    for x in xs[1:]:
        o = '(' + o + op + x + ')'
    return o


AA = lambda *xs: tree(' ⊗ ', *xs)
AP = lambda *xs: tree(' ⊕ ', *xs)
RA = lambda *xs: tree(' :* ', *xs)
RP = lambda *xs: tree(' :+ ', *xs)
C = ['(c fzero)', '(c (fsuc fzero))', '(c (fsuc (fsuc fzero)))']
V = ['c₀', 'c₁', 'c₂']
CONS = [['T₂', 'T₀', 'T₀'], ['T₀', 'T₁', 'T₀'], ['T₀', 'T₀', 'T₁']]
ARGS = 'refl (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero)))'
# sum₃ f = f 0 ⊕ (f 1 ⊕ f 2): 语句与环表达式都按这个结合顺序镜像
stmt = lambda i: AP(AA(C[0], CONS[i][0]), AP(AA(C[1], CONS[i][1]), AA(C[2], CONS[i][2])))
ring = lambda i: RP(RA(V[0], '(conₜ %s)' % CONS[i][0]), RP(RA(V[1], '(conₜ %s)' % CONS[i][1]), RA(V[2], '(conₜ %s)' % CONS[i][2])))
L = s.split('\n')
for i, num in enumerate('₀₁₂'):
    j = [k for k, l in enumerate(L) if l.startswith('  eq%s : ' % num)]
    assert len(j) == 1, j
    rhs = AA('T₂', C[0]) if i == 0 else C[i]
    rrhs = RA('(conₜ T₂)', 'c₀') if i == 0 else V[i]
    L[j[0]] = '  eq%s : %s ≡ %s' % (num, stmt(i), rhs)
    assert L[j[0] + 1].startswith('  eq%s = TritSolver.solve 3 (λ c₀ c₁ c₂ → ' % num), L[j[0] + 1]
    L[j[0] + 1] = '  eq%s = TritSolver.solve 3 (λ c₀ c₁ c₂ → %s := %s) %s' % (num, ring(i), rrhs, ARGS)
jh = [k for k, l in enumerate(L) if l.startswith('  h₀ : ')]
assert len(jh) == 1, jh
L[jh[0]] = '  h₀ : %s ≡ T₀' % AA('T₂', C[0])
s = '\n'.join(L)
for l in s.split('\n'):
    if l.lstrip().startswith('--') or 'TritSolver.solve' in l:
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
