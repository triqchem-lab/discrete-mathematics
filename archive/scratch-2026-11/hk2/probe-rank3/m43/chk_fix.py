import os
p = os.path.expanduser('~/work/checks/CheckTensorRankForced3b.agda')
L = open(p, encoding='utf-8').read().split('\n')


def TA(*xs):
    o = xs[0]
    for x in xs[1:]:
        o = '(' + o + ' :* ' + x + ')'
    return o


def TP(*xs):
    o = xs[0]
    for x in xs[1:]:
        o = '(' + o + ' :+ ' + x + ')'
    return o


C0, C1, C2 = '(c fzero)', '(c (fsuc fzero))', '(c (fsuc (fsuc fzero)))'
R2, R1, R0 = '(fsuc (fsuc fzero))', '(fsuc fzero)', 'fzero'
ARGS = 'refl (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero)))'
PAR = lambda col: 'sumFin-sum₃ (λ j → (c j) ⊗ (B₂₀ j (fsuc (fsuc fzero)) %s))' % col


i0 = next(k for k, l in enumerate(L) if l.startswith('-- B₂₀ 的三个基矩阵线性无关'))
i1 = next(k for k, l in enumerate(L) if l.startswith('-- 对照: 初等机制（M38 的 ★ sub-le₃, u = 2）只给出 5'))
assert L[i0 + 1].startswith('inj₂₀ : ∀ (c : Fin 3 → Trit)'), L[i0 + 1]
sig = L[i0 + 1]
head = L[:i0]
tail = L[i1:]
block = [
    '-- B₂₀ 的三个基矩阵线性无关: 位置 (2,0) 上只有第一个非零（取 2）, (2,1) 上只有第二个, (2,2) 上只有第三个',
    sig,
    '',
    '-- 位置 (2, 0): 第一个基矩阵取 2, 其余取 0, 所以 (c₀ ⊗ T₂) ≡ T₀; 乘 2 可消去',
    '-- （求解器只证整系数恒等式, 2·c₀ = c₀ 它证不了 —— 消去走 ⊗-cancel）',
    'inj₂₀ c z fzero = ⊗-cancel T₂ T₂≢T₀ (c fzero) T₀ h₀',
    '  where',
    '  eq₀ : %s ≡ %s' % (TP(TA(C0, 'T₂'), TA(C1, 'T₀'), TA(C2, 'T₀')), TA(C0, 'T₂')),
    '  eq₀ = TritSolver.solve 3 (λ c₀ c₁ c₂ → %s := %s) %s' % (TP(TA('c₀', 'conₜ T₂'), TA('c₁', 'conₜ T₀'), TA('c₂', 'conₜ T₀')), TA('c₀', 'conₜ T₂'), ARGS),
    '  h₀ : %s ≡ T₀' % TA(C0, 'T₂'),
    '  h₀ = trans (sym eq₀) (trans (sym (%s)) (z (fsuc (fsuc fzero)) fzero))' % PAR('fzero'),
    '',
    '-- 位置 (2, 1): 只有第二个基矩阵取 1',
    'inj₂₀ c z (fsuc fzero) =',
    '  trans (sym eq₁) (trans (sym (%s)) (z (fsuc (fsuc fzero)) (fsuc fzero)))' % PAR('(fsuc fzero)'),
    '  where',
    '  eq₁ : %s ≡ %s' % (TP(TA(C0, 'T₀'), TA(C1, 'T₁'), TA(C2, 'T₀')), C1),
    '  eq₁ = TritSolver.solve 3 (λ c₀ c₁ c₂ → %s := c₁) %s' % (TP(TA('c₀', 'conₜ T₀'), TA('c₁', 'conₜ T₁'), TA('c₂', 'conₜ T₀')), ARGS),
    '',
    '-- 位置 (2, 2): 只有第三个基矩阵取 1',
    'inj₂₀ c z (fsuc (fsuc fzero)) =',
    '  trans (sym eq₂) (trans (sym (%s)) (z (fsuc (fsuc fzero)) (fsuc (fsuc fzero))))' % PAR('(fsuc (fsuc fzero))'),
    '  where',
    '  eq₂ : %s ≡ %s' % (TP(TA(C0, 'T₀'), TA(C1, 'T₀'), TA(C2, 'T₁')), C2),
    '  eq₂ = TritSolver.solve 3 (λ c₀ c₁ c₂ → %s := c₂) %s' % (TP(TA('c₀', 'conₜ T₀'), TA('c₁', 'conₜ T₀'), TA('c₂', 'conₜ T₁')), ARGS),
    '',
]
s = '\n'.join(head + block + tail)
d = 0
for n, l in enumerate(s.split('\n'), 1):
    c = l.split('--')[0]
    d += c.count('(') - c.count(')')
    assert d >= 0, (n, l)
assert d == 0, d
with open(p, 'w', encoding='utf-8') as fh:
    fh.write(s)
print('bytes', len(s.encode('utf-8')), 'lines', s.count('\n') + 1)
