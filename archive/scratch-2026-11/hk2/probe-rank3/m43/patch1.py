p = '/tmp/hk2/probe-rank3/m43/gen_m43.py'
L = open(p, encoding='utf-8').read().split('\n')


def find(prefix, start=0):
    idx = [i for i in range(start, len(L)) if L[i].startswith(prefix)]
    assert len(idx) == 1, (prefix, idx)
    return idx[0]


# 1) st₀: f₂₀ (δc fzero) 归约成 1, 直接写常数（第 175 行原样保留）
i = find('''         SOLVE("a' r rw d f0 e",''')
lhs = L[i + 1]
assert "R(R('d', 'f0'), 'e')" in lhs, lhs
lhs = lhs.replace("R(R('d', 'f0'), 'e')", "R(R('d', C1), 'e')")
keep = L[i + 2]
assert L[i + 3].rstrip().endswith("expand={'f0': C1}))"), L[i + 3]
L[i:i + 4] = [
    '''         SOLVE("a' r rw d e",''',
    L[i + 1],
    keep,
    '''               "(α κ k) (δc k b) " + RF0 + ' ' + DA2 + ' ' + Ebk))''',
]
# 2) row₂₀ (δc x) a 在 x = 0 / 1 / 2 处的归约形（与定义逐字同形）
i = find('RHS0 = TP(')
L[i:i] = [
    """DA1b, DA2b = '(δc a (fsuc fzero))', '(δc a (fsuc (fsuc fzero)))'""",
    '',
    '',
    'def ROWEXP(c0, c1, c2):      # row₂₀ (δc x) a 的三项, c_i 是 f₂₀ⁱ (δc x) 的归约形',
    """    return P(P(R(C2, R(c0, 'e0')), R(c1, 'e1')), R(c2, 'e2'))""",
    '',
]
i = find('''          SOLVE('rw a\\' d se e0',''')
assert L[i + 1].rstrip().endswith("expand={'rw': R(C2, 'e0')}))"), L[i + 1]
L[i:i + 2] = [
    '''          SOLVE("a' d se e0 e1 e2",''',
    '''                P(R(ROWEXP(C1, C0, C0), "a'"), ':- ' + R('d', 'se')),''',
    '''                P(R('e0', R(C2, "a'")), ':- ' + R('d', 'se')),''',
    '''                "(α κ b) " + DA2 + ' (ΣE κ b) ' + DA0 + ' ' + DA1b + ' ' + DA2b))''',
]
i = find('''          SOLVE('rw da1 be',''')
L[i:i + 1] = [
    """          SOLVE('be e0 e1 e2', R(ROWEXP(C0, C1, C0), 'be'), 'e1', '(β κ b) ' + DA0 + ' ' + DA1b + ' ' + DA2b))""",
]
i = find('''          SOLVE('rw da2 ge se',''')
L[i:i + 1] = [
    """          SOLVE('ge se e0 e1 e2', R(ROWEXP(C0, C0, C1), P('ge', 'se')), 'e2', '(γ κ b) (ΣE κ b) ' + DA0 + ' ' + DA1b + ' ' + DA2b))""",
]
s = '\n'.join(L)
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('patched; lines', len(L), 'bytes', len(s.encode()))
