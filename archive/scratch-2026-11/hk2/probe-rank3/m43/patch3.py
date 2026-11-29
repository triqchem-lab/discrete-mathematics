p = '/tmp/hk2/probe-rank3/m43/gen_m43.py'
L = open(p, encoding='utf-8').read().split('\n')


def find(prefix):
    idx = [i for i in range(len(L)) if L[i].startswith(prefix)]
    assert len(idx) == 1, (prefix, idx)
    return idx[0]


# st₀–st₂: 对 k 求和、b 固定, sumFin-δ 要的形式正是 δc b k（固定指标在前）—— 不需要 δc-sym, 直接一条求解器
i = find("ST_STMT = [TP(TA('(δc k b)'")
assert "(δc k b)'" in L[i] or "(δc k b)" in L[i], L[i]
L[i] = L[i].replace("(δc k b)", "(δc b k)")
i0 = find("ST0 = TR(CG(")
i1 = find("FILE = r'''")
# i0..i1-1 是 ST0/ST1/ST2（含空行）
blk = '\n'.join(L[i0:i1])
assert blk.count('ST0 = ') == 1 and blk.count('ST1 = ') == 1 and blk.count('ST2 = ') == 1, blk
new = r'''ST0 = SOLVE("a' r rw d e",
         R("a'", P(R('r', 'rw'), ':- ' + R(R('d', C1), 'e'))),
         P(R('r', R('rw', "a'")), R('d', ':- ' + R("a'", 'e'))),
         "(α κ k) (δc b k) " + RF0 + ' ' + DA2 + ' ' + Ebk)
ST1 = SOLVE('be r rw', R('be', R('r', 'rw')), R('r', R('rw', 'be')), '(β κ k) (δc b k) ' + RF1)
ST2 = SOLVE('ge se r rw', R(P('ge', 'se'), R('r', 'rw')), R('r', R('rw', P('ge', 'se'))),
            '(γ κ k) (ΣE κ k) (δc b k) ' + RF2)

'''
L[i0:i1] = new.split('\n')[:-1]
s = '\n'.join(L)
for a, b in (("'(sumFin-add (λ k → (δc k b) ⊗ (' + RF0", "'(sumFin-add (λ k → (δc b k) ⊗ (' + RF0"),
             ("  -- 一项: δ 换成 δc k b, 提出公因子\n", "  -- 一项: 提出公因子（δc b k 的固定指标在前, 正是 sumFin-δ 要的形式）\n")):
    assert s.count(a) == 1, (a, s.count(a))
    s = s.replace(a, b)
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok; lines', len(L), 'bytes', len(s.encode()))
