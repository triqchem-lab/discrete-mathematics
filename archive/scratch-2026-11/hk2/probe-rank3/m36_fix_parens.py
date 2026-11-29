#!/usr/bin/env python3
# M36: 三处多余的右括号（按字符计数定位）
import sys
p = sys.argv[1]
L = open(p, encoding='utf-8').read().split('\n')
def trim(lineno, k, must_contain):
    line = L[lineno - 1]
    assert must_contain in line, (lineno, line)
    assert line.endswith(')' * k), (lineno, line[-10:])
    L[lineno - 1] = line[:-k]
trim(271, 1, '(sumFin-scale k (λ p → sumFin (λ q → ((u (p , q)) ⊗ (c (p , q)))')
trim(373, 2, '(basis-pick a₀ i₀ j₀)')
trim(646, 1, '(Db y z)')
s = '\n'.join(L)
with open(p, 'w', encoding='utf-8') as fh:
    fh.write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
