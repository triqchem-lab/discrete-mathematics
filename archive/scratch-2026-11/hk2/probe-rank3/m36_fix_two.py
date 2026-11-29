#!/usr/bin/env python3
# 把 two 的最后一步 (sym (sum₂ …)) 换成 refl: 新尾巴与旧尾巴的括号净数相同
import sys
p = sys.argv[1]
L = open(p, encoding='utf-8').read().split('\n')
i = 649
k = L[i].index('(sym (sum₂')
tail = L[i][k:]
net = tail.count('(') - tail.count(')')
assert net < 0, net
L[i] = L[i][:k] + 'refl' + ')' * (-net)
s = '\n'.join(L)
open(p, 'w', encoding='utf-8').write(s)
print(L[i]); print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
