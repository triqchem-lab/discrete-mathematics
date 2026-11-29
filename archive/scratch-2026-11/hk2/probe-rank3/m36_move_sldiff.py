#!/usr/bin/env python3
# 把 SL-diff 块挪到 SL-cong 之后（Agda 不允许前向引用）
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
a = s.index('-- 切片对系数向量的差分: SL (A + 2·B)')
b = s.index('-- 鸽笼: Φ 单射')
blk = s[a:b]
assert 'SL-diff A B y z =' in blk and blk.count('\n') < 12, blk
s = s[:a] + s[b:]
m = 'SL-cong A B y z h = sumFin-cong (λ i → sumFin-cong (λ j → cong (λ v → v ⊗ (mm 3 (i , j) y z)) (h i j)))\n'
assert s.count(m) == 1
s = s.replace(m, m + '\n' + blk.rstrip('\n') + '\n')
with open(p, 'w', encoding='utf-8') as fh:
    fh.write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
