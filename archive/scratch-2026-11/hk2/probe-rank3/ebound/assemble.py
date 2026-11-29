#!/usr/bin/env python3
# 拼装完整的 out_all.txt（736 行）: 余维 ≥ 2 的 732 行 + 三个超平面型 + 全空间（各并行分片取最大）。
# 用法: assemble.py <工作目录> <存档目录>
import os
import sys

W, A = sys.argv[1], sys.argv[2]
lines = {}
for l in open(os.path.join(W, 'out_all.txt'), encoding='utf-8'):
    f = l.split()
    lines[int(f[0])] = list(map(int, f))
for l in open(os.path.join(W, 'out_chk2.txt'), encoding='utf-8'):
    f = l.split()
    if int(f[1]) == 1:
        lines[int(f[0])] = list(map(int, f))          # 余维 1（e_bound2 的校验跑）
for l in open(os.path.join(W, 'out_top.txt'), encoding='utf-8'):
    f = l.split()
    if int(f[1]) == 1:
        old = lines.get(int(f[0]))
        assert old is None or old == list(map(int, f)), ('两个实现对超平面型的结果不一致', f, old)
        lines[int(f[0])] = list(map(int, f))
assert sorted(k for k, v in lines.items() if v[1] == 1) == [732, 733, 734]
# 全空间: 8 个分片
P = 8
d2 = d3 = -1
n = 0
for k in range(P):
    txt = open(os.path.join(W, 'par_%d.txt' % k), encoding='utf-8').read()
    assert 'exit=0' in txt, ('分片未正常结束', k, txt[-200:])
    f = list(map(int, [x for x in txt.split() if x != 'exit=0'][0:11]))
    assert f[0] == 735 and f[1] == 0 and f[3] == 9, f
    assert (f[4], f[5], f[6]) == (338, 8112, 11232), f
    d2 = max(d2, f[7])
    d3 = max(d3, f[8])
    n += 1
assert n == P
dim, mr = 9, 1
E = dim + 3 * mr - 1
if d2 > 0:
    E = max(E, d2 + 5)
if d3 > 0:
    E = max(E, d3 + 8)
lines[735] = [735, 0, 17, dim, 338, 8112, 11232, d2, d3, E, mr]
out = [lines[i] for i in range(736)]
with open(os.path.join(A, 'out_all.txt'), 'w', encoding='utf-8') as fh:
    for f in out:
        fh.write(' '.join(map(str, f)) + '\n')
from collections import Counter
agg = Counter()
for f in out:
    agg[(f[1], f[2], f[9])] += 1
with open(os.path.join(A, 'agg_all.txt'), 'w', encoding='utf-8') as fh:
    for k in sorted(agg):
        fh.write('codim %d bound %d : E %d × %d\n' % (k[0], k[1], k[2], agg[k]))
print('全空间: d2 = %d, d3 = %d, E = %d' % (d2, d3, E))
print('余维 0/1/2: ' + '; '.join('codim %d bound %d → E %d ×%d' % (k[0], k[1], k[2], agg[k]) for k in sorted(agg) if k[0] <= 2))
