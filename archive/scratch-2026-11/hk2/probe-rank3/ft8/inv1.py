#!/usr/bin/env python3
# F-T8 盘点 1: 按子空间维度的条目数（按技术）、回溯叶子总数、叶子最多的条目、mask 形状。只解码 .btp, 不重放整棵树。
# 用法: inv1.py <仓库根>
import sys, os
from collections import Counter, defaultdict
root = sys.argv[1]
sys.path.insert(0, os.path.join(root, 'engineering'))
import wang_cert_check as base
import wang_cert_check_fq as F
F.P = 3
CERT = os.path.join(root, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt')
orbits = base.parse_certificate(CERT)['orbits']
archive = base.load_btp(CERT[:-7] + '.btp')
for o in orbits:
    o['rows'] = F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9)
    if o['rank_lower_bound'] is None:
        o['rank_lower_bound'] = 0
rows_by_dim = defaultdict(list)
tot = Counter()
for o in orbits:
    d = 9 - len(o['rows'])
    kind, b = o['kind'], o['rank_lower_bound']
    leaves = 0; maxd = 0; full = None; pc = Counter()
    if kind == 'backtracking':
        pr = base.decode_proof(archive[o['index']])
        sizes, masks = pr['sizes'], pr['masks']
        leaves = len(sizes); maxd = max(sizes)
        full = all(m == (1 << s) - 1 for s, m in zip(sizes, masks))
        pc = Counter((s, bin(m).count('1')) for s, m in zip(sizes, masks))
    rows_by_dim[d].append((o['index'], kind, b, leaves, maxd, full, pc))
print('维度: 条目数 (按技术) | 回溯叶子总数 | 其中 mask 全等的条目的叶子数 | 界的分布')
for d in range(0, 10):
    es = rows_by_dim[d]
    kc = Counter(e[1] for e in es)
    lv = sum(e[3] for e in es)
    lvf = sum(e[3] for e in es if e[5])
    bs = sorted(Counter((e[1], e[2]) for e in es).items())
    print('d=%d: %d %s | 叶子 %d (mask 全等的 %d) | %s' % (d, len(es), dict(kc), lv, lvf, bs))
print()
print('叶子最多的 25 条回溯条目: 轨道, 维度, 界, 叶子数, 最大深度, mask 全等, (深度, popcount) 计数')
bt = [(e[3], e, d) for d in range(10) for e in rows_by_dim[d] if e[1] == 'backtracking']
for leaves, e, d in sorted(bt, reverse=True)[:25]:
    print('   轨道 %3d d=%d 界 %2d 叶子 %8d 最大深度 %2d mask 全等 %s %s' % (e[0], d, e[2], leaves, e[4], e[5], dict(sorted(e[6].items()))))
top = sorted(bt, reverse=True)
cum = 0
for k, (leaves, e, d) in enumerate(top, 1):
    cum += leaves
    if k in (1, 3, 10, 20, 30, 50, len(top)):
        print('   前 %d 条占叶子 %d / %d = %.2f%%' % (k, cum, sum(x[0] for x in top), 100.0 * cum / sum(x[0] for x in top)))
