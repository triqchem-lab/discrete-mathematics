#!/usr/bin/env python3
# 339 条 backtracking 条目的树形统计: 最大深度、是否全部叶子 mask = 全路径、叶子数、候选数、重复因子数。
# 用法: bt_stats.py <仓库根>
import sys, os
from collections import Counter
root = sys.argv[1]
sys.path.insert(0, os.path.join(root, 'engineering'))
import wang_cert_check as base
import wang_cert_check_fq as F
F.P = 3
CERT = os.path.join(root, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt')
cert = base.parse_certificate(CERT)
orbits = cert['orbits']
archive = base.load_btp(CERT[:-7] + '.btp')
rows = []
tot_leaves = 0
for o in orbits:
    if o['kind'] != 'backtracking':
        continue
    r = list(F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9))
    pr = base.decode_proof(archive[o['index']])
    minimal = F.build_minimal_fq(r)
    sizes, masks = pr['sizes'], pr['masks']
    assert all((m >> (s - 1)) & 1 for s, m in zip(sizes, masks))
    full = all(m == (1 << s) - 1 for s, m in zip(sizes, masks))
    dimv = 9 - len(r)
    # 路径的最大重复数只在重放时可得; 这里只看 mask 全选时深度里同一候选的重复需要重放, 先不数
    rows.append((o['index'], dimv, o['rank_lower_bound'], len(minimal), len(sizes), max(sizes), full))
    tot_leaves += len(sizes)
print('backtracking 条目 %d, 叶子合计 %d' % (len(rows), tot_leaves))
print('最大深度分布:', sorted(Counter(x[5] for x in rows).items()))
print('mask 全部 = 全路径的条目: %d / %d' % (sum(1 for x in rows if x[6]), len(rows)))
print('  其中最大深度 ≥ 2 的: %d' % sum(1 for x in rows if x[6] and x[5] >= 2))
print('  其中最大深度 ≤ 7（轨道 11 型, L = 10）且 L ≤ 12 的: %d' % sum(1 for x in rows if x[6] and x[2] <= 12))
print('L 的分布(mask 全选):', sorted(Counter(x[2] for x in rows if x[6]).items()))
print('L 的分布(mask 非全选):', sorted(Counter(x[2] for x in rows if not x[6]).items()))
print('条目(全部 mask 全选, 按 L, 深度, 叶子数) 样例:')
for x in sorted(rows, key=lambda y: (y[2], y[5], y[4])):
    if x[6] and x[2] <= 12:
        print('   轨道 %3d: dim %d, L %2d, 候选 %4d, 叶子 %5d, 最大深度 %d' % (x[0], x[1], x[2], x[3], x[4], x[5]))
