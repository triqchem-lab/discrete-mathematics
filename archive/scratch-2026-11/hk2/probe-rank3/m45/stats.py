#!/usr/bin/env python3
# 证书 v1 的统计: 每类条目的维数 / 界; degenerate 引用的目标轨道类型; backtracking 树的大小。
# 用法: python3 stats.py <仓库根>   (只读; 不重放大树)
import sys
import os
from collections import Counter, defaultdict

root = sys.argv[1]
sys.path.insert(0, os.path.join(root, 'engineering'))
import wang_cert_check as base            # noqa: E402
import wang_cert_check_fq as F            # noqa: E402

F.P = 3
CERT = os.path.join(root, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt')
cert = base.parse_certificate(CERT)
orbits = cert['orbits']
for o in orbits:
    o['rows'] = F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9)
    o['dim'] = len(o['rows'])
    if o['rank_lower_bound'] is None:
        o['rank_lower_bound'] = 0
assert len(orbits) == 736, len(orbits)
index_of = {tuple(o['rows']): o['index'] for o in orbits}

print('== 每类条目 (维数 = 约束行数) ==')
tab = defaultdict(Counter)
for o in orbits:
    tab[o['kind']][o['dim']] += 1
for k in ('flatten', 'forced', 'degenerate', 'backtracking', 'none'):
    print('%-12s 共 %3d  按维数: %s' % (k, sum(tab[k].values()), dict(sorted(tab[k].items()))))

print('== 界的分布 (按类型) ==')
for k in ('flatten', 'forced', 'degenerate', 'backtracking'):
    c = Counter(o['rank_lower_bound'] for o in orbits if o['kind'] == k)
    print('%-12s %s' % (k, dict(sorted(c.items()))))

print('== degenerate: 引用的目标轨道 (类型, 界) ==')
deg = [o for o in orbits if o['kind'] == 'degenerate']
c = Counter()
gain = Counter()
for o in deg:
    ext = o['rows'] + [o['extra_constraint']]
    r2, rk = F.rref_fq(ext, 9)
    can = F.canonical_from_witness_fq(ext, o['query_elem'], o['store_elem'])
    tgt = index_of[can]
    c[(orbits[tgt]['kind'], orbits[tgt]['rank_lower_bound'], o['rank_lower_bound'])] += 1
    gain[orbits[tgt]['rank_lower_bound'] - o['rank_lower_bound']] += 1
for k, v in sorted(c.items(), key=lambda kv: (-kv[1], str(kv[0]))):
    print('   目标 %-12s 目标界 %2d 本条界 %2d : %d 条' % (k[0], k[1], k[2], v))
print('   目标界 − 本条界 的分布:', dict(sorted(gain.items())))

print('== backtracking: 树的大小 ==')
archive = base.load_btp(CERT[:-7] + '.btp')
assert len(archive) == len(orbits)
bt = [o for o in orbits if o['kind'] == 'backtracking']
rows_out = []
tot = 0
for o in bt:
    pr = base.decode_proof(archive[o['index']])
    n = len(pr['sizes'])
    tot += n
    rows_out.append((n, max(pr['sizes']), o['dim'], o['rank_lower_bound'], o['index'], len(F.build_minimal_fq(o['rows']))))
print('   叶子总数 %d' % tot)
by_dim = defaultdict(list)
for n, depth, d, b, idx, ncand in rows_out:
    by_dim[d].append((n, depth, b, idx, ncand))
for d in sorted(by_dim):
    L = by_dim[d]
    print('   dim %d: %d 条; 叶子数 min %d / 中位 %d / max %d; 最大深度 min %d max %d; 界 %s; 候选数 %d' % (
        d, len(L), min(x[0] for x in L), sorted(x[0] for x in L)[len(L) // 2], max(x[0] for x in L),
        min(x[1] for x in L), max(x[1] for x in L), dict(sorted(Counter(x[2] for x in L).items())), L[0][4]))
rows_out.sort()
print('   最小的 8 棵树 (叶子数, 最大深度, dim, 界, 轨道号, 候选数):')
for x in rows_out[:8]:
    print('     ', x)
