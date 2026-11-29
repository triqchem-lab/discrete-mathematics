#!/usr/bin/env python3
# F-T8 盘点 3: d = 2、3 的回溯条目逐条: 叶子数、最大深度、mask 是否全等、叶子的目标 (维度, 技术, 界)。按叶子数排序。
# 用法: inv3.py <仓库根>
import sys, os, time
from collections import Counter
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
index_of = {tuple(o['rows']): o for o in orbits}
by = {o['index']: o for o in orbits}
def dim_of(o):
    return 9 - len(o['rows'])
t0 = time.time()
rows_out = []
for o in orbits:
    d = dim_of(o)
    if d not in (2, 3) or o['kind'] != 'backtracking':
        continue
    rows = list(o['rows'])
    minimal = F.build_minimal_fq(rows)
    pr = base.decode_proof(archive[o['index']])
    out = []
    pi = [0]
    def dfs(max_idx, path):
        p = pi[0]
        size = pr['sizes'][p]
        if len(path) == size:
            mask = pr['masks'][p]
            ext = rows + [minimal[path[i]] for i in range(len(path)) if (mask >> i) & 1]
            can = F.canonical_from_witness_fq(ext, pr['queries'][p], pr['stores'][p])
            out.append((tuple(path), mask, index_of[tuple(can)]['index']))
            pi[0] += 1
            return
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()
    dfs(len(minimal) - 1, [])
    assert pi[0] == len(pr['sizes'])
    tg = Counter((dim_of(by[t]), by[t]['kind'], by[t]['rank_lower_bound']) for (_, _, t) in out)
    full = all(m == (1 << len(p)) - 1 for (p, m, _) in out)
    rows_out.append((len(out), o['index'], d, o['rank_lower_bound'], max(len(p) for (p, _, _) in out), full, dict(sorted(tg.items())), len(minimal)))
for (n, idx, d, b, md, full, tg, nc) in sorted(rows_out):
    print('轨道 %3d d=%d 界 %2d 候选 %4d 叶子 %5d 最大深度 %2d mask 全等 %s 目标 %s' % (idx, d, b, nc, n, md, full, tg))
print('用时 %d 秒' % (time.time() - t0))
