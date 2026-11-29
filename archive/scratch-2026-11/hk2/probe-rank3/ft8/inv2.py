#!/usr/bin/env python3
# F-T8 盘点 2: 轻条目（d 不等于 4、5）的全部叶子 + 重条目的抽样叶子: 目标轨道的 (维度, 技术, 界)、不同目标轨道数、不同叶子子空间数。
# 用法: inv2.py <仓库根> [重条目抽样叶子数]
import sys, os, time
from collections import Counter
root = sys.argv[1]
NSAMP = int(sys.argv[2]) if len(sys.argv) > 2 else 30000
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
def dim_of(o):
    return 9 - len(o['rows'])

def leaves(idx, cap=None):
    """按核对器的 DFS 重放; cap = 最多取多少片叶子 (None = 全部)。返回 [(路径, mask, 目标轨道, 叶子约束行组的规范形)]"""
    o = [q for q in orbits if q['index'] == idx][0]
    rows = list(o['rows'])
    minimal = F.build_minimal_fq(rows)
    pr = base.decode_proof(archive[idx])
    out = []
    pi = [0]
    stop = [False]
    def dfs(max_idx, path):
        if stop[0]:
            return
        p = pi[0]
        size = pr['sizes'][p]
        if len(path) == size:
            mask = pr['masks'][p]
            ext = rows + [minimal[path[i]] for i in range(len(path)) if (mask >> i) & 1]
            can = F.canonical_from_witness_fq(ext, pr['queries'][p], pr['stores'][p])
            out.append((tuple(path), mask, index_of[tuple(can)]['index'], tuple(can)))
            pi[0] += 1
            if cap is not None and len(out) >= cap:
                stop[0] = True
            return
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()
            if stop[0]:
                return
    dfs(len(minimal) - 1, [])
    return out, pi[0], len(pr['sizes'])

t0 = time.time()
print('== 轻条目（d ∉ {4, 5}）的全部叶子 ==')
agg = {}
for d in range(10):
    if d in (4, 5):
        continue
    es = [o for o in orbits if dim_of(o) == d and o['kind'] == 'backtracking']
    if not es:
        continue
    tg = Counter(); orbits_set = set(); sub_set = set(); nl = 0
    for o in es:
        out, done, tot = leaves(o['index'])
        assert done == tot
        for (path, mask, tgt, can) in out:
            t = [q for q in orbits if q['index'] == tgt][0]
            tg[(dim_of(t), t['kind'], t['rank_lower_bound'])] += 1
            orbits_set.add(tgt)
            sub_set.add((o['index'], can))
            nl += 1
    agg[d] = (len(es), nl, len(orbits_set), len(sub_set), dict(sorted(tg.items())))
    print('d=%d: 回溯条目 %d, 叶子 %d, 不同目标轨道 %d, 不同叶子子空间 %d; 目标 (维度, 技术, 界): %s' % (
        d, len(es), nl, len(orbits_set), len(sub_set), dict(sorted(tg.items()))), flush=True)
print('用时 %d 秒' % (time.time() - t0))
print()
print('== 重条目抽样（每条前 %d 片叶子）==' % NSAMP)
for idx in (169, 539, 133, 417):
    o = [q for q in orbits if q['index'] == idx][0]
    t1 = time.time()
    out, done, tot = leaves(idx, cap=NSAMP)
    tg = Counter()
    for (path, mask, tgt, can) in out:
        t = [q for q in orbits if q['index'] == tgt][0]
        tg[(dim_of(t), t['kind'], t['rank_lower_bound'])] += 1
    print('轨道 %d (d=%d, 界 %d): 抽样 %d / %d 片叶子, 不同目标轨道 %d, 不同叶子子空间 %d; 目标 (维度, 技术, 界): %s; 用时 %d 秒' % (
        idx, dim_of(o), o['rank_lower_bound'], len(out), tot, len({x[2] for x in out}), len({x[3] for x in out}), dict(sorted(tg.items())), time.time() - t1), flush=True)
