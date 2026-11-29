#!/usr/bin/env python3
# F-T8c 盘点 2: 要闭合 d ≥ 6 的 102 条, 传递地需要哪些 d = 4、5 的条目, 它们的回溯树一共有多少片叶子。
# 依赖: backtracking 条目 → 每个不同叶子子空间的目标轨道; degenerate 条目 → 加一条约束后的目标轨道。目标的维度严格更小, 所以按 d 从高到低 BFS。
# 用法: inv_d6_closure.py <仓库根>
import sys, os, time
from collections import Counter
root = sys.argv[1]
sys.path.insert(0, '/tmp/hk2/probe-rank3/m45')
sys.path.insert(0, os.path.join(root, 'engineering'))
import lin3
import wang_cert_check as base
import wang_cert_check_fq as F
F.P = 3
CERT = os.path.join(root, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt')
orbits = base.parse_certificate(CERT)['orbits']
archive = base.load_btp(CERT[:-7] + '.btp')
for o in orbits:
    o['r'] = list(F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9))
    if o['rank_lower_bound'] is None:
        o['rank_lower_bound'] = 0
    o['d'] = 9 - len(o['r'])
BY = {o['index']: o for o in orbits}
INDEX_OF = {tuple(o['r']): o for o in orbits}


def r9(v):
    return tuple(F.digit(v, k) for k in range(9))


def targets(idx):
    """一条条目的全部目标轨道（去重）与叶子数。返回 (目标集合, 叶子数)"""
    o = BY[idx]
    if o['kind'] == 'degenerate':
        ext = o['r'] + [o['extra_constraint']]
        return {INDEX_OF[tuple(F.canonical_from_witness_fq(ext, o['query_elem'], o['store_elem']))]['index']}, 0
    assert o['kind'] == 'backtracking', (idx, o['kind'])
    rows = list(o['r'])
    minimal = F.build_minimal_fq(rows)
    pr = base.decode_proof(archive[idx])
    tg = {}
    pi = [0]

    def dfs(max_idx, path):
        p = pi[0]
        n = len(path)
        if n == pr['sizes'][p]:
            mask = pr['masks'][p]
            ext = rows + [minimal[path[i]] for i in range(n) if (mask >> i) & 1]
            t = INDEX_OF[tuple(F.canonical_from_witness_fq(ext, pr['queries'][p], pr['stores'][p]))]['index']
            tg[t] = tg.get(t, 0) + 1
            pi[0] += 1
            return
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(len(minimal) - 1, [])
    assert pi[0] == len(pr['sizes'])
    return set(tg), pi[0]


t0 = time.time()
CACHE = {}


def targets_cached(idx):
    if idx not in CACHE:
        CACHE[idx] = targets(idx)
        o = BY[idx]
        print('   重放 轨道 %d (d=%d, %s): %d 个目标, %d 片叶子; 用时 %d 秒' % (idx, o['d'], o['kind'], len(CACHE[idx][0]), CACHE[idx][1], time.time() - t0), flush=True)
    return CACHE[idx]


start = sorted(o['index'] for o in orbits if o['d'] >= 6)
need = {}                                               # 轨道 → (d, kind, 界, 叶子数)
frontier = list(start)
while frontier:
    nxt = []
    for idx in frontier:
        if idx in need:
            continue
        o = BY[idx]
        tg, nl = targets_cached(idx)
        need[idx] = (o['d'], o['kind'], o['rank_lower_bound'], nl)
        for t in tg:
            if BY[t]['d'] >= 4 and t not in need:       # d ≤ 3 的已在内核
                nxt.append(t)
    frontier = nxt
print('用时 %d 秒' % (time.time() - t0))
by = {}
for idx, (d, kind, L, nl) in need.items():
    if d <= 3:
        continue
    a = by.setdefault(d, {'n': 0, 'bt': 0, 'deg': 0, 'leaves': 0, 'L': Counter()})
    a['n'] += 1
    a['bt' if kind == 'backtracking' else 'deg'] += 1
    a['leaves'] += nl
    a['L'][(kind, L)] += 1
print('要闭合 d ≥ 6 的 %d 条, 传递地需要 d = 4、5 的条目:' % len(start))
tot = 0
for d in sorted(by):
    a = by[d]
    tot += a['leaves']
    print('  d=%d: %d 条（backtracking %d, degenerate %d）, 回溯叶子合计 %d; (kind, 界) 计数 %s' % (
        d, a['n'], a['bt'], a['deg'], a['leaves'], sorted(a['L'].items())))
print('  d = 4、5 的回溯叶子合计 %d 片; 全部 d = 4、5 的回溯叶子是 18707816 片' % tot)
print('  按 PROVEN §三十九 的读数（每片叶子约 0.84 KB、约 29 毫秒）: 源码约 %.1f GB, 编译约 %.0f 小时 [线性外推]' % (
    tot * 0.84 / 1000, tot * 0.029 / 3600))
# 只闭合到某一层各需要多少
for top in (9, 8, 7, 6):
    sub = sorted(o['index'] for o in orbits if o['d'] >= top)
    need2 = {}
    fr = list(sub)
    while fr:
        nxt = []
        for idx in fr:
            if idx in need2:
                continue
            o = BY[idx]
            tg, nl = targets_cached(idx)
            need2[idx] = (o['d'], nl)
            for t in tg:
                if BY[t]['d'] >= 4 and t not in need2:
                    nxt.append(t)
    lv = sum(nl for idx, (d, nl) in need2.items() if d in (4, 5))
    cnt = Counter(d for idx, (d, nl) in need2.items() if d in (4, 5))
    print('  只闭合 d ≥ %d（%d 条）: 需要 d = 4、5 的 %s 条, 回溯叶子 %d' % (top, len(sub), dict(sorted(cnt.items())), lv))
