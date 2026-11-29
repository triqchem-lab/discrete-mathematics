#!/usr/bin/env python3
# F-T8c 盘点 2（快版）: 要闭合 d ≥ 6 的 102 条, 传递地需要哪些 d = 4、5 的条目, 它们的回溯树一共有多少片叶子。
# 快在哪里: 每片叶子只算它的子空间在 V 的坐标里的规范形（d ≤ 5 列的小 RREF）, 每个不同的叶子子空间只做一次见证规范化。
# 用法: inv_d6_closure2.py <仓库根>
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
T0 = time.time()


def targets(idx):
    """一条条目的全部目标轨道（去重）与叶子数、不同叶子子空间数、内部节点数"""
    o = BY[idx]
    if o['kind'] == 'degenerate':
        ext = o['r'] + [o['extra_constraint']]
        return {INDEX_OF[tuple(F.canonical_from_witness_fq(ext, o['query_elem'], o['store_elem']))]['index']}, 0, 1, 0
    assert o['kind'] == 'backtracking', (idx, o['kind'])
    rows = list(o['r'])
    rows9 = [tuple(F.digit(v, k) for k in range(9)) for v in rows]
    B = lin3.nullspace(rows9, 9)
    d = len(B)
    minimal = F.build_minimal_fq(rows)
    Wf = [tuple(sum(b[t] * F.digit(m, t) for t in range(9)) % 3 for b in B) for m in minimal]
    pr = base.decode_proof(archive[idx])
    subs = {}
    pi = [0]
    nodes = [0]

    def dfs(max_idx, path):
        p = pi[0]
        n = len(path)
        if n == pr['sizes'][p]:
            mask = pr['masks'][p]
            pos = [q for q in range(n) if (mask >> q) & 1]
            rn = [list(Wf[path[q]]) for q in pos]
            rk = lin3.rank(rn, d)
            key = tuple(tuple(r) for r in lin3.rref(rn, d)[0][:rk])
            if key not in subs:
                subs[key] = (rows + [minimal[path[q]] for q in pos], pr['queries'][p], pr['stores'][p])
            pi[0] += 1
            return
        nodes[0] += 1
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(len(minimal) - 1, [])
    assert pi[0] == len(pr['sizes'])
    tg = {INDEX_OF[tuple(F.canonical_from_witness_fq(ext, q, s))]['index'] for (ext, q, s) in subs.values()}
    return tg, pi[0], len(subs), nodes[0]


CACHE = {}


def tc(idx):
    if idx not in CACHE:
        o = BY[idx]
        print('   开始 轨道 %d (d=%d, %s, 界 %d); 用时 %d 秒' % (idx, o['d'], o['kind'], o['rank_lower_bound'], time.time() - T0), flush=True)
        tg, nl, ns, nn = targets(idx)
        CACHE[idx] = (tg, nl, ns, nn)
        print('   完成 轨道 %d (d=%d, %s): %d 个目标, 叶子 %d, 不同叶子子空间 %d, 节点 %d; 用时 %d 秒' % (
            idx, o['d'], o['kind'], len(tg), nl, ns, nn, time.time() - T0), flush=True)
    return CACHE[idx]


def closure(dmin):
    need = {}
    frontier = sorted(o['index'] for o in orbits if o['d'] >= dmin)
    while frontier:
        nxt = []
        for idx in frontier:
            if idx in need:
                continue
            o = BY[idx]
            tg, nl, ns, nn = tc(idx)
            need[idx] = (o['d'], o['kind'], o['rank_lower_bound'], nl, ns, nn)
            nxt += [t for t in tg if BY[t]['d'] >= 4 and t not in need]
        frontier = nxt
    return need


need = closure(6)
print('用时 %d 秒' % (time.time() - T0))
print('要闭合 d ≥ 6 的 %d 条, 传递地需要 d = 4、5 的条目:' % len([o for o in orbits if o['d'] >= 6]))
tot = 0
totsub = 0
for d in (5, 4):
    es = {i: v for i, v in need.items() if v[0] == d}
    bt = {i: v for i, v in es.items() if v[1] == 'backtracking'}
    lv = sum(v[3] for v in bt.values())
    tot += lv
    totsub += sum(v[4] for v in bt.values())
    L = Counter((v[1], v[2]) for v in es.values())
    print('  d=%d: %d 条（backtracking %d, degenerate %d）; backtracking 的叶子合计 %d, 不同叶子子空间合计 %d, 节点合计 %d; (kind, 界) 计数 %s' % (
        d, len(es), len(bt), len(es) - len(bt), lv, sum(v[4] for v in bt.values()), sum(v[5] for v in bt.values()), sorted(L.items())))
    allbt = [o for o in orbits if o['d'] == d and o['kind'] == 'backtracking']
    alldeg = [o for o in orbits if o['d'] == d and o['kind'] == 'degenerate']
    print('       （这一维一共 %d 条: backtracking %d, degenerate %d）' % (len(allbt) + len(alldeg), len(allbt), len(alldeg)))
print('  d = 4、5 的回溯叶子合计 %d 片, 不同叶子子空间合计 %d' % (tot, totsub))
print('  按 PROVEN §三十九 的读数（每片叶子约 0.84 KB、约 29 毫秒）: 源码约 %.1f GB, 编译约 %.0f 小时 [线性外推]' % (
    tot * 0.84 / 1000, tot * 0.029 / 3600))
big = sorted(((v[3], v[4], i, v[0]) for i, v in need.items() if v[0] in (4, 5) and v[1] == 'backtracking'), reverse=True)
print('  叶子最多的 12 条 (叶子, 不同子空间, 轨道, d):', big[:12])
print('  叶子数分布: ≥ 10 万 %d 条, 1 万–10 万 %d 条, 1 千–1 万 %d 条, < 1 千 %d 条' % (
    sum(1 for b in big if b[0] >= 100000), sum(1 for b in big if 10000 <= b[0] < 100000),
    sum(1 for b in big if 1000 <= b[0] < 10000), sum(1 for b in big if b[0] < 1000)))
for top in (9, 8, 7):
    need2 = closure(top)
    cnt = Counter(v[0] for v in need2.values() if v[0] in (4, 5))
    lv = sum(v[3] for v in need2.values() if v[0] in (4, 5))
    print('  只闭合 d ≥ %d（%d 条）: 需要 d = 4、5 的 %s 条, 回溯叶子 %d' % (top, len([o for o in orbits if o['d'] >= top]), dict(sorted(cnt.items())), lv))
