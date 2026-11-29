#!/usr/bin/env python3
# F-T8c 盘点: d ≥ 6 的 102 条条目。每条: 候选数 N、叶子数、内部节点数、不同叶子子空间（块）及其维度 / 目标轨道（维度、技术、界）、
# 块用到的候选数之和 Σs、mask 格数分布、有转置的块数、落到「还没进内核的目标」的块数。
# 用法: inv_d6.py <仓库根>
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
    o['r9'] = [tuple(F.digit(v, k) for k in range(9)) for v in o['r']]
    if o['rank_lower_bound'] is None:
        o['rank_lower_bound'] = 0
    o['d'] = 9 - len(o['r'])
BY = {o['index']: o for o in orbits}
INDEX_OF = {tuple(o['r']): o for o in orbits}


def r9(v):
    return tuple(F.digit(v, k) for k in range(9))


def in_kernel(o):
    """这条的界是否已在内核里: d ≤ 3 的全部在; d ≥ 4 的不在"""
    return o['d'] <= 3


t0 = time.time()
tot = Counter()
by_d = {}
tgt_dims = Counter()
blocked_entries = []
rows_out = []
for o in sorted(orbits, key=lambda q: q['index']):
    d = o['d']
    if d < 6:
        continue
    idx, kind, L = o['index'], o['kind'], o['rank_lower_bound']
    tot[(d, kind)] += 1
    if kind == 'degenerate':
        ext = o['r'] + [o['extra_constraint']]
        t = INDEX_OF[tuple(F.canonical_from_witness_fq(ext, o['query_elem'], o['store_elem']))]
        tgt_dims[(d, kind, t['d'], t['kind'], t['rank_lower_bound'])] += 1
        rows_out.append((idx, d, kind, L, 'degenerate', 1, t['index'], t['d'], t['kind'], t['rank_lower_bound'], in_kernel(t)))
        if not in_kernel(t):
            blocked_entries.append((idx, d, kind, '目标 d=%d 轨道 %d' % (t['d'], t['index'])))
        continue
    if kind != 'backtracking':
        tot[(d, kind, 'OTHER')] += 1
        continue
    rows = list(o['r'])
    minimal = F.build_minimal_fq(rows)
    N = len(minimal)
    min9 = [r9(v) for v in minimal]
    B = lin3.nullspace(o['r9'], 9)
    Wf = [tuple(sum(b[t] * m[t] for t in range(9)) % 3 for b in B) for m in min9]       # 候选限制到 V 上的泛函
    assert len({lin3.canonical(w) for w in Wf}) == N, (idx, '候选不是两两不成比例')
    pr = base.decode_proof(archive[idx])
    leaves = []
    nodes = 0
    pi = [0]

    def dfs(max_idx, path):
        global nodes
        p = pi[0]
        n = len(path)
        if n == pr['sizes'][p]:
            mask = pr['masks'][p]
            pos = [q for q in range(n) if (mask >> q) & 1]
            leaves.append((tuple(path), tuple(pos), p))
            pi[0] += 1
            return
        nodes[0] += 1
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    nodes = [0]
    dfs(N - 1, [])
    assert pi[0] == len(pr['sizes'])
    blocks = {}
    popc = Counter()
    for (path, pos, p) in leaves:
        popc[len(pos)] += 1
        ext = rows + [minimal[path[q]] for q in pos]
        ext9 = [r9(v) for v in ext]
        key = tuple(tuple(r) for r in lin3.rref(ext9, 9)[0][:lin3.rank(ext9, 9)])
        if key in blocks:
            blocks[key]['leaves'] += 1
            blocks[key]['cands'] |= {path[q] for q in pos}
            continue
        t = INDEX_OF[tuple(F.canonical_from_witness_fq(ext, pr['queries'][p], pr['stores'][p]))]
        dim = 9 - lin3.rank(ext9, 9)
        blocks[key] = dict(leaves=1, tgt=t['index'], tdim=t['d'], tkind=t['kind'], tb=t['rank_lower_bound'], dim=dim,
                           cands={path[q] for q in pos}, qt=bool((pr['queries'][p] >> 16) & 0xFFFF), ok=in_kernel(t))
    nb = len(blocks)
    sum_s = sum(len(bk['cands']) for bk in blocks.values())
    nqt = sum(bk['qt'] for bk in blocks.values())
    nok = sum(not bk['ok'] for bk in blocks.values())
    for bk in blocks.values():
        tgt_dims[(d, 'bt-leaf', bk['tdim'], bk['tkind'], bk['tb'], bk['ok'])] += 1
    if nok:
        blocked_entries.append((idx, d, kind, '%d / %d 个块的目标不在内核' % (nok, nb)))
    rows_out.append((idx, d, kind, L, 'backtracking', N, len(leaves), nodes[0], nb, sum_s, nqt, nok, dict(sorted(popc.items())), L))
    agg = by_d.setdefault(d, Counter())
    agg['entries'] += 1
    agg['leaves'] += len(leaves)
    agg['nodes'] += nodes[0]
    agg['blocks'] += nb
    agg['sum_s'] += sum_s
    agg['nqt'] += nqt
    agg['nok'] += nok
    agg['blocked_entries'] += bool(nok)
print('用时 %d 秒' % (time.time() - t0))
print('== 条目数（按 (d, kind)）==', sorted(tot.items()))
print('== 按 d 汇总（回溯条目）==')
for d in sorted(by_d):
    print('  d=%d: %s' % (d, dict(by_d[d])))
print('== 目标的（d, 来源, 目标维度, 目标技术, 目标界, 在内核）→ 块数 ==')
for k, v in sorted(tgt_dims.items()):
    print('  ', k, v)
print('== 目标不在内核的条目 %d 条 ==' % len(blocked_entries))
bc = Counter((b[1], b[2]) for b in blocked_entries)
print('   按 (d, kind):', sorted(bc.items()))
for b in blocked_entries[:60]:
    print('   ', b)
print('== 回溯条目明细 ==')
for r in rows_out:
    if r[4] == 'backtracking':
        print('   轨道 %3d d=%d 界 %2d: 候选 %5d, 叶子 %6d, 节点 %6d, 块 %3d, Σs %5d, 有转置 %2d, 目标不在内核的块 %3d, popcount %s' % (
            r[0], r[1], r[3], r[5], r[6], r[7], r[8], r[9], r[10], r[11], r[12]))
