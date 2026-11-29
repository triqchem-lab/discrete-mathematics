#!/usr/bin/env python3
# (a) 深度 1 的 32 条 backtracking 条目: 叶子目标的类型分布; (b) 指向 forced 轨道 (5, 20) 的 degenerate 条目。
import sys
import os
from collections import Counter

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
index_of = {tuple(o['rows']): o['index'] for o in orbits}
archive = base.load_btp(CERT[:-7] + '.btp')


def rows9(v):
    return ''.join(str(F.digit(v, k)) for k in range(9))


print('== (a) 深度 1 的条目: 叶子目标类型 ==')
for o in orbits:
    if o['kind'] != 'backtracking':
        continue
    pr = base.decode_proof(archive[o['index']])
    if max(pr['sizes']) != 1:
        continue
    c = Counter()
    for pi in range(len(pr['sizes'])):
        assert pr['sizes'][pi] == 1 and pr['masks'][pi] == 1
        ext = o['rows'] + [F.build_minimal_fq(o['rows'])[pi]] if False else None
    minimal = F.build_minimal_fq(o['rows'])
    # 深度 1: 第 pi 个记录对应路径 (i), 但 DFS 顺序是 i 从 0 递增, 每个候选一个叶子 ⇒ 记录 pi 对应候选 pi
    assert len(pr['sizes']) == len(minimal)
    tg = []
    for pi in range(len(pr['sizes'])):
        ext = list(o['rows']) + [minimal[pi]]
        can = F.canonical_from_witness_fq(ext, pr['queries'][pi], pr['stores'][pi])
        tgt = index_of[can]
        c[(orbits[tgt]['kind'], orbits[tgt]['rank_lower_bound'])] += 1
        tg.append(tgt)
    print('轨道 %3d dim %d 界 %2d: %s' % (o['index'], o['dim'], o['rank_lower_bound'], dict(sorted(c.items()))))

print('== (b) 目标是 forced 轨道的 degenerate 条目 ==')
for o in orbits:
    if o['kind'] != 'degenerate':
        continue
    ext = o['rows'] + [o['extra_constraint']]
    can = F.canonical_from_witness_fq(ext, o['query_elem'], o['store_elem'])
    tgt = index_of[can]
    if orbits[tgt]['kind'] == 'forced':
        q, s = o['query_elem'], o['store_elem']
        ql, qt = q & 0xFFFF, (q >> 16) & 0xFFFF
        print('轨道 %3d dim %d 界 %2d → 目标轨道 %d (界 %d); 见证 query=(L=%d, τ=%d) store=%d; 单位见证: %s' % (
            o['index'], o['dim'], o['rank_lower_bound'], tgt, orbits[tgt]['rank_lower_bound'], ql, qt, s,
            (ql == F.mat_inv_fq(s)) and qt == 0))
        print('     约束行:', [rows9(v) for v in o['rows']], ' 额外行:', rows9(o['extra_constraint']))
