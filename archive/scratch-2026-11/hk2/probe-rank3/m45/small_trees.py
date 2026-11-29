#!/usr/bin/env python3
# 重放小树: 打印每个叶子的 (深度, mask, 目标轨道号 / 类型 / 界)。用法: python3 small_trees.py <仓库根>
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
archive = base.load_btp(CERT[:-7] + '.btp')
index_of = {tuple(o['rows']): o['index'] for o in orbits}


def leaves_of(o):
    """重放 DFS, 返回叶子表 [(路径下标, mask, 目标轨道号)]"""
    pr = base.decode_proof(archive[o['index']])
    minimal = F.build_minimal_fq(o['rows'])
    out = []
    proof_index = [0]

    def dfs(max_idx, path):
        pi = proof_index[0]
        size = pr['sizes'][pi]
        if len(path) == size:
            mask = pr['masks'][pi]
            ext = list(o['rows']) + [minimal[path[i]] for i in range(len(path)) if (mask >> i) & 1]
            can = F.canonical_from_witness_fq(ext, pr['queries'][pi], pr['stores'][pi])
            tgt = index_of.get(can)
            out.append((tuple(path), mask, tgt))
            proof_index[0] += 1
            return
        assert len(path) < o['rank_lower_bound'] - 1
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(len(minimal) - 1, [])
    assert proof_index[0] == len(pr['sizes'])
    return pr, minimal, out


def show(idx, verbose=True):
    o = orbits[idx]
    pr, minimal, lv = leaves_of(o)
    print('轨道 %d: dim %d, 界 %d, 候选 %d, 叶子 %d' % (idx, o['dim'], o['rank_lower_bound'], len(minimal), len(lv)))
    c = Counter()
    for path, mask, tgt in lv:
        pc = bin(mask).count('1')
        c[(len(path), pc, orbits[tgt]['kind'], orbits[tgt]['rank_lower_bound'])] += 1
    for k, v in sorted(c.items()):
        print('   深度 %d, popcount %d, 目标 %-12s 目标界 %2d : %d 个' % (k[0], k[1], k[2], k[3], v))
    bad = [(p, m, t) for p, m, t in lv if bin(m).count('1') + orbits[t]['rank_lower_bound'] < o['rank_lower_bound']]
    print('   不闭合的叶子: %d' % len(bad))
    if verbose and len(lv) <= 16:
        for path, mask, tgt in lv:
            print('     路径', path, 'mask', bin(mask), '→ 目标', tgt, orbits[tgt]['kind'], orbits[tgt]['rank_lower_bound'])
    return pr, minimal, lv


print('== 所有最大深度为 1 的 backtracking 条目 ==')
d1 = []
for o in orbits:
    if o['kind'] == 'backtracking':
        pr = base.decode_proof(archive[o['index']])
        if max(pr['sizes']) == 1:
            d1.append((o['index'], o['dim'], o['rank_lower_bound'], len(pr['sizes']), len(F.build_minimal_fq(o['rows']))))
for x in d1:
    print('   轨道 %d: dim %d 界 %d 叶子 %d 候选 %d' % x)
print('共 %d 条' % len(d1))
print()
for idx in (11, 14):
    show(idx)
    print()
# 轨道 11 的约束行
for idx in (11, 24):
    o = orbits[idx]
    print('轨道 %d 的约束行 (9 位三进制, 行主序):' % idx, [''.join(map(str, [F.digit(v, k) for k in range(9)])) for v in o['rows']])
