#!/usr/bin/env python3
# 轨道的回溯树: 打印候选数、每个叶子的 (路径, mask, 目标轨道, 目标界) 与闭合情况。用法: tree11.py <仓库根> [轨道号]
import sys, os
from collections import Counter
root = sys.argv[1]; idx0 = int(sys.argv[2]) if len(sys.argv) > 2 else 11
sys.path.insert(0, os.path.join(root, 'engineering'))
import wang_cert_check as base
import wang_cert_check_fq as F
F.P = 3
CERT = os.path.join(root, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt')
cert = base.parse_certificate(CERT)
orbits = cert['orbits']
archive = base.load_btp(CERT[:-7] + '.btp')
for o in orbits:
    o['r'] = list(F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9))      # 整数编码的行
    o['r9'] = [tuple(F.digit(v, k) for k in range(9)) for v in o['r']]
index_of = {tuple(o['r9']): o['index'] for o in orbits}
o = [q for q in orbits if q['index'] == idx0][0]
pr = base.decode_proof(archive[idx0])
minimal = F.build_minimal_fq(o['r'])
out = []; pi = [0]
def dfs(max_idx, path):
    p = pi[0]
    size = pr['sizes'][p]
    if len(path) == size:
        mask = pr['masks'][p]
        ext = list(o['r']) + [minimal[path[i]] for i in range(len(path)) if (mask >> i) & 1]
        can = F.canonical_from_witness_fq(ext, pr['queries'][p], pr['stores'][p])
        out.append((tuple(path), mask, index_of.get(tuple(tuple(F.digit(v, k) for k in range(9)) for v in can))))
        pi[0] += 1
        return
    assert len(path) < o['rank_lower_bound'] - 1
    for i in range(max_idx + 1):
        path.append(i); dfs(i, path); path.pop()
dfs(len(minimal) - 1, [])
assert pi[0] == len(pr['sizes'])
print('轨道 %d: 类型 %s, 界 %d, 约束行 %d, 候选 %d, 记录叶子 %d, sizes 计数 %s, popcount 计数 %s' % (
    idx0, o['kind'], o['rank_lower_bound'], len(o['r']), len(minimal), len(pr['sizes']),
    dict(Counter(pr['sizes'])), dict(Counter(bin(m).count('1') for m in pr['masks']))))
c = Counter()
for path, mask, tgt in out:
    c[(len(path), bin(mask).count('1'), orbits[tgt]['kind'], orbits[tgt]['rank_lower_bound'])] += 1
for k, v in sorted(c.items()):
    print('   深度 %d, popcount %d, 目标 %-12s 目标界 %2d : %d 个' % (k[0], k[1], k[2], k[3], v))
bad = [(p, m, t) for p, m, t in out if bin(m).count('1') + orbits[t]['rank_lower_bound'] < o['rank_lower_bound']]
print('   不闭合的叶子: %d' % len(bad))
if len(out) <= 16:
    for path, mask, tgt in out:
        print('     路径', path, 'mask', bin(mask), '→ 目标', tgt, orbits[tgt]['kind'], orbits[tgt]['rank_lower_bound'])
