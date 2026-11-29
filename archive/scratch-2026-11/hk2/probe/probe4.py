# 探针第四步（会话级）: 有结构的候选配置。
#   族 A: 9 个矩阵单位 E_ij（秩 1）+ 10 个二元和 E_ij + E_kl（秩 2）  —— Σ 秩 = 29
#         在这个族里, 「8 个点张成 7 维」的子空间多半是坐标型的, 零化子是两个单位张成的平面
#         （证书里 L = 6 或 9 的好类型, 而不是 L = 12 的「正则幂零束」）。
import random
import sys
import time
from collections import Counter

sys.path.insert(0, '/tmp/hk2/probe')
import probe3 as P3

UNITS = [k for k in range(9)]


def unit(k):
    v = [0] * 9
    v[k] = 1
    return tuple(v)


def pair(k, l):
    v = [0] * 9
    v[k] = 1
    v[l] = 1
    return tuple(v)


def config_from_edges(edges):
    pts = [unit(k) for k in UNITS] + [pair(a, b) for a, b in edges]
    assert len(pts) == 19 and len(set(pts)) == 19
    return pts


def report(tool, label, pts, r=19):
    t0 = time.time()
    z, per_dim, viol = tool.config(r, pts)
    sr = sum(P3.P.rank3(p) for p in pts)
    hist = Counter((d, n, l) for d, n, l, _ in viol)
    print('%s: Σ秩 = %d (Δ = %d) | 候选 %d / 违规 %d / 超出 %d | %.2fs' % (label, sr, sr - 27, z[0], z[1], z[2], time.time() - t0))
    print('    逐维 (候选, 违规): ' + ' '.join('d%d:%s' % (d, per_dim[d]) for d in sorted(per_dim) if per_dim[d][0]))
    if viol:
        print('    违规按 (dim, N, L): ' + ' '.join('%s×%d' % (k, c) for k, c in sorted(hist.items())))
    return z, per_dim, viol


if __name__ == '__main__':
    tool = P3.Tool()
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    nrand = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    allpairs = [(a, b) for a in range(9) for b in range(a + 1, 9)]
    # 一个 9 圈 + 1 条弦
    cyc = [(i, (i + 1) % 9) for i in range(9)]
    report(tool, 'A1: 9 圈 + 弦 (0,4)', config_from_edges(cyc + [(0, 4)]), )
    report(tool, 'A2: 9 圈 + 弦 (0,5)', config_from_edges(cyc + [(0, 5)]))
    report(tool, 'A3: 9 圈 + 弦 (0,3)', config_from_edges(cyc + [(0, 3)]))
    # 星形: 0 连 1..8 (8 条) + 2 条
    star = [(0, b) for b in range(1, 9)] + [(1, 2), (3, 4)]
    report(tool, 'A4: 星 + 2 条', config_from_edges(star))
    # 路径: 0-1-2-...-8 (8 条) + 2 条
    path = [(i, i + 1) for i in range(8)] + [(0, 5), (2, 7)]
    report(tool, 'A5: 路径 + 2 条', config_from_edges(path))
    # 随机 10 条边
    best = None
    for trial in range(nrand):
        edges = rng.sample(allpairs, 10)
        z, per_dim, viol = report(tool, 'A%d: 随机 10 条边' % (6 + trial), config_from_edges(edges))
        if best is None or z[1] < best[0]:
            best = (z[1], edges)
    print('随机边里最好: 违规 %d, 边 %s' % best)
