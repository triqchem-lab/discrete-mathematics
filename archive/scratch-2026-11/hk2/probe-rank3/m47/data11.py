#!/usr/bin/env python3
# 轨道 11 的实例数据。用法: data11.py <仓库根>
#   约束行 → V = 零空间 (2 维); 证书候选 m_i 是陪集代表, 限制到 V 上的泛函是 ω_i,k = <B_k, m_i>;
#   候选 i 的超平面直线 = V ∩ m_i^⊥ = (约束行 + m_i) 的零空间。
import sys, os, itertools
root = sys.argv[1]
sys.path.insert(0, '/tmp/hk2/probe-rank3/m45')
sys.path.insert(0, os.path.join(root, 'engineering'))
import lin3
import wang_cert_check as base
import wang_cert_check_fq as F
F.P = 3
cert = base.parse_certificate(os.path.join(root, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt'))
o = [q for q in cert['orbits'] if q['index'] == 11][0]
rows = list(F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9))
rows9 = [tuple(F.digit(v, k) for k in range(9)) for v in rows]
B = lin3.nullspace(rows9, 9)
def ip(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3
minimal = F.build_minimal_fq(rows)
M9 = [tuple(F.digit(v, k) for k in range(9)) for v in minimal]
W = [tuple(ip(b, m) for b in B) for m in M9]
print('V 的基', B, ' 界', o['rank_lower_bound'], o['kind'])
print('候选在 V 上的泛函 ω', W)
for i, (m, w) in enumerate(zip(M9, W)):
    assert any(w)
    hs = lin3.nullspace([list(w)], len(B))
    assert len(hs) == 1, hs
    h = hs[0]
    vec9 = tuple(sum(h[k] * B[k][j] for k in range(len(B))) % 3 for j in range(9))
    # 与证书的叶子子空间比较: (约束行 + m) 的零空间
    ns = lin3.nullspace(rows9 + [m], 9)
    assert len(ns) == 1 and lin3.canonical(ns[0]) == lin3.canonical(vec9), (i, ns, vec9)
    M = [[sum(h[k] * B[k][3 * r + c] for k in range(len(B))) % 3 for c in range(3)] for r in range(3)]
    Mi = lin3.inv3(M)
    print('候选 %d: ω = %s, 直线 h = %s, <h,ω> = %d, 矩阵 = %s, 秩 %d, 逆 = %s' % (i, w, h, ip(h, w), M, lin3.rank(M, 3), Mi))
    if Mi is not None:
        R = [[sum(Mi[a][b] * M[b][c] for b in range(3)) % 3 for c in range(3)] for a in range(3)]
        assert R == [[1 if a == b else 0 for b in range(3)] for a in range(3)]
# 覆盖表: 非零向量 ∝ 哪条候选
covtab = {}
for a in itertools.product(range(3), repeat=2):
    if not any(a):
        continue
    c = lin3.canonical(a)
    hit = [i for i, w in enumerate(W) if lin3.canonical(w) == c]
    assert len(hit) == 1, (a, hit)
    fz = next(k for k in range(2) if a[k])
    covtab[a] = (hit[0], a[fz] * lin3.INV[W[hit[0]][fz]] % 3)
print('非零向量', len(covtab), '个, 覆盖表', covtab)
