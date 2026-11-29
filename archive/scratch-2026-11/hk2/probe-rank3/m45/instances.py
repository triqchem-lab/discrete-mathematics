#!/usr/bin/env python3
# 实例的数值侧: 轨道 28 / 63 (深度 1)、11 (一般树)、19 / 22 (degenerate)。
import sys
import os
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lin3                                    # noqa: E402

root = sys.argv[1]
sys.path.insert(0, os.path.join(root, 'engineering'))
import wang_cert_check as base                 # noqa: E402
import wang_cert_check_fq as F                 # noqa: E402

F.P = 3
CERT = os.path.join(root, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt')
cert = base.parse_certificate(CERT)
orbits = cert['orbits']
for o in orbits:
    o['rows'] = [tuple(F.digit(v, k) for k in range(9)) for v in F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9)]
    o['dim'] = len(o['rows'])
    o['bound'] = o['rank_lower_bound'] or 0


def s9(v):
    return ''.join(map(str, v))


def flatten_bound(hb):
    """H (基 hb: e 个 3×3 矩阵, 行主序 9 位) 的 y-展平界: 堆叠 (3e × 3) 矩阵的秩 · 3 (当秩 = 3 时 9; 否则是别的, 只对直线有意义)"""
    stack = [[b[3 * i + j] for j in range(3)] for b in hb for i in range(3)]
    return rank_of(stack)


def rank_of(stack):
    return lin3.rank(stack, 3)


for idx in (28, 63, 11, 19, 22):
    o = orbits[idx]
    B = lin3.nullspace(o['rows'], 9)
    print('轨道 %d: %d 条约束, 界 %d; V 的基 (%d 个): %s' % (idx, o['dim'], o['bound'], len(B), [s9(b) for b in B]))
    H = lin3.hyperplanes(B)
    info = Counter()
    for w, hb in H:
        stack = [[b[3 * i + j] for j in range(3)] for b in hb for i in range(3)]
        info[lin3.rank(stack, 3)] += 1
    print('   超平面 %d 个; (堆叠矩阵的秩) 分布: %s' % (len(H), dict(info)))
    if idx in (28, 63):
        for w, hb in H:
            print('     ω=%s  H 的基: %s' % (''.join(map(str, w)), [s9(b) for b in hb]))
    if idx == 11:
        for w, hb in H:
            A = hb[0]
            M = [[A[3 * i + j] for j in range(3)] for i in range(3)]
            print('     ω=%s  直线的生成元 %s  秩 %d' % (''.join(map(str, w)), s9(A), lin3.rank(M, 3)))
