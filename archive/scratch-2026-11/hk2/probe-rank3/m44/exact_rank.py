#!/usr/bin/env python3
# 轨道 20 与轨道 5 上的张量的显式分解: 逐点对账。用法: python3 exact_rank.py <仓库根>
import itertools
import os
import sys

root = sys.argv[1]
sys.path.insert(0, os.path.join(root, 'engineering'))
import oracle_matrix_subspace_gf3 as S          # noqa: E402
H = S.H


def terms_from_basis(basis):
    """basis: 每个基矩阵给一张秩 1 分解表 [(系数, u, v)], 基矩阵 = Σ 系数·e_u e_vᵀ。
    parts 的三元组是 (系数, 行 u, 列 v)。张量的第 k 块（Y、Z 的第 k 列）配 (系数·e_j, E(v, k), E(u, k))。"""
    out = []
    for j, parts in enumerate(basis):
        for (s, u, v) in parts:
            a = [0, 0, 0]
            a[j] = s
            for k in range(3):
                out.append((tuple(a[:len(basis)]), H.eye(v, k), H.eye(u, k)))
    return out


def check(name, t, terms, dim):
    bad = 0
    n = 0
    for c in itertools.product(range(3), repeat=dim):
        for y in H.POS3:
            for z in H.POS3:
                s = 0
                for a, b, g in terms:
                    s += sum(a[j] * c[j] for j in range(dim)) * H.ent(b, y[0], y[1]) * H.ent(g, z[0], z[1])
                n += 1
                bad += s % 3 != sum(c[j] * t(j, y, z) for j in range(dim)) % 3
    # 三张表里的每一项都必须真的用上: 去掉任何一项都会失配（不是凑数的零项）
    dead = 0
    for i in range(len(terms)):
        rest = terms[:i] + terms[i + 1:]
        ok = True
        for c in ((0, 1) + (0,) * (dim - 2), (1, 0) + (0,) * (dim - 2), tuple([1] * dim), tuple([2] * dim)):
            for y in H.POS3:
                for z in H.POS3:
                    s = sum(sum(a[j] * c[j] for j in range(dim)) * H.ent(b, y[0], y[1]) * H.ent(g, z[0], z[1]) for a, b, g in rest)
                    if s % 3 != sum(c[j] * t(j, y, z) for j in range(dim)) % 3:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                break
        dead += ok
    print('%s: 项数 %d, 逐点失配 %d / %d 点; 抽掉某一项仍能拼出的项数 %d' % (name, len(terms), bad, n, dead))
    return bad, dead


E = H.eye
# 轨道 20: V₂₀ = span{E₁₂ + 2·E₂₀, E₂₁, E₂₂}
basis20 = [[(1, 1, 2), (2, 2, 0)], [(1, 2, 1)], [(1, 2, 2)]]
t20 = terms_from_basis(basis20)
b20, d20 = check('T₂₀', S.t20, t20, 3)
# 轨道 5: V₅ = span{E₁₂ + 2·E₂₁, E₂₂}
basis5 = [[(1, 1, 2), (2, 2, 1)], [(1, 2, 2)]]
t5 = terms_from_basis(basis5)
b5, d5 = check('T₅', S.t5, t5, 2)
assert b20 == 0 and b5 == 0 and d20 == 0 and d5 == 0
# 张成 V₂₀ 的秩 1 矩阵最少个数 = 4: V₂₀ 里秩 1 的元素恰是 c₀ = 0 的 8 个（同一个 2 维平面）, 所以 3 个秩 1 矩阵张不成
r1 = [tuple((a * S.V20[0][k] + b * S.V20[1][k] + c * S.V20[2][k]) % 3 for k in range(9))
      for a in range(3) for b in range(3) for c in range(3) if (a, b, c) != (0, 0, 0)]
r1 = [M for M in r1 if S.rank_of(M) == 1]
print('V₂₀ 里秩 1 的元素 %d 个, 是否全在 c₀ = 0 的平面上: %s' % (len(r1), all(M[5] == 0 and M[6] == 0 for M in r1)))
r1 = [tuple((a * S.V5[0][k] + b * S.V5[1][k]) % 3 for k in range(9)) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
r1 = [M for M in r1 if S.rank_of(M) == 1]
print('V₅ 里秩 1 的元素 %d 个, 是否全在 c₀ = 0 的直线上: %s' % (len(r1), all(M[5] == 0 and M[7] == 0 for M in r1)))
# Laderman 的 23 项限制到 V₂₀ 之后还剩几项（首因子限制到 V₂₀ 上为零的项消失）
A, B, C, _ = S.C.laderman()
first = [H.as_mat9(M) for M in A]
alive = [i for i, M in enumerate(first) if any(H.dot3(M, S.V20[j]) != 0 for j in range(3))]
print('Laderman 23 项限制到 V₂₀ 后首因子不为零的项数 %d' % len(alive))
