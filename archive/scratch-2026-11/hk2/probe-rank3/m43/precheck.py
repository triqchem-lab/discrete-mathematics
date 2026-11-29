#!/usr/bin/env python3
# 轨道 20 的数值预检（零第三方依赖）。用法: python3 precheck.py <仓库根>
import itertools
import os
import sys

root = sys.argv[1]
sys.path.insert(0, os.path.join(root, 'engineering'))
import oracle_matrix_subspace_gf3 as S          # noqa: E402  (H / O / zrank / rank_of)
H, O = S.H, S.O
zrank, rank_of = S.zrank, S.rank_of

V20 = ((0, 0, 0, 0, 0, 1, 2, 0, 0),      # E₁₂ + 2·E₂₀（行优先）
       (0, 0, 0, 0, 0, 0, 0, 1, 0),      # E₂₁
       (0, 0, 0, 0, 0, 0, 0, 0, 1))      # E₂₂
ZET, OM = lambda k: (1, k), lambda k: (2, k)     # 单积切片 z = (1, k); 见证点 / 秩 3 切片 z = (2, k)


def t20(x, y, z):
    """[b = k]·(V₂₀ x)(k′, a)"""
    return H.ent(V20[x], z[0], y[0]) if y[1] == z[1] else 0


def g(j, y):
    """单积切片的第二因子: g j (a, b) = [a = 2][b = j]"""
    return 1 if (y[0] == 2 and y[1] == j) else 0


def deq(y, p):
    return 1 if y == p else 0


def G1(u, y):
    return (g(1, y) - u[3 * ZET(1)[0] + ZET(1)[1]] * g(0, y)) % 3


def G2(u, v, y):
    return (g(2, y) - u[3 * ZET(2)[0] + ZET(2)[1]] * g(0, y) - v[3 * ZET(2)[0] + ZET(2)[1]] * G1(u, y)) % 3


def residual_direct(u, v, w, x, y, z):
    f = 1 if x == 0 else 0
    return (t20(x, y, z) - f * (g(0, y) * u[3 * z[0] + z[1]] + G1(u, y) * v[3 * z[0] + z[1]] + G2(u, v, y) * w[3 * z[0] + z[1]])) % 3


def E_of(u, v, w):
    out = [[0] * 3 for _ in range(3)]
    for b in range(3):
        for k in range(3):
            y, z = OM(b), OM(k)
            out[b][k] = (g(0, y) * u[3 * 2 + k] + G1(u, y) * v[3 * 2 + k] + G2(u, v, y) * w[3 * 2 + k]) % 3
    return out


def mrow(a, x):
    """A(δ x) 的第 2 行第 a 列"""
    return H.ent(V20[x], 2, a)


def residual_closed(x, a, b, E):
    """余项在 z = (2, k) 上的闭式: [b = k]·m(a, x) − [a = 2][x = 0]·E(b, k)"""
    return [((1 if b == k else 0) * mrow(a, x) - (1 if a == 2 else 0) * (1 if x == 0 else 0) * E[b][k]) % 3 for k in range(3)]


def yflat(E):
    """限制在 z = (2, k) 三片上的余项的 y-展平秩: 行 y = (a, b), 列 (x, k)"""
    return zrank([[residual_closed(x, a, b, E)[k] for x in range(3) for k in range(3)] for a in range(3) for b in range(3)])


def zflat_full(E):
    """同一限制的另外两个展平秩: 行 x、列 (y, k); 行 (k, y)... 即 (k, y) 对 x"""
    r_x = zrank([[[residual_closed(x, a, b, E)[k] for b in range(3) for a in range(3) for k in range(3)][i] for i in range(9)] for x in range(3)])
    return r_x


def best_flatten(tt):
    """三个循环位的最优展平秩。tt[k][x][y]: k 是 z = (2, k) 的指标, x 是系数基向量, y ∈ 0..8"""
    return max(zrank([[tt[k][x][y] for x in range(3) for y in range(9)] for k in range(3)]),
               zrank([[tt[k][x][y] for k in range(3) for y in range(9)] for x in range(3)]),
               zrank([[tt[k][x][y] for k in range(3) for x in range(3)] for y in range(9)]))


def forced_enum():
    r2p = [[[t20(x, H.POS3[y], OM(k)) for y in range(9)] for x in range(3)] for k in range(3)]
    r1 = [[[t20(x, H.POS3[y], ZET(kp)) for y in range(9)] for x in range(3)] for kp in range(3)]
    mn, n, hist = 99, 0, {}
    for co in itertools.product(range(3), repeat=9):
        n += 1
        tt = [[list(r) for r in r2p[k]] for k in range(3)]
        idx = 0
        for k in range(3):
            for kp in range(3):
                d = co[idx]
                idx += 1
                if d:
                    for x in range(3):
                        for y in range(9):
                            tt[k][x][y] = (tt[k][x][y] + d * r1[kp][x][y]) % 3
        bf = best_flatten(tt)
        mn = min(mn, bf)
        hist[bf] = hist.get(bf, 0) + 1
    return 3 + mn, n, hist


def main():
    nz = [tuple((a * V20[0][k] + b * V20[1][k] + c * V20[2][k]) % 3 for k in range(9))
          for a in range(3) for b in range(3) for c in range(3) if (a, b, c) != (0, 0, 0)]
    dist = sorted(rank_of(a) for a in nz)
    print('非零元个数', len(nz), '秩分布', dist)
    sy = [zrank([[t20(x, H.POS3[y], H.POS3[z]) for z in range(9)] for x in range(3)]) for y in range(9)]
    sz = [zrank([[t20(x, H.POS3[y], H.POS3[z]) for y in range(9)] for x in range(3)]) for z in range(9)]
    print('沿 y 的切片秩', sy, ' 沿 z 的切片秩', sz)
    # gw: g j (ω j′) = [j = j′]
    print('gw 失配', sum(1 for j in range(3) for jp in range(3) if g(j, OM(jp)) != deq(j, jp)))
    # 切片读法: t20(x, y, ζ j) = [x = 0]·g j y
    print('切片读法失配', sum(1 for x in range(3) for y in range(9) for j in range(3)
                          if t20(x, H.POS3[y], ZET(j)) != (1 if x == 0 else 0) * g(j, H.POS3[y])))
    bad = tot = 0
    bad_off = 0
    for u, v, w in zip(H.sample_mats(40, 20261129), H.sample_mats(40, 20261130), H.sample_mats(40, 20261201)):
        E = E_of(u, v, w)
        for x in range(3):
            for a in range(3):
                for b in range(3):
                    cl = residual_closed(x, a, b, E)
                    for k in range(3):
                        d = residual_direct(u, v, w, x, (a, b), OM(k))
                        tot += 1
                        bad += d != cl[k]
    print('闭式 vs 直接（z = (2,k) 上）: 总点数', tot, '失配', bad)
    lows = {}
    for E in H.MATS3:
        Emat = [[E[3 * b + k] for k in range(3)] for b in range(3)]
        r = yflat(Emat)
        lows[r] = lows.get(r, 0) + 1
    print('3⁹ 个 E 上限制在 z = (2,k) 的余项的 y-展平秩分布', lows)
    fb, n, hist = forced_enum()
    print('框架式枚举: 组数', n, '最优展平秩的分布', dict(sorted(hist.items())), '界', fb)
    # 初等机制
    lines = {}
    for a in nz:
        lines.setdefault(H.canonical(a), []).append(rank_of(a))
    print('直线数', len(lines), '直线上的最小秩分布', sorted(min(r) for r in lines.values()))
    elem_direct = 3 + 3 * min(rank_of(a) for a in nz) - 1
    # 平面: 过原点的 2 维子空间个数 = (3^6 − 1)/(3 − 1) − ... 用生成元对枚举 + canonical
    planes = {}
    gens = nz
    for i in range(len(gens)):
        for j in range(i + 1, len(gens)):
            A, B = gens[i], gens[j]
            if H.canonical(A) == H.canonical(B):
                continue
            el = set()
            for s in range(3):
                for t in range(3):
                    if (s, t) != (0, 0):
                        el.add(H.canonical(tuple((s * A[k] + t * B[k]) % 3 for k in range(9))))
            planes[frozenset(el)] = min(rank_of(a) for a in nz if H.canonical(a) in el)
    pe = sorted(2 + 3 * mr - 1 for mr in planes.values())
    print('平面数', len(planes), '平面 E 值分布', sorted(set(pe)), '最大', max(pe))
    print('初等机制: 直接', elem_direct, ' E 表', max([1 + 3 * min(r) - 1 for r in lines.values()] + pe + [elem_direct]))


main()
