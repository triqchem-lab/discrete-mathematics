#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""27 状态机 ↔ 736 轨道 / 808,704 平面：有无规范映射的全枚举核对。

只读、零外部依赖。运行：
    python3 -I engineering/kernel_checks/probe-27-bridge/probe_bridge.py

两侧对象（均取库内 / 台账里的精确定义）：
  X. 27 状态机：State27 = GF(3)^3（即 GF27 = GF(3)[x]/(x^3+2x+1) 的加法群），
     转移 = frob27（Frobenius x ↦ x^3，GF27.agda:309）与 stepAt27 j（第 j 坐标 +1）。
  Y. 9 维矩阵空间 M3(F3) 的子空间在 GL3×GL3（⋊转置）下的 736 条轨道（工程证书，
     本脚本不重算），以及其中的全可逆平面（台账 §二十三 实测事实 4 的 808,704）。

核对项（每条都是程序全枚举，不是手算）：
  A. 基数：|GL3|、无 F3 特征值的矩阵数、全可逆平面数（三种数法互证）。
  B. 结构：嵌入 M3(F3) 的 F27 个数；每个 F27 含多少过 I 的全可逆平面；
     无特征值矩阵数与「过 I 的全可逆平面」的关系。
  C. 27 状态机自身的轨道：转移群阶、点轨道数、729 个格子的轨道数。
  D. 能找到的结构桥：Frobenius 在 M3(F3) 里由共轭实现。
任何断言失败即非零退出。
"""

import itertools
import sys

CHECKS = 0


def ok(name):
    global CHECKS
    CHECKS += 1
    print("OK   %s" % name)


# ----------------------------------------------------------------------------
# 0. M3(F3)：行主序 9 元组
# ----------------------------------------------------------------------------

I9 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
Z9 = (0,) * 9


def add(x, y):
    return tuple((a + b) % 3 for a, b in zip(x, y))


def sub(x, y):
    return tuple((a - b) % 3 for a, b in zip(x, y))


def smul(k, x):
    return tuple((k * a) % 3 for a in x)


def mul(x, y):
    return tuple(sum(x[3 * i + k] * y[3 * k + j] for k in range(3)) % 3
                 for i in range(3) for j in range(3))


def det(x):
    a, b, c, d, e, f, g, h, i = x
    return (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % 3


def inv(x):
    """可逆 3×3 矩阵的逆（伴随矩阵法）。"""
    a, b, c, d, e, f, g, h, i = x
    di = 1 if det(x) == 1 else 2
    cof = ((e * i - f * h, -(d * i - f * g), d * h - e * g),
           (-(b * i - c * h), a * i - c * g, -(a * h - b * g)),
           (b * f - c * e, -(a * f - c * d), a * e - b * d))
    adj = tuple(cof[j][i] % 3 for i in range(3) for j in range(3))
    return smul(di, adj)


MAT = list(itertools.product(range(3), repeat=9))
assert len(MAT) == 3 ** 9 == 19683
GL = [m for m in MAT if det(m) != 0]
INV = {m: inv(m) for m in GL}
assert all(mul(m, INV[m]) == I9 and mul(INV[m], m) == I9 for m in GL)
ok("逆矩阵：全部可逆矩阵的左右乘积均为 I")


def no_root(m):
    """没有 F3 特征值 ⟺ det(M − rI) ≠ 0 对 r = 0,1,2 全成立（同 OrbitCount27.noEig）。"""
    return all(det(sub(m, smul(r, I9))) != 0 for r in range(3))


IRR = [m for m in MAT if no_root(m)]


def charpoly(m):
    """特征多项式 λ³ − tλ² + sλ − d 的系数 (t, s, d)，s = 主 2×2 子式之和。"""
    t = (m[0] + m[4] + m[8]) % 3
    s = ((m[0] * m[4] - m[1] * m[3])
         + (m[0] * m[8] - m[2] * m[6])
         + (m[4] * m[8] - m[5] * m[7])) % 3
    return (t, s, det(m))


def cube(x):
    return mul(mul(x, x), x)


# ----------------------------------------------------------------------------
# B 用到的两个枚举器
# ----------------------------------------------------------------------------


def field_of(n):
    """F3[N] = {aI + bN + cN^2}。"""
    n2 = mul(n, n)
    return frozenset(add(add(smul(a, I9), smul(b, n)), smul(c, n2))
                     for a in range(3) for b in range(3) for c in range(3))


def plane(base, n):
    """span{base, n} 的 9 个元素。"""
    return frozenset(add(smul(a, base), smul(b, n)) for a in range(3) for b in range(3))


def all_inv(S):
    """2 维子空间 S 的 8 个非零元素是否全部可逆。"""
    return all(det(x) != 0 for x in S if x != Z9)


def planes_through(A, keep):
    """过直线 F3·A 的全部平面的规范枚举。

    补空间取「第 i0 个坐标为 0」，i0 = A 的首个非零坐标（A[i0] ≠ 0，故它与 F3·A 直和）。
    每个平面 ↔ 商空间里的一条直线 ↔ 首个非零分量为 1 的代表元 N。
    返回 (平面总数, 满足 keep 的平面集合)。
    """
    i0 = next(i for i in range(9) if A[i] != 0)
    idx = [i for i in range(9) if i != i0]
    total = 0
    out = set()
    for vals in itertools.product(range(3), repeat=8):
        if all(v == 0 for v in vals):
            continue
        if next(v for v in vals if v != 0) != 1:
            continue
        n = [0] * 9
        for i, v in zip(idx, vals):
            n[i] = v
        total += 1
        S = plane(A, tuple(n))
        if keep(S):
            out.add(S)
    return total, out


# ----------------------------------------------------------------------------
# C 用到的 27 状态机
# ----------------------------------------------------------------------------

ST = list(itertools.product(range(3), repeat=3))
IX = {s: i for i, s in enumerate(ST)}
ID = tuple(range(27))


def fmul(x, y):
    """GF(3)[x]/(x^3 + 2x + 1) 的乘法：α^3 = α + 2，α^4 = α^2 + 2α。"""
    a, b, c = x
    d, e, f = y
    return ((a * d + 2 * (b * f + c * e)) % 3,
            (a * e + b * d + (b * f + c * e) + 2 * c * f) % 3,
            (a * f + b * e + c * d + c * f) % 3)


def frob(s):
    """GF27.agda:309 的公式。"""
    a, b, c = s
    return ((a - b + c) % 3, (b + c) % 3, c)


def step(j):
    def f(s):
        return tuple((v + 1) % 3 if k == j else v for k, v in enumerate(s))
    return f


def perm(f):
    return tuple(IX[f(s)] for s in ST)


def then(p, q):
    """先 q 后 p。"""
    return tuple(p[q[i]] for i in range(27))


def generated(gens):
    """gens 生成的置换群（BFS，双向乘）。"""
    seen = {ID}
    frontier = [ID]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                for x in (then(g, h), then(h, g)):
                    if x not in seen:
                        seen.add(x)
                        new.append(x)
        frontier = new
    return seen


def orbit_sizes(gens):
    """点在 gens 生成的群下的各轨道大小（只需沿生成元前进：有限群里逆元也是生成元的幂）。"""
    unseen = set(range(27))
    sizes = []
    while unseen:
        start = min(unseen)
        orb = {start}
        frontier = [start]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = g[x]
                    if y not in orb:
                        orb.add(y)
                        new.append(y)
            frontier = new
        unseen -= orb
        sizes.append(len(orb))
    return sizes


# ----------------------------------------------------------------------------
# 主核对
# ----------------------------------------------------------------------------

def main():
    # ---- A. 基数 ------------------------------------------------------------
    assert len(GL) == 11232
    ok("A1 |GL3(F3)| = 11232（全枚举 3^9）")
    assert len(IRR) == 3456
    ok("A2 无 F3 特征值的 3×3 矩阵 = 3456（全枚举 3^9）")

    poly = {}
    for m in IRR:
        poly.setdefault(charpoly(m), []).append(m)
    assert len(poly) == 8 and all(len(v) == 432 for v in poly.values())
    ok("A3 3456 = 8 个不可约特征多项式 × 各 432 个矩阵")

    # ---- B. 结构：嵌入的 F27 与过 I 的全可逆平面 ------------------------------
    fields = sorted({field_of(n) for n in IRR}, key=sorted)
    n_fields = len(fields)
    assert all(len(L) == 27 for L in fields)
    assert all(mul(x, y) in L for L in fields for x in L for y in L)
    assert all(det(x) != 0 for L in fields for x in L if x != Z9)
    per_field_irr = [len([n for n in IRR if field_of(n) == L]) for L in fields]
    assert all(k == 24 for k in per_field_irr) and len(IRR) == 24 * n_fields
    print("     嵌入 M3(F3) 的 F27 个数 = %d（3456 = 24 × %d）" % (n_fields, n_fields))
    ok("B1 嵌入的 F27：每个 27 元、乘法封闭、非零元全可逆、各含 24 个无特征值矩阵")

    comp = [n for n in MAT if n[0] == 0 and n != Z9]
    good_n = [n for n in comp if all_inv(plane(I9, n))]
    T = {plane(I9, n) for n in good_n}
    assert all(all_inv(plane(I9, n)) == no_root(n) for n in comp)
    print("     过 I 的全可逆平面 = %d；其中 N(1,1)=0 的代表元 N = %d" % (len(T), len(good_n)))
    ok("B2 span{I,N} 全可逆 ⟺ N 无 F3 特征值（补空间 3^8−1 = 6560 个非零 N 全查）")

    # 与 Logic.MatrixEnum27.planeRepCount 同一判据：N(1,1)=0、其余 8 个坐标里首个非零分量为 1、
    # span{I,N} 的 8 个非零元全可逆。
    def canon(n):
        return next(v for v in n[1:] if v != 0) == 1

    assert sum(1 for n in comp if canon(n)) == 3280
    rep_count = sum(1 for n in comp if canon(n) and all_inv(plane(I9, n)))
    assert rep_count == len(T) == 576
    ok("B2b 规范代表元共 3280 个（每个过 I 的平面一个），其中全可逆的 576 个")

    # 与 Logic.PlaneEig27.eigRepCount 同一判据：规范代表元 ∧ 无 F3 特征值。
    # 判据 no_root 同 OrbitCount27.noEig：det(M − rI) ≠ 0，r = 0,1,2。
    eig_rep = sum(1 for n in comp if canon(n) and no_root(n))
    assert eig_rep == 576
    print("     规范代表元且无特征值的 N = %d" % eig_rep)
    ok("B2c 规范代表元 ∧ 无 F3 特征值 = 576（与 B2b 同数；逐点等价见 B2）")

    per_field_planes = [len([S for S in T if S <= L]) for L in fields]
    assert all(k == 4 for k in per_field_planes) and 4 * n_fields == len(T)
    print("     每个嵌入 F27 含 %d 个过 I 的全可逆平面" % per_field_planes[0])
    ok("B3 每个嵌入 F27 恰含 4 个过 I 的全可逆平面")

    irr_in_T = sum(len([x for x in S if no_root(x)]) for S in T)
    assert irr_in_T == len(IRR) == 6 * len(T)
    ok("B4 每个过 I 的全可逆平面恰含 6 个无特征值矩阵（每个无特征值矩阵恰属于一个这样的平面）")

    total_i, planes_i = planes_through(I9, all_inv)
    assert total_i == 3280 and planes_i == T
    ok("B5 过直线 F3·I 的平面总数 = 3280（规范枚举；同台账「过一条固定直线的平面共 3,280 个」）")

    # ---- A（续）. 全可逆平面的总数与三种数法 -----------------------------------
    rep_a = tuple(int(ch) for ch in "022110100")
    rep_b = tuple(int(ch) for ch in "020100001")
    assert det(rep_a) != 0
    rep_plane = plane(rep_a, rep_b)
    assert len(rep_plane) == 9 and all_inv(rep_plane)
    for x in range(3):
        for y in range(3):
            lhs = det(add(smul(x, rep_a), smul(y, rep_b)))
            rhs = (x ** 3 + x ** 2 * y + 2 * x * y ** 2 + y ** 3) % 3
            assert lhs == rhs, (x, y, lhs, rhs)
    ok("A4 台账代表平面全可逆，det(xA+yB) = x^3 + x^2 y + 2xy^2 + y^3 逐点成立")

    # 数法 1：(可逆矩阵 A, 过 I 的全可逆平面 S) ↔ (全可逆平面 K, K 中的可逆矩阵 A)，纤维 8
    assert (len(GL) * len(T)) % 8 == 0
    total_1 = len(GL) * len(T) // 8
    # 数法 2：过一条可逆直线的全可逆平面 576 个，每个平面含 4 条直线
    assert (len(GL) // 2) * len(T) == 4 * total_1
    # 数法 3：有序基 (A', B')，A' 可逆且 A'^{-1}B' 无特征值；每个平面 48 组
    assert len(GL) * len(IRR) == 48 * total_1
    # OrbitCount27.badPlanes 的定义
    assert total_1 == 808704
    total_planes = ((3 ** 9 - 1) * (3 ** 8 - 1)) // ((3 ** 2 - 1) * (3 - 1))
    assert total_planes == 8069620
    print("     全可逆平面 = %d；平面总数（公式）= %d；占比 = %.4f%%"
          % (total_1, total_planes, 100.0 * total_1 / total_planes))
    ok("A5 808,704：三种数法与 OrbitCount27.badPlanes 的定义一致"
       "（平面总数 8,069,620 只是公式值，本脚本未全枚举）")

    # 左乘 A 把「过 I 的全可逆平面」送进「过 A 的全可逆平面」。
    # 【只是抽样，不是全枚举】全查要 11232 × 3280 × 8 次行列式，这里每隔 94 个取一个可逆矩阵（120 个）。
    samples = [I9, rep_a, rep_b] + GL[1::94]
    for a in samples:
        n_a, planes_a = planes_through(a, all_inv)
        assert n_a == 3280 and len(planes_a) == len(T), (a, n_a, len(planes_a))
        assert planes_a == {frozenset(mul(a, x) for x in s) for s in T}, a
    print("     抽样核对的可逆矩阵个数 = %d / %d" % (len(samples), len(GL)))
    ok("A6 抽 %d 个可逆矩阵（不是全枚举）：过它的全可逆平面都是 576 个，"
       "且恰为 A·{过 I 的全可逆平面}" % len(samples))

    # 有序基：抽 6 个全可逆平面
    for s in sorted(T, key=sorted)[::96]:
        nonzero = [x for x in s if x != Z9]
        bases = [(p, q) for p in nonzero for q in nonzero if q != p and q != smul(2, p)]
        assert len(nonzero) == 8 and len(bases) == 48
        assert all(no_root(mul(INV[p], q)) for p, q in bases)
    ok("A7 抽 6 个全可逆平面：各恰 48 组有序基，且 A' 可逆、A'^{-1}B' 无 F3 特征值")

    # ---- C. 27 状态机自身的轨道 ----------------------------------------------
    assert all(fmul(fmul(s, s), s) == frob(s) for s in ST)
    ok("C0 frob27 的公式 (a−b+c, b+c, c) 与 GF(3)[x]/(x³+2x+1) 里独立算出的 x³ 逐点一致")

    g_f = perm(frob)
    g_s = [perm(step(j)) for j in range(3)]
    fixed = [s for s in ST if frob(s) == s]
    assert len(fixed) == 3 and len(ST) - len(fixed) == 24
    ok("C1 frob27 恰 3 个不动点、24 个非不动点")

    assert sorted(orbit_sizes([g_f])) == [1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3]
    ok("C2 只用 frob：11 条轨道（3 个不动点 + 8 个 3-循环）")
    assert orbit_sizes(g_s) == [27]
    ok("C3 只用三个坐标步进：1 条轨道")
    assert orbit_sizes([g_f] + g_s) == [27]
    ok("C4 用全部 5 条转移：1 条轨道")

    # 格子 (s,t) 与 (s, t−s) 等变双射 ⟹ 格子轨道数 = frob 在差值上的轨道数（应与 C2 的 11 一致）
    grp = generated([g_f] + g_s)
    assert len(grp) == 81
    assert all(then(g, h) in grp for g in grp for h in grp)
    assert len([g for g in grp if g[0] == 0]) == 3
    assert sorted(orbit_sizes(sorted(grp))) == [27]
    ok("C5 5 条转移生成的置换群：阶 81 = 27 × 3，对复合封闭，点的稳定子阶 3")

    fix_sq = [sum(1 for i in range(27) if g[i] == i) ** 2 for g in grp]
    assert sum(fix_sq) % len(grp) == 0
    cell_orbits = sum(fix_sq) // len(grp)
    fix = [sum(1 for i in range(27) if g[i] == i) for g in grp]
    assert sum(fix) % len(grp) == 0 and sum(fix) // len(grp) == 1
    print("     729 个格子 (s,t) 在转移群下的轨道数 = %d" % cell_orbits)
    ok("C6 Burnside：点轨道数 = 1，729 个格子的轨道数 = %d" % cell_orbits)

    # ---- D. 结构桥：Frobenius 由共轭实现 ---------------------------------------
    conj_counts = []
    for L in fields:
        n = min((x for x in IRR if field_of(x) == L))
        n3 = cube(n)
        conj_counts.append(sum(1 for p in GL if mul(mul(p, n), INV[p]) == n3))
    print("     使 P N P⁻¹ = N³ 的 P 的个数（按嵌入 F27）= %s" % sorted(set(conj_counts)))
    assert all(c == 26 for c in conj_counts)
    ok("D1 对每个嵌入 F27 的最小生成元 N：恰 26 个 P ∈ GL3 使 P N P⁻¹ = N³")

    print("ALL_PASS %d checks" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
