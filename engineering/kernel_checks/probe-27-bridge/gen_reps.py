#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""生成 Logic.F27Reps 的代表元表（144 个代表元 R 及其平方 R²），并核对它该有的性质。

只读、零外部依赖。运行：
    python3 -I engineering/kernel_checks/probe-27-bridge/gen_reps.py          # 只核对
    python3 -I engineering/kernel_checks/probe-27-bridge/gen_reps.py --emit    # 另外打印 Agda 列表与下标表

表里的数字一律由这里的全枚举产生，不要手改（手算 = 采样）。

两个互相独立的编码互相对账：
  A. 与内核逐字相同的判据（F27Copies）：S(N) = { x·I + y·N + z·N² }，按参数 (x, y, z) 读；
     代表元 = 24 个非纯量参数给出的成员里按 9 个位置字典序最小的那个；
     in-span? = 按 9 个位置逐位筛参数，剩下的候选再做整矩阵比较。
  B. 不看参数：直接把集合 F₃[N] = { a·I + b·N + c·N² } 当成 27 个矩阵的集合，排序后取最小的非纯量元。
两种编码对全部 3456 个无特征值矩阵给出同一个代表元，才算通过。

--emit 另外打印一张下标表 idxTable（27 × 81 = 3⁷ 项，两层）：键是代表元矩阵去掉 (0,0)、(0,1) 两个位置后的
7 个分量，按行主序作 3 进制数（左边的分量是高位），前 3 个分量定外层、后 4 个分量定内层；
表里记这个键对应的代表元在 reps 里的下标，没有代表元的键填 0。
这张表只是让内核少做比较的「提示」，它的正确性由内核的全枚举把关（每个无特征值的 N 都要用它查到自己的代表元）。
分成两层是因为 stdlib 的 combine 要做与位数成正比的移位，一次 7 位比「3 位 + 4 位」贵一个量级（2026-12-16 实测）。
"""

import itertools
import sys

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


def no_root(m):
    """没有 F3 特征值 ⟺ det(M − rI) ≠ 0 对 r = 0, 1, 2 全成立（同 OrbitCount27.noEig）。"""
    return all(det(sub(m, smul(r, I9))) != 0 for r in range(3))


MAT = list(itertools.product(range(3), repeat=9))
IRR = [m for m in MAT if no_root(m)]
assert len(MAT) == 19683 and len(IRR) == 3456

# 参数表：与 F27Copies.all-trip 同序（x 外、y 中、z 内，取值 0 < 1 < 2）
TRIP = list(itertools.product(range(3), repeat=3))
NS_TRIP = [s for s in TRIP if (s[1], s[2]) != (0, 0)]
assert len(TRIP) == 27 and len(NS_TRIP) == 24
SCALARS = [smul(x, I9) for x in range(3)]


def span_par(n, n2, s):
    x, y, z = s
    return add(add(smul(x, I9), smul(y, n)), smul(z, n2))


def in_span(n, n2, m):
    """F27Copies.in-span?：按 9 个位置逐位筛参数，剩下的候选再做整矩阵比较。"""
    cands = TRIP
    for t in range(9):
        cands = [s for s in cands if span_par(n, n2, s)[t] == m[t]]
    return any(span_par(n, n2, s) == m for s in cands)


def rep_param(n, n2):
    """F27Copies.span-rep-param：24 个非纯量元里按位最小的那个的参数（并列取先出现的）。"""
    return min(NS_TRIP, key=lambda s: span_par(n, n2, s))


def field(n):
    """F₃[N] 的 27 个矩阵（集合）。"""
    return frozenset(span_par(n, mul(n, n), s) for s in TRIP)


def main():
    emit = "--emit" in sys.argv[1:]

    # ---- 两种编码互相对账 ----------------------------------------------------
    reps_a = {}
    reps_b = {}
    for n in IRR:
        n2 = mul(n, n)
        r = span_par(n, n2, rep_param(n, n2))
        members = sorted(field(n))
        assert len(members) == 27, "S(N) 的 27 个成员必须两两不同"
        r2 = min(m for m in members if m not in SCALARS)
        assert r == r2, "两种编码给出的代表元不同：%r" % (n,)
        reps_a[n] = r
        reps_b[n] = r2
    print("编码 A（参数 + 字典序最小）与编码 B（集合排序）对 3456 个矩阵给出同一个代表元")

    # ---- 代表元表的性质 ------------------------------------------------------
    reps = sorted(set(reps_a.values()))
    assert len(reps) == 144
    # 自身就是代表元、无特征值
    for r in reps:
        assert no_root(r)
        r2 = mul(r, r)
        assert span_par(r, r2, rep_param(r, r2)) == r
    # 两两分离：R′ 不属于 S(R)
    bad = [(r, q) for r in reps for q in reps if r != q and in_span(r, mul(r, r), q)]
    assert bad == [], "代表元不分离：%r" % (bad[:3],)
    # 逐份：27 个成员两两不同、24 个非纯量元无特征值、3 个纯量元有特征值、乘法封闭且交换、非零元有逆
    for r in reps:
        r2 = mul(r, r)
        members = [span_par(r, r2, s) for s in TRIP]
        assert len(set(members)) == 27
        for s in TRIP:
            m = span_par(r, r2, s)
            assert no_root(m) == ((s[1], s[2]) != (0, 0))
        for x in members:
            for y in members:
                assert in_span(r, r2, mul(x, y)) and mul(x, y) == mul(y, x)
        for x in members:
            assert x == Z9 or any(mul(x, y) == I9 for y in members)
    # 每个无特征值矩阵的那一份就是它代表元的那一份
    for n in IRR:
        assert field(n) == field(reps_a[n])
    fields = {field(n) for n in IRR}
    assert len(fields) == 144
    print("144 个代表元：自身为代表元、无特征值、两两分离；每份 27 个成员两两不同、"
          "24 个非纯量元无特征值、乘法封闭且交换、非零元有逆；3456 个矩阵恰属于 144 份")

    # ---- 下标表：7 个分量作键，必须把 144 个代表元分开 ----------------------------------
    key_pos = (2, 3, 4, 5, 6, 7, 8)          # 去掉 (0,0)、(0,1)
    assert all(r[0] == 0 and r[1] == 0 for r in reps), "代表元的 (0,0)、(0,1) 不都是 0，键的位置要重选"

    def key_of(m):
        k = 0
        for t in key_pos:
            k = k * 3 + m[t]
        return k

    idx_table = [0] * (3 ** 7)
    for i, r in enumerate(reps):
        idx_table[key_of(r)] = i
    assert len({key_of(r) for r in reps}) == 144, "键不能把 144 个代表元分开"
    assert all(idx_table[key_of(r)] == i for i, r in enumerate(reps))
    for n in IRR:
        r = reps_a[n]
        assert idx_table[key_of(span_par(r, mul(r, r), rep_param(r, mul(r, r))))] == reps.index(r)
    print("下标表：7 个分量作键，144 个代表元的键两两不同；3456 个无特征值矩阵各查到自己的下标（2187 项，其余填 0）")

    if emit:
        lit = ("T₀", "T₁", "T₂")
        out = []
        for r in reps:
            ra = " ".join(lit[v] for v in r)
            rb = " ".join(lit[v] for v in mul(r, r))
            out.append("  ((mk %s) , (mk %s)) ∷" % (ra, rb))
        out.append("  []")
        lines = []
        for i in range(27):
            inner = idx_table[i * 81:(i + 1) * 81]
            assert len(inner) == 81
            body = ["    " + " ".join("# %d v∷" % v for v in inner[t:t + 3]) for t in range(0, 81, 3)]
            body[0] = "  (" + body[0].lstrip()
            body[-1] = body[-1] + " v[])" + (" v∷" if i < 26 else " v∷")
            lines.extend(body)
        lines.append("  v[]")
        out.append("")
        out.append("-- idxTable（两层 Vec 字面量：外层 27 项、内层各 81 项，每行 3 项）")
        out.extend(lines)
        print("\n".join(out))


if __name__ == "__main__":
    main()
