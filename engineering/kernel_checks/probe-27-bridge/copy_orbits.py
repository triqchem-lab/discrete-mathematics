#!/usr/bin/env python3
"""同一份 F₂₇ 里过 I 的好平面都在同一个轨道里——公式与读数的全枚举核对（只读、零外部依赖）。

记号与内核一致（Logic.F27Copies / F27Reps）：S = span{I, R, R²}（27 个成员），R 是表里的代表元
（S 里 24 个非纯量元中按 9 个位置字典序最小的那个，同 gen_reps.py）。

待核对的断言（满射那一步要用的引理）：
  C1 每一份里过 I 的二维全可逆平面恰 4 个：span{I, y·R + z·R²}，(y , z) ≠ (0 , 0)（x 不影响平面）
  C2 R³ = c₀·I + c₁·R + c₂·R²（c 由 27 个参数里解出；附带读数 c₂ = tr R、c₀ = det R）
  C3 对 z ≠ 0：Z = x′·I + z·N，x′ = y² + y·z·c₂ − z²·c₁（N = y·R + z·R²），则
     Z 不是纯量、Z ≠ 0，并且 Z·R ∈ span{I, N}；于是 Z·span{I, R} = span{I, N}（四个方向都核）
  C4 z = 0 时 span{I, y·R} = span{I, R}
  C5 推论：一份里的 4 个过 I 平面都在 span{I, R} 的轨道里；144 × 4 = 576 个过 I 的规范平面
     每个恰属于一份（与 planeRepCount-576 对账）
  C6 每个规范代表元 r 所在的份里，恰有 1 个过 I 平面的生成元是表里的代表元（span{I, repOf k}）

矩阵写成 9 元组，按行读。
"""
import itertools
import time
from collections import Counter

R3 = range(3)
T0 = time.time()
I9 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
Z9 = (0,) * 9


def add(x, y):
    return tuple((a + b) % 3 for a, b in zip(x, y))


def sub(x, y):
    return tuple((a - b) % 3 for a, b in zip(x, y))


def smul(k, x):
    return tuple((k * a) % 3 for a in x)


def mul(x, y):
    return tuple(sum(x[3 * i + k] * y[3 * k + j] for k in R3) % 3 for i in R3 for j in R3)


def det(x):
    a, b, c, d, e, f, g, h, i = x
    return (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % 3


def no_root(m):
    return all(det(sub(m, smul(r, I9))) != 0 for r in R3)


MAT = list(itertools.product(R3, repeat=9))
IRR = [m for m in MAT if no_root(m)]
TRIP = list(itertools.product(R3, repeat=3))
NS_TRIP = [s for s in TRIP if (s[1], s[2]) != (0, 0)]
SCALARS = [smul(x, I9) for x in R3]


def span_par(n, n2, s):
    x, y, z = s
    return add(add(smul(x, I9), smul(y, n)), smul(z, n2))


def rep_param(n, n2):
    return min(NS_TRIP, key=lambda s: span_par(n, n2, s))


def field(n):
    return frozenset(span_par(n, mul(n, n), s) for s in TRIP)


def params(n, n2, m):
    """M 在 span{I, N, N²} 里的全部参数。"""
    return [s for s in TRIP if span_par(n, n2, s) == m]


def plane(u, v):
    return frozenset(add(smul(a, u), smul(b, v)) for a in R3 for b in R3)


def good(p):
    return all(det(m) != 0 for m in p if m != Z9)


def canonical(m):
    """规范代表元：(0,0) 位为 0，其余 8 个坐标里首个非零分量为 1。"""
    tail = m[1:]
    return m[0] == 0 and next((t for t in tail if t != 0), 0) == 1


assert len(MAT) == 19683 and len(IRR) == 3456

# 代表元表（同 gen_reps.py 的编码 A）
reps = sorted({span_par(n, mul(n, n), rep_param(n, mul(n, n))) for n in IRR})
assert len(reps) == 144
print(f"代表元 {len(reps)} 个；都是规范代表元（N₁₁ = 0 且 8 个坐标首个非零分量为 1）: {all(canonical(r) for r in reps)}")

planes_per_copy = Counter()
rep_is_generator = Counter()
canonical_per_copy = Counter()
canonical_per_plane = Counter()
seen_planes = set()
bad = []
for R in reps:
    R2 = mul(R, R)
    R3m = mul(R2, R)
    S = field(R)
    assert len(S) == 27
    # C2：R³ 的参数
    par3 = params(R, R2, R3m)
    assert len(par3) == 1, (R, par3)
    c0, c1, c2 = par3[0]
    assert (c2, c0) == ((R[0] + R[4] + R[8]) % 3, det(R)), "c₂ = tr R、c₀ = det R"
    # C1：过 I 的平面
    pl = {}
    for y in R3:
        for z in R3:
            if (y, z) == (0, 0):
                continue
            for x in R3:
                N = span_par(R, R2, (x, y, z))
                p = plane(I9, N)
                assert len(p) == 9 and good(p), "span{I, N} 必须是 9 元全可逆平面"
                pl.setdefault((y, z), set()).add(p)
    assert all(len(v) == 1 for v in pl.values())
    planes = {yz: next(iter(v)) for yz, v in pl.items()}
    planes_per_copy[len(set(planes.values()))] += 1
    # C3 / C4：同一个轨道
    base = plane(I9, R)
    assert base in set(planes.values())
    for (y, z), p in planes.items():
        if y != 0 and z == 0:
            # C4
            if p != base:
                bad.append(("C4", R, y, z))
            continue
        N = span_par(R, R2, (0, y, z))
        xp = (y * y + y * z * c2 - z * z * c1) % 3
        Z = add(smul(xp, I9), smul(z, N))
        if Z == Z9 or Z in SCALARS:
            bad.append(("C3-zero-or-scalar", R, y, z))
            continue
        ZR = mul(Z, R)
        if ZR not in p or Z not in p:
            bad.append(("C3-membership", R, y, z))
        # Z·span{I, R} = span{I, N}
        zbase = plane(Z, ZR)
        if zbase != p:
            bad.append(("C3-plane", R, y, z))
    # C5 / C6：这一份里的过 I 平面，各自的规范代表元；哪个平面以 R 为生成元
    gens = Counter()
    canonical_in_copy = 0
    for p in set(planes.values()):
        seen_planes.add(p)
        ncanon = sum(1 for m in p if m != I9 and canonical(m))
        canonical_per_plane[ncanon] += 1
        canonical_in_copy += ncanon
        for (y, z), q in planes.items():
            if q == p:
                gens[(y, z)] += 1
    canonical_per_copy[canonical_in_copy] += 1
    rep_is_generator[sum(1 for yz in gens if span_par(R, R2, (0,) + yz) == R)] += 1
print(f"C1 每一份里过 I 的二维全可逆平面个数分布: {dict(planes_per_copy)}（期望 {{4: 144}}）")
print(f"C2 R³ = c₀I + c₁R + c₂R²，且 c₂ = tr R、c₀ = det R：144 份全成立")
print(f"C3 / C4 公式 Z = (y² + yz·c₂ − z²·c₁)·I + z·N 给出 Z·span{{I, R}} = span{{I, N}}：反例 {len(bad)} 个", bad[:3])
print(f"C5 144 份里过 I 的平面共 {len(seen_planes)} 个（期望 576 = 144 × 4）；每个这样的平面里非纯量的规范代表元个数分布: "
      f"{dict(canonical_per_plane)}（期望 {{1: 576}}）；每份里的个数分布: {dict(canonical_per_copy)}（期望 {{4: 144}}）")
print(f"C6 每份里以表上的代表元 R 为生成元的过 I 平面个数分布: {dict(rep_is_generator)}（期望 {{1: 144}}）")
assert dict(planes_per_copy) == {4: 144}
assert bad == []
assert len(seen_planes) == 576 == 144 * 4
assert dict(canonical_per_plane) == {1: 576}
assert dict(canonical_per_copy) == {4: 144}
assert dict(rep_is_generator) == {1: 144}
# 与全部规范代表元对账：576 个 goodRep（N₁₁ = 0 且首个非零分量为 1、过 I 的平面全可逆）
allgood = {m for m in MAT if m[0] == 0 and canonical(m) and good(plane(I9, m))}
print(f"全部规范代表元（goodRep）个数 = {len(allgood)}（期望 576）；与 C5 的 576 个平面的生成元集合相同: "
      f"{allgood == {m for p in seen_planes for m in p if m != I9 and canonical(m)}}")
assert len(allgood) == 576
assert allgood == {m for p in seen_planes for m in p if m != I9 and canonical(m)}
print(f"ALL_OK  用时 {time.time() - T0:.1f} 秒")
