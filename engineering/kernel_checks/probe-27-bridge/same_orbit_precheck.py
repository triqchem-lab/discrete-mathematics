#!/usr/bin/env python3
"""同轨道引理的三小步——按内核定义展开的全枚举核对（只读、零外部依赖）。

对应要写进内核的陈述（Logic.PlaneSameOrbit27；记号同 Logic.F27Copies / F27Reps / PlaneCanon27）：
  K1 noEig-diag        对角线整体平移 s：noEig(M) = noEig(M + s·I)（λ ↦ λ − s 在 F₃ 里是置换）
  K2 no-eigᵐ→GoodPair  无特征值的 M：span{I, M} 的 9 个非零元全部可逆；反过来也成立（个数都是 3456）
  K3 d = 0 时的系数关系（c₀ c₁ c₂ y z 自由取值，z ≠ 0）：
                       x′·b − z·a = 0 ⇒ a = (b·z)·x′ 且 b = (b·z)·z
  K4 基变换的逆公式（s t a b x′ z 自由取值）：
                       α = (s·b − t·a)·d、β = (t·x′ − s·z)·d、d = x′·b − z·a 时
                       α·x′ + β·a = s·d²，α·z + β·b = t·d²
  K5 表上 144 份逐一核对（真实代表元 R，c 取自 R³ = c₀·I + c₁·R + c₂·R²）：
                       z ≠ 0 时 Z = x′·I + z·N₀ 可逆、Z·R = a·I + b·N₀、d ≠ 0，
                       且 (s , t) ↦ (α , β) 是 span{I, N₀} 在基 (Z , Z·R) 下的坐标（逐位相等）；
                       z = 0（y ≠ 0）时 span{I, N} = span{I, R}；
                       另外：x 不影响平面（剪切），且剪切不改变 noEig
  K6 R = k·I 时 N₀ = y·R + z·R² 是纯量 (y·k + z·k²)·I，而纯量都有特征值
  K7 内核里直接交给求解器的小恒等式：对角线的四条平移、lin₂ 的系数数乘、纯量合成、d-zero-coef 的两条

矩阵写成 9 元组，按行读。noEig 照 OrbitCount27.noEig 的定义子句写：((M − I) ∧ (M + I)) ∧ M。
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


def smul(k, x):
    return tuple((k * a) % 3 for a in x)


def mul(x, y):
    return tuple(sum(x[3 * i + k] * y[3 * k + j] for k in R3) % 3 for i in R3 for j in R3)


def det9(a, b, c, d, e, f, g, h, i):
    """Matrix3DetGF3.det₉：(((a·e·i + b·f·g) + c·d·h) + negate((c·e·g + b·d·i) + a·f·h))。"""
    return ((a * e * i + b * f * g + c * d * h) - (c * e * g + b * d * i + a * f * h)) % 3


def det(m):
    return det9(*m)


def nzB(t):
    return t != 0


def noEig(a, b, c, d, e, f, g, h, i):
    """OrbitCount27.noEig 的定义子句：(nzB(M − I) ∧ nzB(M − 2·I)) ∧ nzB(M)，这里 a ⊕ T₂ = a + 2、a ⊕ T₁ = a + 1。"""
    m1 = det9((a + 2) % 3, b, c, d, (e + 2) % 3, f, g, h, (i + 2) % 3)
    m2 = det9((a + 1) % 3, b, c, d, (e + 1) % 3, f, g, h, (i + 1) % 3)
    m0 = det9(a, b, c, d, e, f, g, h, i)
    return (nzB(m1) and nzB(m2)) and nzB(m0)


def no_eig_m(m):
    """F27Copies.no-eigᵐ：按 9 个位置读。"""
    return noEig(*m)


def span_par(n, n2, s):
    """F27Copies.span-par：x·I + (y·N + z·N²)。"""
    x, y, z = s
    return add(add(smul(x, I9), smul(y, n)), smul(z, n2))


def plane(u, v):
    return frozenset(add(smul(a, u), smul(b, v)) for a in R3 for b in R3)


def no_root(m):
    return all(det(add(m, smul(r, I9))) != 0 for r in R3)


MAT = list(itertools.product(R3, repeat=9))
TRIP = list(itertools.product(R3, repeat=3))
NS_TRIP = [s for s in TRIP if (s[1], s[2]) != (0, 0)]
assert len(MAT) == 19683 and len(NS_TRIP) == 24


def rep_param(n, n2):
    return min(NS_TRIP, key=lambda s: span_par(n, n2, s))


# ---------- K1：对角线整体平移不改变 noEig ----------
IRR = [m for m in MAT if no_root(m)]
assert len(IRR) == 3456
c1 = Counter()
for m in MAT:
    for s in R3:
        a, b, c, d, e, f, g, h, i = m
        shifted = noEig((a + s) % 3, b, c, d, (e + s) % 3, f, g, h, (i + s) % 3)
        assert shifted == noEig(*m), (m, s)
        c1[(s, noEig(*m))] += 1
assert c1[(1, True)] == c1[(2, True)] == 3456 and c1[(0, True)] == 3456
print(f"K1 OK：3⁹ × 3 种平移全部一致；其中 s ≠ 0 且 M 无特征值的 {c1[(1, True)] + c1[(2, True)]} 例（非空泛）")

# ---------- K2：无特征值 ⇔ span{I, M} 全可逆 ----------
cnt_noeig = cnt_good = 0
for m in MAT:
    ne = noEig(*m)
    gd = all(det(add(smul(a, I9), smul(b, m))) != 0 for a in R3 for b in R3 if (a, b) != (0, 0))
    assert ne == gd, (m, ne, gd)
    cnt_noeig += ne
    cnt_good += gd
assert cnt_noeig == cnt_good == 3456
print(f"K2 OK：无特征值 {cnt_noeig} 个 = span{{I, M}} 全可逆 {cnt_good} 个，两判据在 3⁹ 上逐个相同")

# ---------- K3：d = 0 ⇒ a = (b·z)·x′、b = (b·z)·z（c₀ c₁ c₂ y z 自由）----------
def xp_of(y, z, c1_, c2_):
    return (y * y + y * z * c2_ - z * z * c1_) % 3


def a_of(z, c0_):
    return (z * z * c0_) % 3


def b_of(y, z, c2_):
    return (y + z * c2_) % 3


c3 = Counter()
for c0_, c1_, c2_, y, z in itertools.product(R3, repeat=5):
    if z == 0:
        continue
    xp, a_, b_ = xp_of(y, z, c1_, c2_), a_of(z, c0_), b_of(y, z, c2_)
    d = (xp * b_ - z * a_) % 3
    c3[d] += 1
    if d == 0:
        k = (b_ * z) % 3
        assert a_ == (k * xp) % 3 and b_ == (k * z) % 3, (c0_, c1_, c2_, y, z)
    # b = (b·z)·z 不依赖 d
    assert b_ == (b_ * z * z) % 3
assert c3[0] > 0 and c3[0] + c3[1] + c3[2] == 162
print(f"K3 OK：z ≠ 0 的 162 种取值里 d = 0 的有 {c3[0]} 种（非空泛），系数关系全部成立；d 的分布 {dict(sorted(c3.items()))}")

# ---------- K4：基变换的逆公式（s t a b x′ z 自由）----------
n4 = 0
for s, t, a_, b_, xp, z in itertools.product(R3, repeat=6):
    d = (xp * b_ - z * a_) % 3
    alpha = ((s * b_ - t * a_) * d) % 3
    beta = ((t * xp - s * z) * d) % 3
    lhs = (alpha * xp + beta * a_) % 3
    rhs = (alpha * z + beta * b_) % 3
    assert lhs == (s * d * d) % 3 and rhs == (t * d * d) % 3, (s, t, a_, b_, xp, z)
    n4 += 1
assert n4 == 729
print(f"K4 OK：3⁶ = {n4} 种取值全部成立（两条多项式恒等式）")

# ---------- K5：表上 144 份逐一核对 ----------
reps = sorted({span_par(n, mul(n, n), rep_param(n, mul(n, n))) for n in IRR})
assert len(reps) == 144
c5 = Counter()
for R in reps:
    R2 = mul(R, R)
    cube = [s for s in TRIP if span_par(R, R2, s) == mul(R2, R)]
    assert len(cube) == 1
    c0_, c1_, c2_ = cube[0]
    for (x, y, z) in TRIP:
        N = span_par(R, R2, (x, y, z))
        N0 = span_par(R, R2, (0, y, z))
        # 剪切：x 不影响平面，也不影响 noEig
        assert plane(I9, N) == plane(I9, N0)
        assert no_eig_m(N) == no_eig_m(N0)
        c5["shear"] += 1
        if (y, z) == (0, 0):
            assert not no_eig_m(N)
            c5["scalar"] += 1
            continue
        assert no_eig_m(N)
        if z == 0:
            # y ≠ 0：span{I, N} = span{I, R}
            assert plane(I9, N) == plane(I9, R)
            c5["z=0"] += 1
            continue
        xp, a_, b_ = xp_of(y, z, c1_, c2_), a_of(z, c0_), b_of(y, z, c2_)
        Z = add(smul(xp, I9), smul(z, N0))
        ZR = mul(Z, R)
        assert ZR == add(smul(a_, I9), smul(b_, N0)), (R, x, y, z)
        assert det(Z) != 0
        d = (xp * b_ - z * a_) % 3
        assert d != 0, (R, x, y, z)
        img = set()
        for s, t in itertools.product(R3, repeat=2):
            alpha = ((s * b_ - t * a_) * d) % 3
            beta = ((t * xp - s * z) * d) % 3
            M = add(smul(s, I9), smul(t, N0))
            assert add(smul(alpha, Z), smul(beta, ZR)) == M, (R, x, y, z, s, t)
            img.add((alpha, beta))
        assert len(img) == 9
        # 两个方向：span{Z, ZR} = span{I, N₀}
        assert plane(Z, ZR) == plane(I9, N0)
        c5["z≠0"] += 1
# 每份 27 组参数：纯量 3 组；z = 0、y ≠ 0 的 3 × 2 = 6 组；z ≠ 0 的 3 × 3 × 2 = 18 组
assert c5["z≠0"] == 144 * 18 and c5["z=0"] == 144 * 6 and c5["scalar"] == 144 * 3 and c5["shear"] == 144 * 27
print(f"K5 OK：144 份里 z ≠ 0 的 {c5['z≠0']} 种（每种 9 组坐标逐位相等）、z = 0 的 {c5['z=0']} 种、"
      f"剪切 {c5['shear']} 种（平面集合相等且 noEig 不变）")

# ---------- K6：R = k·I ⇒ N₀ 是纯量，且纯量都有特征值 ----------
for y, z, k in itertools.product(R3, repeat=3):
    R = smul(k, I9)
    N0 = add(smul(y, R), smul(z, mul(R, R)))
    assert N0 == smul((y * k + z * k * k) % 3, I9)
    assert not no_eig_m(N0)
print("K6 OK：R = k·I 时 N₀ = (y·k + z·k²)·I，27 种取值全部有特征值")

# ---------- K7：内核里直接交给求解器的几条小恒等式（照定义子句写）----------
def add3(x, y):
    return (x + y) % 3


def mul3(x, y):
    return (x * y) % 3


def neg3(x):
    return (-x) % 3


for a in R3:
    assert add3(add3(a, 1), 2) == a and add3(add3(a, 1), 1) == add3(a, 2)
    assert add3(add3(a, 2), 2) == add3(a, 1) and add3(add3(a, 2), 1) == a
    assert add3(mul3(a, 1), 0) == a                      # (x ⊗ T₁) ⊕ T₀ ≡ x 的非对角位：x ⊗ T₀
n7 = 0
for k_, a_, b_, u_, v_ in itertools.product(R3, repeat=5):
    lhs = add3(mul3(mul3(k_, a_), u_), mul3(mul3(k_, b_), v_))          # lin₂ (k·a) (k·b) U V
    assert lhs == mul3(k_, add3(mul3(a_, u_), mul3(b_, v_)))
    n7 += 1
for y_, k_, z_, t_ in itertools.product(R3, repeat=4):
    lhs = add3(mul3(y_, mul3(k_, t_)), mul3(z_, mul3(mul3(k_, k_), t_)))
    assert lhs == mul3(add3(mul3(y_, k_), mul3(z_, mul3(k_, k_))), t_)
# d-zero-coef：z 取字面量 1、2 时 b = (b·z)·z 且 (b·z)·x′ − z·d = a（d 任意）
c7 = 0
for c0_, c1_, c2_, y_ in itertools.product(R3, repeat=4):
    for z_ in (1, 2):
        xp, a_, b_ = xp_of(y_, z_, c1_, c2_), a_of(z_, c0_), b_of(y_, z_, c2_)
        d = (xp * b_ - z_ * a_) % 3
        assert b_ == (b_ * z_ * z_) % 3
        # 正确的符号是 k·x′ − z·d = a（第一版把 z·d 的符号写反，被这条断言拦下）
        assert (b_ * z_ * xp - z_ * d) % 3 == a_
        assert ((b_ * z_ * xp + z_ * d) % 3 == a_) == (d == 0)
        c7 += 1
assert n7 == 243 and c7 == 162
print(f"K7 OK：对角线的四条小平移恒等式（3 个取值）；lin₂ 的系数数乘（3⁵ = {n7}）；纯量合成（3⁴）；"
      f"d-zero-coef 的两条恒等式（z 取 1、2，共 {c7} 种）")

print(f"ALL_OK  用时 {time.time() - T0:.1f} 秒")
