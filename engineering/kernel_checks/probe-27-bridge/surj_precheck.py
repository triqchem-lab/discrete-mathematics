#!/usr/bin/env python3
"""满射的拼接——按内核定义逐步重走的核对（只读、零外部依赖）。

对应要写进内核的陈述（Logic.PlaneSurj27；记号同 Logic.PlaneCanon27 / PlaneTransport27 / F27Reps / PlaneOrbits27 / PlaneSameOrbit27）：
  S1 GoodPair U V ⇒ det U ≠ 0、det V ≠ 0（过 I 的 3,456 个无特征值矩阵 n 各配 48 组基，共 165,888 组；
     同一个平面被它的 6 个非纯量元各数一次，去重后是 576 × 48 = 27,648 组）
  S2 det(c·M) = c·det(M)（c = 1、2，全部 3⁹ 个矩阵）——此前「已在全部矩阵上核过」没有留下脚本，这里留记录
  S3 det W ≠ 0 ⇒ 9 个坐标里首个非零分量 f ≠ 0；nrm?(f·W) 为真（trit-inv 在非零元上不变）；
     归一化的可逆矩阵恰 5,616 个（与 Logic.NrmCount27 的计数同一 predicate 的读数）
  S4 全部 576 个过 I 的好平面的规范代表元都落在表里恰一份里；每份恰 4 个。参数 (x , y , z) 的 x 一般不为零
     （规范代表元的 I 分量 = −c·(N₀)₀₀），所以内核里必须先做剪切：span{I , r} = span{I , y·R + z·R²}
     ——我起初在断言里写了 x = 0，被这条断言拦下
  S5 整条链（每个代表元 20 组随机基，共 2,880 个好平面）：
       好平面 span{U , V} → X = U → r = 过 I 的平面 X⁻¹·P 的规范代表元 → r ∈ S(repOf k)、参数 (x , y , z)
       → Z（同轨道引理的 Z）→ W = U·Z → f、c → Y = c·W：
       det W ≠ 0、nrm?(Y) 为真、det Y ≠ 0、span{U , V} = span{Y , Y·repOf k}，且 k 与造这个平面时用的相同
  末尾打印 CheckState27 §27、§28 与负控制用的实例数值（A；A′ = 同一平面、生成元整体乘 2，规范坐标与 A 相同；B）

矩阵写成 9 元组，按行读。
"""
import itertools
import random
import time
from collections import Counter

R3 = range(3)
T0 = time.time()
I9 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
Z9 = (0,) * 9
MAT = list(itertools.product(R3, repeat=9))
TRIP = list(itertools.product(R3, repeat=3))
NS_TRIP = [s for s in TRIP if (s[1], s[2]) != (0, 0)]
assert len(MAT) == 19683 and len(NS_TRIP) == 24


def add(x, y):
    return tuple((a + b) % 3 for a, b in zip(x, y))


def smul(k, x):
    return tuple((k * a) % 3 for a in x)


def neg(x):
    return tuple((-a) % 3 for a in x)


def mul(x, y):
    return tuple(sum(x[3 * i + k] * y[3 * k + j] for k in R3) % 3 for i in R3 for j in R3)


def lin2(a, b, u, v):
    """PlaneCanon27.lin₂：a·U ⊕ b·V。"""
    return add(smul(a, u), smul(b, v))


def plane(u, v):
    return frozenset(lin2(a, b, u, v) for a in R3 for b in R3)


def det9(a, b, c, d, e, f, g, h, i):
    """Matrix3DetGF3.det₉：((aei + bfg) + cdh) − ((ceg + bdi) + afh)。"""
    return ((a * e * i + b * f * g + c * d * h) - (c * e * g + b * d * i + a * f * h)) % 3


def det(m):
    return det9(*m)


def inv(m):
    """可逆矩阵的逆：det⁻¹ · adj（F₃ 里非零元的逆是它自己）。"""
    a, b, c, d, e, f, g, h, i = m
    dt = det(m)
    assert dt != 0, m
    adj = ((e * i - f * h) % 3, (c * h - b * i) % 3, (b * f - c * e) % 3,
           (f * g - d * i) % 3, (a * i - c * g) % 3, (c * d - a * f) % 3,
           (d * h - e * g) % 3, (b * g - a * h) % 3, (a * e - b * d) % 3)
    x = smul(dt, adj)
    assert mul(m, x) == I9 and mul(x, m) == I9, m
    return x


def good_pair(u, v):
    return all(det(lin2(a, b, u, v)) != 0 for a in R3 for b in R3 if (a, b) != (0, 0))


def no_root(m):
    """无 F₃ 特征值（与 noEig 同判据，Logic.F27Gen 用的是这个形状）。"""
    return all(det(add(m, smul(r, I9))) != 0 for r in R3)


def span_par(n, n2, s):
    """F27Copies.span-par：x·I + (y·N + z·N²)。"""
    x, y, z = s
    return add(add(smul(x, I9), smul(y, n)), smul(z, n2))


def rep_param(n, n2):
    """F27Copies.span-rep-param：非纯量参数里使成员字典序最小的那个（同 same_orbit_precheck.py）。"""
    return min(NS_TRIP, key=lambda s: span_par(n, n2, s))


def first_nonzero(xs):
    """MatrixEnum27.firstNonZero。"""
    for x in xs:
        if x != 0:
            return x
    return 0


def coords8(m):
    """PlaneCanon27.coords₈：(0 , 1) (0 , 2) (1 , 0) (1 , 1) (1 , 2) (2 , 0) (2 , 1) (2 , 2)。"""
    return [m[1], m[2], m[3], m[4], m[5], m[6], m[7], m[8]]


def shrink(m):
    """PlaneCanon27.shrink：lin₂ (−m₀₀) 1 I M。"""
    return lin2((-m[0]) % 3, 1, I9, m)


def canon_rep(n):
    """PlaneCanon27.canon-ex 的代表元：shrink 后按 8 个坐标里首个非零分量数乘（trit-inv 在非零元上不变）。"""
    s = shrink(n)
    f = first_nonzero(coords8(s))
    assert f != 0, n
    return smul(f, s)


def nrm(m):
    """PlaneOrbits27.nrm?：9 个坐标里首个非零分量为 1。"""
    return first_nonzero(list(m)) == 1


def xp_of(y, z, c1_, c2_):
    return (y * y + y * z * c2_ - z * z * c1_) % 3


# ---------- S1：GoodPair ⇒ 两个生成元都可逆（过 I 的好平面的全部基）----------
IRR = [m for m in MAT if no_root(m)]
assert len(IRR) == 3456
c1 = Counter()
seen1 = set()
for n in IRR:
    for a, b, cc, d in itertools.product(R3, repeat=4):
        if (a * d - b * cc) % 3 == 0:
            continue
        u, v = lin2(a, b, I9, n), lin2(cc, d, I9, n)
        assert good_pair(u, v), (n, a, b, cc, d)
        assert det(u) != 0 and det(v) != 0, (n, a, b, cc, d)
        c1["pairs"] += 1
        seen1.add((u, v))
assert c1["pairs"] == 3456 * 48 and len(seen1) == 576 * 48, (c1, len(seen1))
print(f"S1 OK：过 I 的好平面配全部基，共 {c1['pairs']} 组生成元（去重 {len(seen1)} 组）都满足 GoodPair，"
      f"且两个生成元的行列式都不为零")

# ---------- S2：det(c·M) = c·det(M) ----------
c2 = Counter()
for m in MAT:
    for c in (1, 2):
        assert det(smul(c, m)) == (c * det(m)) % 3, (m, c)
        c2[c] += 1
assert det(smul(2, I9)) == 2
print(f"S2 OK：det(c·M) = c·det(M) 在全部 3⁹ 个矩阵、c = 1、2 上成立（{sum(c2.values())} 次比较）；det(2·I) = 2")

# ---------- S3：可逆 ⇒ 首个非零分量不为零，数乘后归一化 ----------
c3 = Counter()
for m in MAT:
    if det(m) == 0:
        continue
    f = first_nonzero(list(m))
    assert f != 0, m
    assert nrm(smul(f, m)), m
    c3["inv"] += 1
    c3["nrm"] += nrm(m)
assert c3["inv"] == 11232 and c3["nrm"] == 5616, c3
print(f"S3 OK：{c3['inv']} 个可逆矩阵的首个非零分量都不为零，数乘后都归一化；其中本来就归一化的 {c3['nrm']} 个")

# ---------- S4：576 个规范代表元各落在表里恰一份里 ----------
reps = sorted({span_par(n, mul(n, n), rep_param(n, mul(n, n))) for n in IRR})
assert len(reps) == 144
copy_of = {}
c4 = Counter()
cx = Counter()
for n in IRR:
    r = canon_rep(n)
    assert plane(I9, r) == plane(I9, n) and no_root(r) and r[0] == 0
    R = span_par(r, mul(r, r), rep_param(r, mul(r, r)))
    assert R in reps, (r, R)
    ss = [s for s in TRIP if span_par(R, mul(R, R), s) == r]
    assert len(ss) == 1, (r, R, ss)
    assert plane(I9, r) == plane(I9, span_par(R, mul(R, R), (0, ss[0][1], ss[0][2]))), (r, R, ss)
    if r not in copy_of:                       # 同一个平面的 6 个非纯量元给出同一个代表元：每个代表元只数一次
        cx["x=0" if ss[0][0] == 0 else "x≠0"] += 1
        c4[R] += 1
    assert copy_of.setdefault(r, R) == R
assert len(copy_of) == 576 and len(c4) == 144 and sorted(set(c4.values())) == [4]
print(f"S4 OK：{len(c4)} 份、{len(copy_of)} 个规范代表元各落在表里恰一份里，每份恰 4 个；"
      f"参数的 I 分量为零的 {cx['x=0']} 个、不为零的 {cx['x≠0']} 个（剪切是必需的）")

# ---------- S5：整条链（2,880 个好平面）----------
rng = random.Random(20261217)
c5 = Counter()


def chain(u, v):
    """按内核的构造走一遍，返回 (R, 参数, Z, W, Y)。"""
    assert good_pair(u, v)
    x = u
    r = canon_rep(mul(inv(x), v))            # through-X-ex：过 I 的平面 span{I , X⁻¹·V} 的规范代表元
    assert plane(I9, r) == plane(I9, mul(inv(x), v))          # SamePlane I r I (X⁻¹·V)
    assert plane(mul(x, I9), mul(x, r)) == plane(u, v)        # SamePlane U V X (X·r)
    R = span_par(r, mul(r, r), rep_param(r, mul(r, r)))
    assert R in reps
    ss = [s for s in TRIP if span_par(R, mul(R, R), s) == r]
    assert len(ss) == 1
    x_, y_, z_ = ss[0]
    cube = [s for s in TRIP if span_par(R, mul(R, R), s) == mul(mul(R, R), R)]
    assert len(cube) == 1
    c0_, c1_, c2_ = cube[0]
    if z_ != 0:
        zmat = lin2(xp_of(y_, z_, c1_, c2_), z_, I9, span_par(R, mul(R, R), (0, y_, z_)))
    else:
        assert y_ != 0
        zmat = I9
    assert det(zmat) != 0
    w = mul(u, zmat)
    assert det(w) != 0
    f = first_nonzero(list(w))
    assert f != 0
    ymat = smul(f, w)
    assert nrm(ymat) and det(ymat) != 0
    assert det(ymat) == (f * det(w)) % 3
    assert plane(ymat, mul(ymat, R)) == plane(u, v)
    return R, (x_, y_, z_), zmat, w, ymat


for k0, R in enumerate(reps):
    for _ in range(20):
        while True:
            y0 = tuple(rng.randrange(3) for _ in range(9))
            if det(y0) != 0:
                break
        y0r = mul(y0, R)
        while True:
            a, b, cc, d = (rng.randrange(3) for _ in range(4))
            if (a * d - b * cc) % 3 != 0:
                break
        u, v = lin2(a, b, y0, y0r), lin2(cc, d, y0, y0r)
        R2, s, zmat, w, ymat = chain(u, v)
        assert R2 == R, (k0, R2)
        assert plane(ymat, mul(ymat, R)) == plane(y0, y0r)
        c5["z≠0" if s[2] != 0 else "z=0"] += 1
        c5["rescaled" if first_nonzero(list(w)) == 2 else "kept"] += 1
assert sum(c5[k] for k in ("z≠0", "z=0")) == 144 * 20 and c5["z≠0"] > 0 and c5["z=0"] > 0
assert c5["rescaled"] > 0 and c5["kept"] > 0
print(f"S5 OK：{144 * 20} 个好平面整条链走通（z ≠ 0 的 {c5['z≠0']} 个、z = 0 的 {c5['z=0']} 个；"
      f"W 需要数乘的 {c5['rescaled']} 个、不需要的 {c5['kept']} 个），k 与造平面时用的相同")

# ---------- 检查件与负控制用的实例 ----------
R0 = (0, 0, 1, 0, 1, 1, 1, 1, 0)                       # 内核里 repOf fzero 的 9 个坐标（Logic.PlaneSameOrbit27 的检查件用过）
assert R0 in reps and span_par(R0, mul(R0, R0), rep_param(R0, mul(R0, R0))) == R0
print("实例 A（k = 0，Y₀ = (2 , 0 , 0 , 0 , 1 , 0 , 0 , 0 , 1)，基就是 (Y₀ , Y₀·R₀)）：")
y0 = (2, 0, 0, 0, 1, 0, 0, 0, 1)
u, v = y0, mul(y0, R0)
R2, s, zmat, w, ymat = chain(u, v)
print("   U =", u, " V =", v, " 参数 =", s, " Z =", zmat, " f =", first_nonzero(list(w)), " Y =", ymat)
# 同一个平面的另一组生成元（整体数乘 2）：走完整条链给出的规范坐标必须相同（Logic.PlaneBij27 检查件实例用）
u2, v2 = smul(2, u), smul(2, v)
assert plane(u2, v2) == plane(u, v)
Rb, sb, zb, wb, yb = chain(u2, v2)
assert (Rb, sb, yb) == (R2, s, ymat)
print("实例 A′（同一平面、生成元整体乘 2）：参数 =", sb, " Y =", yb, "——与实例 A 相同")
print("实例 B（k = 0，Y₀ = I，基是 (I , N)，N = span-par R₀ R₀² (x , 1 , 1)）：")
for x in R3:
    nmat = span_par(R0, mul(R0, R0), (x, 1, 1))
    R2, s, zmat, w, ymat = chain(I9, nmat)
    print(f"   x = {x}：N = {nmat} 参数 = {s} Z = {zmat} f = {first_nonzero(list(w))} Y = {ymat}")
print(f"ALL_OK  用时 {time.time() - T0:.1f} 秒")
