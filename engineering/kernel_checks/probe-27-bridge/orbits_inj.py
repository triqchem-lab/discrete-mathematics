#!/usr/bin/env python3
"""第④段第二小步的全枚举读数：归一化的可逆矩阵由它给出的平面唯一确定。

读数（2026-12-16）：
  可逆矩阵 11,232 个，其中归一化的（9 个坐标里首个非零分量为 1）5,616 个；
  每个纯量陪集 {Y, 2·Y} 里恰一个归一化。
  对 576 个过 I 的二维全可逆平面 P 中的每一个，Y ↦ Y·P 在归一化可逆矩阵上是单射：
  给出的平面两两不同，恰 5,616 个（= 轨道的大小，见 planes_orbits.py）。
  去掉「Y′ 归一化」之后结论是假的：Y′ = 2·Y 可逆、给出同一个平面，但 Y′ ≠ Y。

这些读数对应 Logic.PlaneOrbits27 的 nrm-orbit-inj 与 neg/NegPlaneOrbitsNeedsNrm.agda；
脚本末尾给出这两个文件用的实例数值（R₀ 的取值抄自 CheckState27）。
矩阵写成 9 元组，按行读。
"""
import itertools
import time
from collections import Counter

R3 = range(3)
T0 = time.time()


def det3(m):
    a, b, c, d, e, f, g, h, i = m
    return (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % 3


def mul(x, y):
    return tuple(sum(x[3 * i + k] * y[3 * k + j] for k in R3) % 3 for i in R3 for j in R3)


def add(x, y):
    return tuple((x[t] + y[t]) % 3 for t in range(9))


def sc(c, x):
    return tuple(c * x[t] % 3 for t in range(9))


def normalized(m):
    return next(t for t in m if t != 0) == 1


I = (1, 0, 0, 0, 1, 0, 0, 0, 1)
Z = (0,) * 9


def plane(u, v):
    return frozenset(add(sc(a, u), sc(b, v)) for a in R3 for b in R3)


def act(y, p):
    return frozenset(mul(y, m) for m in p)


ALL = list(itertools.product(R3, repeat=9))
GL = [m for m in ALL if det3(m) != 0]
NRM = [y for y in GL if normalized(y)]
print(f"可逆矩阵 {len(GL)}（期望 11232）；归一化可逆矩阵 {len(NRM)}（期望 5616）")
assert len(GL) == 11232 and len(NRM) == 5616

# 每个纯量陪集 {Y, 2·Y} 里恰一个归一化
coset = Counter(sum(1 for m in (y, sc(2, y)) if normalized(m)) for y in GL)
print(f"纯量陪集里归一化矩阵的个数分布: {dict(coset)}")
assert dict(coset) == {1: 11232}

# 过 I 的二维全可逆平面（排除直线 F₃·I）
goodI = set()
for n in ALL:
    p = plane(I, n)
    if len(p) < 9:
        continue
    if all(det3(m) != 0 for m in p if m != Z):
        goodI.add(p)
print(f"过 I 的二维全可逆平面 = {len(goodI)}（期望 576）")
assert len(goodI) == 576

# 单射：对每个 P，归一化 Y 给出的平面两两不同
sizes = Counter()
fib = Counter()
for p in goodI:
    pre = {}
    for y in NRM:
        pre.setdefault(act(y, p), []).append(y)
    sizes[len(pre)] += 1
    fib.update(len(v) for v in pre.values())
print(f"每个 P 由归一化 Y 给出的不同平面数: {dict(sizes)}；每个这样的平面的归一化原像个数: {dict(fib)}")
assert dict(sizes) == {5616: 576}
assert dict(fib) == {1: 576 * 5616}

# 实例数值：R₀ = mk T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀（CheckState27），R₂ = 2·R₀
R0 = (0, 0, 1, 0, 1, 1, 1, 1, 0)
R02 = mul(R0, R0)
R2 = sc(2, R0)
P = plane(I, R0)
print(f"R₀·R₀ = {R02}")
print(f"det R₀ = {det3(R0)}；det (2·R₀) = {det3(R2)}；归一化：R₀ {normalized(R0)}，2·R₀ {normalized(R2)}")
print(f"span{{I, R₀}} 是过 I 的二维全可逆平面: {P in goodI}；Y·P 与 2Y·P 是同一个平面: {act(R0, P) == act(R2, P)}")
print(f"结论为假的位置 (0 , 2)：R₀ = {R0[2]}，T₂ ⊗ R₀ = {(2 * R0[2]) % 3}")
assert P in goodI
assert normalized(R0) and det3(R2) != 0 and not normalized(R2)
assert act(R0, P) == act(R2, P) and R0 != R2

print(f"ALL_OK  用时 {time.time() - T0:.1f} 秒")
