#!/usr/bin/env python3
"""好平面在左乘 GL₃(F₃) 下的轨道结构（GF(3) 上全枚举）。

读数（2026-12-16）：
  过 I 的二维全可逆平面 576 个；它们在左乘 GL₃ 下的稳定化子都恰为 2（只有纯量矩阵）；
  轨道 144 个，每个轨道 5,616 个平面（= 11,232 ÷ 2），其中恰 4 个过 I；合计 808,704。
  每个好平面恰 8 个可逆元，其中 4 个是归一化的（首个非零分量为 1）。

这些读数是计数路线「(轨道代表, 归一化可逆矩阵 Y) ↦ Y·P 是双射」的前提：
  Y·P = Y′·P ⇔ Y′⁻¹·Y 保持 P ⇔ Y′⁻¹·Y 是纯量 ⇔ 归一化后 Y′ = Y。

注意排除直线 F₃·I：它的非零元只有 I、2I，也都可逆，但不是平面。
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


ALL = list(itertools.product(R3, repeat=9))
GL = [m for m in ALL if det3(m) != 0]
assert len(GL) == 11232

# 过 I 的二维全可逆平面（N 与 I 线性无关，且 8 个非零元全可逆）
goodI = set()
lines = set()
for n in ALL:
    p = plane(I, n)
    if len(p) < 9:
        lines.add(p)
        continue
    if all(det3(m) != 0 for m in p if m != Z):
        goodI.add(p)
print(f"过 I 的二维全可逆平面 = {len(goodI)}（期望 576）；直线 = {len(lines)}（期望 1）")
assert len(goodI) == 576 and len(lines) == 1

# 每个 P：轨道 S(P) = {Y·P}、稳定化子大小、轨道里过 I 的平面个数
stab = Counter()
orbit_sizes = Counter()
throughI = Counter()
orbits = set()
union = set()
for p in goodI:
    seen = set()
    s = 0
    for y in GL:
        q = frozenset(mul(y, m) for m in p)
        seen.add(q)
        if q == p:
            s += 1
    stab[s] += 1
    orbit_sizes[len(seen)] += 1
    throughI[len(seen & goodI)] += 1
    orbits.add(frozenset(seen))
    union |= seen
print(f"稳定化子大小分布（576 个全量）: {dict(stab)}")
print(f"轨道大小分布: {dict(orbit_sizes)}；每个轨道里过 I 的平面数: {dict(throughI)}")
print(f"轨道数 = {len(orbits)}（期望 144）；好平面总数 = {len(union)}（期望 808704 = 144 × 5616）")
assert dict(stab) == {2: 576}
assert dict(orbit_sizes) == {5616: 576} and dict(throughI) == {4: 576}
assert len(orbits) == 144 and len(union) == 808704 == 144 * 5616

# 每个好平面的可逆元、归一化可逆元个数（全量）
inv_dist = Counter()
nrm_dist = Counter()
for p in union:
    inv_dist[sum(1 for m in p if det3(m) != 0)] += 1
    nrm_dist[sum(1 for m in p if det3(m) != 0 and normalized(m))] += 1
print(f"每个好平面的可逆元个数: {dict(inv_dist)}；归一化可逆元个数: {dict(nrm_dist)}")
assert dict(inv_dist) == {8: 808704} and dict(nrm_dist) == {4: 808704}

print(f"ALL_OK  用时 {time.time() - T0:.1f} 秒")
