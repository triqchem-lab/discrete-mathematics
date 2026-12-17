#!/usr/bin/env python3
"""给 CheckState27 §23 与第③段负控制找具体例子（GF(3) 上全枚举，不手挑数字）。

原子 2 的第③段：Logic/PlaneTransport27（可逆矩阵左乘的搬运）与 Logic/PlaneCanon27 §6
（过 I 的抽象平面 = span{I, r}）。这里挑两个可逆矩阵，并按证明项的计算方式预测
through-X-ex 应当返回的规范代表元；检查件让内核算，再与本脚本的输出对账。

矩阵写成 9 元组，按行读。
"""
import itertools

R3 = range(3)


def det3(m):
    a, b, c, d, e, f, g, h, i = m
    return (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % 3


def mul(x, y):
    return tuple(sum(x[3 * i + k] * y[3 * k + j] for k in R3) % 3 for i in R3 for j in R3)


def add(x, y):
    return tuple((x[t] + y[t]) % 3 for t in range(9))


def scale(c, x):
    return tuple(c * x[t] % 3 for t in range(9))


def inv(c):
    return {1: 1, 2: 2}[c]


def adjugate_inv(m):
    a, b, c, d, e, f, g, h, i = m
    # 伴随矩阵（代数余子式转置），再乘 det 的逆
    cof = (
        (e * i - f * h), -(b * i - c * h), (b * f - c * e),
        -(d * i - f * g), (a * i - c * g), -(a * f - c * d),
        (d * h - e * g), -(a * h - b * g), (a * e - b * d),
    )
    return tuple(inv(det3(m)) * cof[t] % 3 for t in range(9))


I = (1, 0, 0, 0, 1, 0, 0, 0, 1)
O = (0,) * 9
R0 = (0, 0, 1, 0, 1, 1, 1, 1, 0)


def shrink(n):
    return add(scale(-n[0] % 3, I), n)


def coords8(n):
    return n[1], n[2], n[3], n[4], n[5], n[6], n[7], n[8]


def first_nonzero(coords):
    for c in coords:
        if c != 0:
            return c
    return 0


def canon_of_plane_I(n):
    """span{I, N} 的规范代表元：N − N₁₁·I 乘首个非零分量的逆。"""
    s = shrink(n)
    return scale(inv(first_nonzero(coords8(s))), s)


def is_canon(r):
    return r[0] == 0 and first_nonzero(coords8(r)) == 1


def all_invertible_pairs(u, v):
    """span{U, V} 里除零以外全可逆。"""
    return all(det3(add(scale(a, u), scale(b, v))) != 0 for a in R3 for b in R3 if (a, b) != (0, 0))


def show(name, m):
    rows = [" ".join(str(m[3 * i + j]) for j in R3) for i in R3]
    print(f"{name} = ((" + "), (".join(rows) + "))   mk " + " ".join(str(t) for t in m))


ALL = itertools.product(R3, repeat=9)

# X：字典序第一个可逆矩阵
X = next(m for m in ALL if det3(m) != 0)
show("X", X)
print(f"  det X = {det3(X)}")

# 例子 1：平面 = X·span{I, R0}，X = X·I 在平面里。
# 证明项的算法：左乘 X⁻¹ 拉回 span{I, R0}；I = 1·I + 0·R0（InPl-U 给的参数 s = 1 ≠ 0）⇒ 走分支 A，
# 留下 R0，再取 shrink R0 = R0 的规范形。
Xinv = adjugate_inv(X)
assert mul(Xinv, X) == I and mul(X, Xinv) == I
U1, V1 = mul(X, I), mul(X, R0)
show("X·I", U1)
show("X·R0", V1)
assert all_invertible_pairs(U1, V1)
r1 = canon_of_plane_I(R0)
print(f"  例子 1 期望 through-X-ex 返回 r1 = R0：{'是' if r1 == R0 else '否'}（r1 规范：{is_canon(r1)}）")

# X′：字典序第一个使 span{I, X′} 全可逆的矩阵——恰好就是 R0（R0 是字典序第一个 goodRep）
ALL = itertools.product(R3, repeat=9)
Xp = next(m for m in ALL if all_invertible_pairs(I, m))
print(f"字典序第一个使 span{{I, X′}} 全可逆的矩阵就是 R0：{Xp == R0}")

# 例子 2：平面 = span{I, N1}（N1 = R0 + I，§22 已有），N1 在平面里（InPl-V 给的成员关系）。
# 证明项的算法：左乘 N1⁻¹ 拉回 span{N1⁻¹, I}；I = 0·N1⁻¹ + 1·I ⇒ s = 0，走分支 B，留下 N1⁻¹，
# 再取 span{I, N1⁻¹} 的规范形。注意返回的不是 R0：R0 与返回值张成的是不同的过 I 平面，
# 但各自左乘 N1 之后是同一个过 N1 的平面。
N1 = add(R0, I)
show("N1", N1)
print(f"  det N1 = {det3(N1)}   N1₁₁ = {N1[0]}")
N1inv = adjugate_inv(N1)
assert mul(N1inv, N1) == I and mul(N1, N1inv) == I
r2 = canon_of_plane_I(N1inv)
show("N1⁻¹", N1inv)
show("例子 2 期望 through-X-ex 返回的 r2", r2)
print(f"  r2 规范：{is_canon(r2)}；span{{I, r2}} 全可逆：{all_invertible_pairs(I, r2)}；r2 ≠ R0：{r2 != R0}")
print(f"  N1⁻¹ ∈ span{{I, R0}}：{any(add(scale(a, I), scale(b, R0)) == N1inv for a in R3 for b in R3)}"
      f"（所以 span{{I, N1⁻¹}} 与 span{{I, R0}} 不是同一平面）")
plane = {add(scale(a, N1), add(scale(b, mul(N1, r2)), O)) for a in R3 for b in R3}
want = {add(scale(a, I), scale(b, N1)) for a in R3 for b in R3}
print(f"  span{{N1, N1·r2}} = span{{I, N1}}：{plane == want}")
assert is_canon(r2) and all_invertible_pairs(I, r2) and r2 != R0 and plane == want

# 负控制用的读数
E11 = (1, 0, 0, 0, 0, 0, 0, 0, 0)
print("负控制读数：")
print(f"  det E₁₁ = {det3(E11)}；det (1·(E₁₁·I) + 0·(E₁₁·R0)) = {det3(mul(E11, I))}"
      f"（span{{I, R0}} 全可逆为真：{all_invertible_pairs(I, R0)}；左乘奇异矩阵后全可逆不再保持）")
linO = add(scale(1, O), scale(0, mul(O, R0)))
print(f"  零矩阵：1·O + 0·(O·R0) 的 (1 , 3) 位 = {linO[2]}，R0 的 (1 , 3) 位 = {R0[2]}"
      f"（存在性的结论「span{{U, V}} = span{{X, X·r}}」对 X = O 为假）")
N = (0, 0, 0, 0, 0, 0, 0, 1, 0)
print(f"  N = mk 0 0 0 0 0 0 0 1 0：N 规范（{is_canon(N)}），I ∈ span{{I, N}}，det (0·I + 1·N) = {det3(N)}"
      f"（过 I 但不全可逆；plane-with-I 的 GoodPair 前提排除它）")
print("ALL_OK")
