#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""M38 / M39 oracle: 一般子空间的容量不等式（M38）与切片秩 = 3·rk（M39）的数值对应（零第三方依赖）

对应的 Agda 件:
  · src/Sovereign/Algebra/LinearAlgebra/Matrix3SubspaceGF3.agda（M38, 立项书 F-T6c）
      ★ sub-le（切片族至少 (u+1)+n 项）、★★ cap-sub（#{P-项} + (u+1+n) ≤ r）、cap₃、full-le11′（= M37 的 11）
  · src/Sovereign/Algebra/LinearAlgebra/Matrix3F27GF3.agda（M40）
      ★ F27-det（27 个行列式逐个算, 26 个非零元全可逆）、F27-inj、H₈、w / orth、W-eq / W-eq? / W-eq→span、
      ★★ F27-cap（首因子落在 W 里的项数 N 满足 N + 11 ≤ r）、F27-cap⊥
  · src/Sovereign/Algebra/LinearAlgebra/Matrix3SliceRankGF3.agda（M39, 立项书 F-T6d）
      ★ rows-le（线性无关的行数 ≤ 项数）、row₁ / row₂ / row-dep→sum₂ / row₃（行无关见证的三种情形）、
      ★ SL-rows（行族嵌进切片的行）、★ row-wit（见证的搜索）、★★ SL-sum-rank（3·rk ≤ m）、★★ SL-det≥9

本 oracle 不重证任何定理（裁决在 Agda 内核）。它守住四件事, 每条都打印「前提成立数」并断言 > 0:
  甲  行无关见证的搜索（与 row-wit 同形的三步搜索, 用在 Aᵀ 上）在全枚举 19683 个 A 上:
      选出的 n 个 Aᵀ 的行（= A 的列）线性无关; n = rk(A)（与 RankF 一致, 用独立的 RREF 秩 gf3_rank 对账）;
      把它们嵌进切片的行 (σₜ, b) 后这 3n 行线性无关, 且 3n = rank(切片) —— SL-sum-rank 在每个 A 上取等。
      负对照: 把「Aᵀ 的行」换成「A 的行」（我最初把切片的行读成 A 的行, 被类型检查否掉）, 嵌进切片后在部分 A 上线性相关。
  乙  转置恒等式全枚举: det(Aᵀ) = det(A)（19683 个）; xminor(Aᵀ; r,c,p,q) = xminor(A; c,r,q,p)（19683 × 81 组）; rk(Aᵀ) = rk(A)。
  丙  无迹超平面实例（检查件 chk-traceless-9 的数值对应）: 八个生成元都与 I₃ 正交、秩为 8（无迹矩阵共 3⁸ = 6561 个,
      所以无迹超平面是 8 维, 生成元恰好张满）; Laderman 23 项分解里迹为零的首因子 N = 12 个, N + 9 = 21 ≤ 23（余 2）。
  丁  F27 = span{I, N, N²}（N 是 x³ + 2x + 2 的友矩阵）: 27 个元素里非零且不可逆的 0 个; W 的六个生成元（与 Agda 件的 w
      出自同一张表）都满足三条定义方程、秩 6、与 I、N、N² 正交; 三条方程定义的集合有 3⁶ = 729 个矩阵且全部与 I、N、N² 正交
      （所以 W-eq 恰是 F27^⊥）; 第 2 行的三个因变量公式在集合上全部成立; Laderman 23 项里满足三条方程的首因子 N = 1, N + 11 = 12 ≤ 23。
      负对照: 去掉 w₀ 的一个修正项后与 I 不正交; 少一条方程后集合不是 729 个。
  （rank(切片) = 3·rk(A) 的全枚举在 M36 oracle 的乙里, 这里不重复; SL-det≥9 是它在 det ≠ 0 情形的读法:
      det ≠ 0 ⟹ rk = 3 ⟹ 切片秩 9。可逆矩阵的个数 11232 = |GL(3,3)| = 26·18·24 在乙里顺带核对。）

诚实边界: 这些是数值事实, 不是证明。cap-sub / sub-le 本身（「任何分解都满足 …」）无法暴力验证
（分解空间太大）, 定理以 Agda 件与检查件为准; 这里只核对它的前提在具体实例上成立。
用法: python3 engineering/oracle_matrix_subspace_gf3.py
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import oracle_rank3_witness_gf3 as O                 # gf3_rank（RREF 秩, 独立实现）
import oracle_tensor_rank_capacity_gf3 as C          # laderman()
import oracle_matrix_hyperplane_gf3 as H             # as_mat9 / ent / eye / dot3 / MATS3


def transpose(a):
    return tuple(H.ent(a, j, i) for i in range(3) for j in range(3))


def det3(a):
    """3×3 行列式（与 Matrix3DetGF3.det₉ 同一公式）"""
    e = lambda i, j: H.ent(a, i, j)
    return ((e(0, 0) * e(1, 1) * e(2, 2) + e(0, 1) * e(1, 2) * e(2, 0) + e(0, 2) * e(1, 0) * e(2, 1))
            - (e(0, 2) * e(1, 1) * e(2, 0) + e(0, 1) * e(1, 0) * e(2, 2) + e(0, 0) * e(1, 2) * e(2, 1))) % 3


def xminor(a, r, c, p, q):
    """交叉子式（与 Matrix3CrossGF3.xminor 同一公式）: A(r,c)·A(p,q) − A(p,c)·A(r,q)"""
    return (H.ent(a, r, c) * H.ent(a, p, q) - H.ent(a, p, c) * H.ent(a, r, q)) % 3


def rank_of(a):
    return O.gf3_rank([tuple(H.ent(a, i, j) for j in range(3)) for i in range(3)])


def row_wit(m):
    """行无关见证的搜索（与 row-wit 同形）: 返回 (n, σ)。用在 Aᵀ 上时 σ 是 A 的列指标。"""
    if det3(m) != 0:
        return 3, (0, 1, 2)
    piv = next(((r, c) for r in range(3) for c in range(3) if H.ent(m, r, c) != 0), None)
    if piv is None:
        return 0, ()
    r, c = piv
    xm = next(((p, q) for p in range(3) for q in range(3) if xminor(m, r, c, p, q) != 0), None)
    if xm is None:
        return 1, (r,)
    return 2, (r, xm[0])


def slice_rows(a):
    """切片矩阵的 9 行: 行 (a, b) 在列 (k', k) 处 = [b = k]·A[k'][a]"""
    return [[H.ent(a, kp, ab[0]) if ab[1] == k else 0 for kp in range(3) for k in range(3)] for ab in H.POS3]


def embedded_rows(a, sigma):
    """行族 (σₜ, b) 嵌进切片的行: t < n × b < 3, 共 3n 行（与 SL-y / remQuot 的次序一致: 先 b 后 t）"""
    rows = slice_rows(a)
    return [rows[3 * s + b] for b in range(3) for s in sigma]      # 行 (a, b) 的序号是 3a + b


def check_row_wit():
    """甲: 返回 (矩阵数, 见证行不独立的个数, n ≠ rk(A) 的个数, 嵌入行不独立的个数, 3n ≠ rank(切片) 的个数,
    负对照「用 A 的行」里嵌入行线性相关的矩阵数)"""
    m = b1 = b2 = b3 = b4 = neg = 0
    for a in H.MATS3:
        m += 1
        at = transpose(a)
        n, sigma = row_wit(at)
        rows_at = [tuple(H.ent(at, s, j) for j in range(3)) for s in sigma]
        if O.gf3_rank(rows_at) != n:
            b1 += 1
        rk = rank_of(a)
        if n != rk:
            b2 += 1
        emb = embedded_rows(a, sigma)
        if O.gf3_rank([tuple(r) for r in emb]) != 3 * n:
            b3 += 1
        if 3 * n != O.gf3_rank([tuple(r) for r in slice_rows(a)]):
            b4 += 1
        # 负对照: 见证取在 A 的行上（我最初的错法）
        n2, sigma2 = row_wit(a)
        if O.gf3_rank([tuple(r) for r in embedded_rows(a, sigma2)]) != 3 * n2:
            neg += 1
    return m, b1, b2, b3, b4, neg


def check_transpose():
    """乙: 返回 (det 失配数, xminor 失配数, xminor 比较次数, rk 失配数, 可逆矩阵数)"""
    bd = bx = br = nx = inv = 0
    for a in H.MATS3:
        at = transpose(a)
        if det3(at) != det3(a):
            bd += 1
        if det3(a) != 0:
            inv += 1
        if rank_of(at) != rank_of(a):
            br += 1
        for r in range(3):
            for c in range(3):
                for p in range(3):
                    for q in range(3):
                        nx += 1
                        if xminor(at, r, c, p, q) != xminor(a, c, r, q, p):
                            bx += 1
    return bd, bx, nx, br, inv


def traceless_gens():
    """无迹超平面的八个生成元（与检查件 chk-traceless-9 的 w 逐一相同, 行优先 9 元组）"""
    e = H.eye
    add = lambda u, v: tuple((x + y) % 3 for x, y in zip(u, v))
    scale = lambda k, u: tuple((k * x) % 3 for x in u)
    return [e(0, 1), e(0, 2), e(1, 0), e(1, 2), e(2, 0), e(2, 1),
            add(e(0, 0), scale(2, e(1, 1))), add(e(0, 0), scale(2, e(2, 2)))]


def trace(a):
    return sum(H.ent(a, i, i) for i in range(3)) % 3


def check_traceless():
    """丙: 返回 (正交的生成元数, 生成元的秩（9 维空间里的 8 个向量）, 无迹矩阵的总数, Laderman 迹为零的首因子数 N, 首因子总数)

    N = 12 是实测值（我原先凭印象猜 14, 算出来不是）; 无迹矩阵共 3⁸ = 6561 个, 所以无迹超平面是 8 维,
    秩为 8 的 8 个生成元恰好把它张满。"""
    g = traceless_gens()
    I3 = tuple(1 if i == j else 0 for i in range(3) for j in range(3))
    orth = sum(1 for u in g if H.dot3(u, I3) == 0)
    rk = O.gf3_rank([tuple(u) for u in g])
    ntr = sum(1 for a in H.MATS3 if trace(a) == 0)
    A, _, _, _ = C.laderman()
    first = [H.as_mat9(M) for M in A]
    n0 = sum(1 for u in first if trace(u) == 0)
    return orth, rk, ntr, n0, len(first)


N3 = (0, 0, 1, 1, 0, 1, 0, 1, 0)                 # x³ + 2x + 2 的友矩阵
N2 = (0, 1, 0, 0, 1, 1, 1, 0, 1)                 # N·N
I3 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
F27 = (I3, N3, N2)
# W 的六个生成元: [((行, 列), 系数), …]（与 Matrix3F27GF3.agda 的 w 逐项相同）
W_TERMS = (
    (((0, 0), 1), ((2, 0), 1), ((2, 2), 2)),
    (((0, 1), 1), ((2, 0), 2)),
    (((0, 2), 1), ((2, 1), 2)),
    (((1, 0), 1), ((2, 1), 2)),
    (((1, 1), 1), ((2, 2), 2)),
    (((1, 2), 1), ((2, 0), 2), ((2, 1), 2)),
)


def w_gen(sv):
    u = [0] * 9
    for (p, c) in W_TERMS[sv]:
        u[3 * p[0] + p[1]] = c
    return tuple(u)


def eqs(a):
    """W 的三条定义方程的左边"""
    return ((a[0] + a[4] + a[8]) % 3, (a[2] + a[3] + a[5] + a[7]) % 3, (a[1] + a[4] + a[5] + a[6] + a[8]) % 3)


def in_W(a):
    return eqs(a) == (0, 0, 0)


def check_f27():
    """丁: 返回 (F27 的元素数, 非零且不可逆的个数, 满足三条方程的生成元数, 生成元的秩, 与 F27 正交的 (生成元, 基矩阵) 对数,
    三条方程定义的集合的大小, 其中与 F27 不正交的个数, 第 2 行因变量公式不成立的个数, Laderman 里落在集合里的首因子数,
    负对照: 去掉 w₀ 的修正项 −E₂₂ 后与 I 的内积, 少一条方程后的集合大小)"""
    elems = set()
    bad = 0
    for x in range(3):
        for y in range(3):
            for z in range(3):
                a = tuple((x * F27[0][k] + y * F27[1][k] + z * F27[2][k]) % 3 for k in range(9))
                elems.add(a)
                if (x, y, z) != (0, 0, 0) and det3(a) == 0:
                    bad += 1
    gens = [w_gen(sv) for sv in range(6)]
    ok_eq = sum(1 for u in gens if in_W(u))
    rk = O.gf3_rank(gens)
    orth = sum(1 for u in gens for f in F27 if H.dot3(u, f) == 0)
    ws = [a for a in H.MATS3 if in_W(a)]
    notorth = sum(1 for a in ws for f in F27 if H.dot3(a, f) != 0)
    dep_bad = sum(1 for a in ws if (a[6] - (a[0] - a[1] - a[5])) % 3 != 0
                  or (a[7] - (-a[2] - a[3] - a[5])) % 3 != 0 or (a[8] - (-a[0] - a[4])) % 3 != 0)
    A, _, _, _ = C.laderman()
    first = [H.as_mat9(M) for M in A]
    n0 = sum(1 for u in first if in_W(u))
    w0_broken = tuple((v - (2 if k == 8 else 0)) % 3 for k, v in enumerate(gens[0]))   # 去掉 2·E₂₂
    two_eq = sum(1 for a in H.MATS3 if eqs(a)[:2] == (0, 0))
    return len(elems), bad, ok_eq, rk, orth, len(ws), notorth, dep_bad, n0, H.dot3(w0_broken, I3), two_eq


def main():
    m, b1, b2, b3, b4, neg = check_row_wit()
    print("M39 甲 行无关见证的搜索: 全部 %d 个 A 上, 见证行不独立 %d 个, n ≠ rk(A) %d 个, "
          "嵌入切片后的 3n 行不独立 %d 个, 3n ≠ rank(切片) %d 个; 负对照（见证取在 A 的行上）嵌入后线性相关的矩阵 %d 个"
          % (m, b1, b2, b3, b4, neg))
    assert m == 3 ** 9 and b1 == 0 and b2 == 0 and b3 == 0 and b4 == 0 and neg > 0
    bd, bx, nx, br, inv = check_transpose()
    print("M39 乙 转置: det(Aᵀ) = det(A) 失配 %d 个; xminor(Aᵀ; r,c,p,q) = xminor(A; c,r,q,p) 在 %d 组上失配 %d 个; "
          "rk(Aᵀ) = rk(A) 失配 %d 个; det ≠ 0 的 A 有 %d 个（= |GL(3,3)| = 11232）"
          % (bd, nx, bx, br, inv))
    assert bd == 0 and bx == 0 and nx == 3 ** 9 * 3 ** 4 and br == 0 and inv == 26 * 18 * 24
    orth, rk, ntr, n0, tot = check_traceless()
    print("M38 丙 无迹超平面: 八个生成元里与 I₃ 正交的 %d 个, 生成元的秩 %d（无迹矩阵共 %d 个 = 3⁸）; "
          "Laderman %d 项里迹为零的首因子 N = %d, N + 9 = %d ≤ 23"
          % (orth, rk, ntr, tot, n0, n0 + 9))
    assert orth == 8 and rk == 8 and ntr == 3 ** 8 and tot == 23 and n0 == 12 and n0 + 9 <= 23
    el, bad, ok_eq, rk, orth, nws, notorth, dep_bad, n0, broke, two_eq = check_f27()
    print("M40 丁 F27: %d 个元素里非零且不可逆 %d 个; W 的六个生成元里满足三条方程 %d 个, 秩 %d, 与 I/N/N² 正交的对数 %d / 18; "
          "三条方程定义的集合 %d 个（= 3⁶）, 其中与 F27 不正交 %d 个, 第 2 行因变量公式不成立 %d 个; "
          "Laderman 里落在集合里的首因子 N = %d, N + 11 = %d ≤ 23; 负对照: 去掉 w₀ 的修正项后 ⟨w₀, I⟩ = %d, 少一条方程后集合 %d 个"
          % (el, bad, ok_eq, rk, orth, nws, notorth, dep_bad, n0, n0 + 11, broke, two_eq))
    assert el == 27 and bad == 0 and ok_eq == 6 and rk == 6 and orth == 18
    assert nws == 3 ** 6 and notorth == 0 and dep_bad == 0 and n0 == 1 and n0 + 11 <= 23
    assert broke != 0 and two_eq != 3 ** 6
    print("Matrix3 subspace oracle: ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
