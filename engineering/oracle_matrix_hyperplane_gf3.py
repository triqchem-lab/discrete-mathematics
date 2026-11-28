#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""M36 oracle: 超平面上的限制张量与直线容量 —— 切片、投影、Laderman 分解上每条直线的项数（零第三方依赖）

对应的 Agda 件: src/Sovereign/Algebra/LinearAlgebra/Matrix3HyperplaneGF3.agda（M36, 立项书 F-T6）
  · SL / SL-eval（切片求值公式 SL A (a,b) (k',k) = [b=k]·A_{k'a}, 即 SL A = Aᵀ ⊗ I₃）、SL-lin、SL-zero
  · ★ SL-not-2（非零 A 的切片不是两个秩一项之和）
  · prj（投影到 ker a₀）与它的三条性质、rank-slice（缩合限制）
  · ★★ hyp-le10（限制到超平面的张量至少 10 项）、★★ line-capacity（N + 10 ≤ r）

本 oracle 不重证任何定理（裁决在 Agda 内核）。它守住四件事, 每条都打印「前提成立数」并断言 > 0:
  甲  全枚举 3⁹ × 3⁴ = 19683 × 81 个 (A, (y, z)): 切片的双和定义 Σ_{ij} A_{ij}·mm 3 (i,j) y z 与求值公式逐个相同;
      A = 位置标准基 E_x 时切片就是结构常数本身（SL E_x = mm 3 x; A = 单位阵时不是: SL I₃ = Σᵢ mm 3 (i,i)）。
  乙  全枚举 3⁹ 个 A: 9×9 切片矩阵的秩 = 3·rank(A)（秩用现成的独立实现 gf3_rank）。
      所以 A ≠ 0 ⟹ 切片秩 ≥ 3 ⟹ 不是两个秩一项之和（SL-not-2 的数值对应）。
      2×2 类比: 4×4 切片的秩 = 2·rank(A), 全枚举 3⁴ = 81 个 A 上成立。
  丙  投影的三条性质。「全枚举」是 3⁹ × 9 × 3⁹ ≈ 3.5 × 10⁹ 组, 做不了; 三条性质对 ν 都是线性的,
      所以分两层: a₀ 全枚举 19683 个 × 全部非零主元 × ν ∈ 标准基 {0, E_pq}; a₀ 确定性抽样 200 个 × 非零主元 × ν 抽样 40 个。
        ① ⟨a₀, prj ν⟩ = 0;  ② prj ν = 0 且 ν 的主元 = 0 ⟹ ν = 0;  ④ prj(E_{rot i₀, j₀}) 在 (rot i₀, j₀) 处 = a₀ 主元 ≠ 0。
      ③ 线性 prj(ν + 2·ν') = prj ν + 2·prj ν'（对 ν、ν' 都是线性的）: a₀ 抽样 103 个 × 非零主元 × 45 × 45 组。
      负对照: 去掉「ν 的主元 = 0」后 ② 不成立（ν = E_{i₀ j₀} 就是反例）。
  丁  Laderman 23 项分解: 23 个首因子两两不成比例, 落在 23 条直线上（实测; 我原先凭印象写「13 条」, 被抓到）。
      对每条直线的代表 × 标量 {1, 2} × 每个非零主元,
      「首因子与 a₀ 成比例」的项数 N(a₀) 满足 N + 10 ≤ 23; 主元判据
      （Prop: 对所有 pq, a(i₀ j₀)·a₀ pq = a₀(i₀ j₀)·a pq）与「成比例」逐项一致。
      负对照: 把判据里的 a₀ 换成它的转置, 有失配（判据不是空转）。

诚实边界: 这些是数值事实, 不是证明; 「限制到超平面至少 10 项」本身无法暴力验证
（张量空间是 3⁹ × 3⁹ × 3⁹）, 定理以 Agda 件为准。丙不是全枚举（见上）。
用法: python3 engineering/oracle_matrix_hyperplane_gf3.py
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import oracle_rank3_witness_gf3 as O            # gf3_rank（RREF 秩, 独立实现）
import oracle_tensor_rank_capacity_gf3 as C     # laderman()

POS3 = list(itertools.product(range(3), repeat=2))                  # Fin 3 × Fin 3 的 9 个位置
MATS3 = list(itertools.product(range(3), repeat=9))                 # 全部 3⁹ = 19683 个 3×3 矩阵（9 元组, 行优先）
ZERO9 = tuple([0] * 9)


def ent(M, i, j):
    """9 元组（行优先）或嵌套元组表示的矩阵的 (i, j) 元"""
    return M[i][j] if isinstance(M[0], (tuple, list)) else M[3 * i + j]


def as_mat9(M):
    return tuple(ent(M, i, j) for i in range(3) for j in range(3))


def mm3(x, y, z):
    """结构常数 mm 3 (i,j) (a,b) (k',k) = [i=k'][j=a][b=k]"""
    return 1 if (x[0] == z[0] and x[1] == y[0] and y[1] == z[1]) else 0


def SL(A, y, z):
    """切片: Σ_{ij} A_{ij}·mm 3 (i,j) y z"""
    return sum(ent(A, i, j) * mm3((i, j), y, z) for i in range(3) for j in range(3)) % 3


def check_slice_formula():
    """甲: 返回 (比较次数, 失配数, SL I 与 mm 的失配数)"""
    n = bad = badI = 0
    for A in MATS3:
        for y in POS3:
            for z in POS3:
                n += 1
                if SL(A, y, z) != (ent(A, z[0], y[0]) if y[1] == z[1] else 0):
                    bad += 1
    # 位置标准基的切片就是结构常数本身: SL E_x = mm 3 x（注意: SL 的自变量是系数矩阵, 不是位置;
    #   「SL I₃ = mm 3」是错的 —— SL I₃ = Σᵢ mm 3 (i,i), 我第一版 oracle 就是这样写错的, 被全枚举抓到）
    for x in POS3:
        for y in POS3:
            for z in POS3:
                if SL(eye(x[0], x[1]), y, z) != mm3(x, y, z):
                    badI += 1
    return n, bad, badI


def check_slice_rank(n):
    """乙: n×n 情形, 全枚举 3^(n²) 个 A 上 rank(切片) = n·rank(A)。

    切片 SL A (a,b) (k',k) = [b=k]·A_{k'a}: 行 y = (a, b), 列 z = (k', k)。
    返回 (矩阵数, 失配数, 非零矩阵数, A = I 时切片 = 单位阵的失配数)"""
    pos = list(itertools.product(range(n), repeat=2))
    mats = itertools.product(range(3), repeat=n * n)
    bad = nz = badI = m = 0
    eye = tuple(1 if i == j else 0 for i in range(n) for j in range(n))
    for A in mats:
        m += 1
        rows = [tuple(A[n * kp + a] if b == k else 0 for (kp, k) in pos) for (a, b) in pos]
        rkA = O.gf3_rank([tuple(A[n * i:n * i + n]) for i in range(n)])
        rkS = O.gf3_rank(rows)
        if rkS != n * rkA:
            bad += 1
        if A != tuple([0] * (n * n)):
            nz += 1
        if A == eye and rows != [tuple(1 if r == c else 0 for c in range(n * n)) for r in range(n * n)]:
            badI += 1
    return m, bad, nz, badI


def dot3(A, B):
    return sum(ent(A, i, j) * ent(B, i, j) for i in range(3) for j in range(3)) % 3


def delta(i, j):
    return 1 if i == j else 0


def prj(a0, i0, j0, nu):
    """沿 E_{i₀ j₀} 方向把 ν 投到 ker a₀ 上: a₀(i₀ j₀)·ν − ⟨a₀, ν⟩·E_{i₀ j₀}（不用除法）"""
    p = ent(a0, i0, j0)
    d = dot3(a0, nu)
    return tuple(((p * ent(nu, i, j) - d * delta(i0, i) * delta(j0, j)) % 3) for i in range(3) for j in range(3))


def rot(i):
    """0 ↦ 1, 1 ↦ 2, 2 ↦ 0（永不相等）"""
    return (i + 1) % 3


def eye(i, j):
    return tuple(delta(i, p) * delta(j, q) for p in range(3) for q in range(3))


def _lcg(seed):
    """确定性伪随机数发生器（零依赖）: 返回产生 0..2 的生成器"""
    state = seed

    def nxt():
        nonlocal state
        state = (state * 1103515245 + 12345) % (1 << 31)
        return (state >> 16) % 3
    return nxt


def sample_mats(k, seed):
    """k 个抽样矩阵（9 元组）"""
    r = _lcg(seed)
    return [tuple(r() for _ in range(9)) for _ in range(k)]


def pivots(a0):
    return [(i, j) for i in range(3) for j in range(3) if ent(a0, i, j) != 0]


def check_projection(a0s, nu_samples):
    """丙 ① ② ④: a₀ ∈ a0s × 非零主元 × ν ∈ nu_samples。返回 (前提数, ①②④ 各自的失配数, 负对照的反例数)"""
    n = b1 = b2 = b4 = neg = 0
    for a0 in a0s:
        for (i0, j0) in pivots(a0):
            pv0 = prj(a0, i0, j0, eye(rot(i0), j0))
            n += 1
            if ent(pv0, rot(i0), j0) != ent(a0, i0, j0):
                b4 += 1
            for nu in nu_samples:
                pv = prj(a0, i0, j0, nu)
                if dot3(a0, pv) != 0:
                    b1 += 1
                if all(v == 0 for v in pv):
                    if nu == ZERO9:
                        pass
                    elif ent(nu, i0, j0) == 0:
                        b2 += 1
                    else:
                        neg += 1
    return n, (b1, b2, b4), neg


def check_projection_linear(a_samples):
    """丙 ③: 线性。返回 (比较次数, 失配数)"""
    basis = [ZERO9] + [eye(i, j) for i in range(3) for j in range(3)]
    nus = basis + sample_mats(35, 20261128)
    n = bad = 0
    for a0 in a_samples:
        for (i0, j0) in pivots(a0):
            pr = {nu: prj(a0, i0, j0, nu) for nu in nus}
            for nu in nus:
                for nu2 in nus:
                    n += 1
                    s = tuple((ent(nu, i, j) + 2 * ent(nu2, i, j)) % 3 for i in range(3) for j in range(3))
                    rhs = tuple((ent(pr[nu], i, j) + 2 * ent(pr[nu2], i, j)) % 3 for i in range(3) for j in range(3))
                    if prj(a0, i0, j0, s) != rhs:
                        bad += 1
    return n, bad


def prop(a0, i0, j0, a):
    """主元判据: 对所有 pq, a(i₀ j₀)·a₀ pq ≡ a₀(i₀ j₀)·a pq"""
    return all((ent(a, i0, j0) * ent(a0, p, q) - ent(a0, i0, j0) * ent(a, p, q)) % 3 == 0
               for p in range(3) for q in range(3))


def proportional(a, b):
    """两个矩阵成比例: 全部 2×2 交叉子式为零"""
    return all((ent(a, i, j) * ent(b, p, q) - ent(b, i, j) * ent(a, p, q)) % 3 == 0
               for i in range(3) for j in range(3) for p in range(3) for q in range(3))


def canonical(a):
    """直线的代表: 第一个非零元归一成 1"""
    z = next(v for v in a if v != 0)
    inv = 1 if z == 1 else 2
    return tuple((v * inv) % 3 for v in a)


def transpose9(a):
    return tuple(ent(a, j, i) for i in range(3) for j in range(3))


def check_laderman_lines():
    """丁: 返回 (直线数, 各直线的项数降序, 最大 N, 失配数, 前提数, 转置负对照的失配数, 是 Laderman 首因子的标准基矩阵数, 离线矩阵上的计数)

    注意: 9 个标准基矩阵自己都是 Laderman 的首因子（我曾在检查件里写「E(0,0) 不在直线上」, 被内核否掉）;
    「不在直线上」的例子要用混合矩阵 E(0,1) + E(1,0)。
    """
    A, _, _, _ = C.laderman()
    first = [as_mat9(M) for M in A]
    lines = {}
    for a in first:
        lines[canonical(a)] = lines.get(canonical(a), 0) + 1
    counts = sorted(lines.values(), reverse=True)
    bad = n = badT = 0
    reps = [tuple((s * v) % 3 for v in rep) for rep in lines for s in (1, 2)]
    for a0 in reps:
        a0T = transpose9(a0)
        line = lines[canonical(a0)]
        for (i0, j0) in pivots(a0):
            n += 1
            cnt = sum(1 for a in first if prop(a0, i0, j0, a))
            cntT = sum(1 for a in first if prop(a0T, i0, j0, a))
            if cnt != line or not (cnt + 10 <= 23):
                bad += 1
            if cntT != line:
                badT += 1
            for a in first:
                if prop(a0, i0, j0, a) != proportional(a, a0):
                    bad += 1
    basis_on = sum(1 for i in range(3) for j in range(3) if canonical(eye(i, j)) in lines)
    off = tuple((ent(eye(0, 1), i, j) + ent(eye(1, 0), i, j)) % 3 for i in range(3) for j in range(3))
    off_cnt = sum(1 for a in first if prop(off, 0, 1, a))
    return len(lines), counts, max(counts), bad, n, badT, basis_on, off_cnt


def main():
    n, bad, badI = check_slice_formula()
    print("M36 甲 切片求值公式 SL A (a,b) (k',k) = [b=k]·A_{k'a}: 全部 %d 个 (A, y, z) 里失配 %d 个; "
          "SL E_x = mm 3 x（9 个位置 × 81 组）的失配 %d 个" % (n, bad, badI))
    assert n == 3 ** 9 * 3 ** 4 and bad == 0 and badI == 0
    for dim in (2, 3):
        m, b, nz, bI = check_slice_rank(dim)
        print("M36 乙 %d×%d: 全部 %d 个 A 上 rank(切片) = %d·rank(A) 失配 %d 个; 非零 %d 个; A = I 时切片是单位阵的失配 %d 个"
              % (dim, dim, m, dim, b, nz, bI))
        assert m == 3 ** (dim * dim) and b == 0 and nz == m - 1 and bI == 0
    basis = [ZERO9] + [eye(i, j) for i in range(3) for j in range(3)]
    n, (b1, b2, b4), neg = check_projection(MATS3, basis)
    print("M36 丙①②④ 投影: a₀ 全枚举 × 非零主元 %d 组 × 标准基 %d 个 ν 上 ① 落在核里失配 %d, "
          "② 主元复原失配 %d, ④ 非零见证失配 %d; 负对照（去掉主元条件后 ② 的反例）%d 个"
          % (n, len(basis), b1, b2, b4, neg))
    assert n > 0 and b1 == 0 and b2 == 0 and b4 == 0 and neg == n
    a_sample = MATS3[1::97] + sample_mats(3, 11)
    nus = sample_mats(40, 20261129)
    n, (b1, b2, b4), neg = check_projection(a_sample, nus)
    print("M36 丙①②④ 投影: a₀ 抽样 %d 个 × 非零主元 %d 组 × 抽样 %d 个 ν 上 ① 失配 %d, ② 失配 %d, ④ 失配 %d "
          "（负对照数 %d 在这一层不断言: 反例需要 ν ∈ span{E_{i₀ j₀}}, 随机抽样给不出; 第一层已覆盖）"
          % (len(a_sample), n, len(nus), b1, b2, b4, neg))
    assert n > 0 and b1 == 0 and b2 == 0 and b4 == 0
    nl3, bl3 = check_projection_linear(MATS3[1::197] + sample_mats(3, 7))
    print("M36 丙③ 投影的线性: %d 组 (a₀ 抽样 %d 个, 非零主元, ν, ν') 上失配 %d 个" % (nl3, len(MATS3[1::197]) + 3, bl3))
    assert nl3 > 0 and bl3 == 0
    nl, counts, mx, bad, n, badT, basis_on, off_cnt = check_laderman_lines()
    print("M36 丁 Laderman 23 项: 首因子落在 %d 条直线上, 各直线的项数 %s（最大 %d, %d + 10 = %d ≤ 23）; "
          "%d 组 (直线代表 × 标量, 非零主元) 上「Prop ≠ 成比例」或「N + 10 > 23」的失配 %d 个; 转置负对照失配 %d 个; "
          "9 个标准基矩阵里是 Laderman 首因子的 %d 个; 离线矩阵 E(0,1)+E(1,0) 上的 N = %d"
          % (nl, counts, mx, mx, mx + 10, n, bad, badT, basis_on, off_cnt))
    assert nl == 23 and counts == [1] * 23 and bad == 0 and n > 0 and badT > 0 and mx + 10 <= 23
    assert basis_on == 9 and off_cnt == 0
    print("Matrix3 hyperplane oracle: ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
