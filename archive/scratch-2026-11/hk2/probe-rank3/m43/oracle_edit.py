#!/usr/bin/env python3
# 把 oracle 的 己 一节（轨道 20）写进 engineering/oracle_matrix_subspace_gf3.py。读入 → 改 → 写, 每个锚点断言恰一次。
import sys

P = sys.argv[1]
s = open(P, encoding='utf-8').read()
n0 = len(s.encode('utf-8'))


def rep(a, b):
    global s
    assert s.count(a) == 1, (a[:60], s.count(a))
    s = s.replace(a, b)


# ---- 文件头: 对应的 Agda 件 + 己 ----
rep("""      ★★ res-bound₅（余项至少 6 项）/ ★★ V₅-bound（轨道 5 上的张量至少 9 项）
""", """      ★★ res-bound₅（余项至少 6 项）/ ★★ V₅-bound（轨道 5 上的张量至少 9 项）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankForcedGenGF3.agda（M42, 通用骨架）
      r+3 / arith₃ / ★ span-bound（切片组合的嵌入若单射, 则维数 ≤ 项数）/ G¹ G² R¹ R² Res（余项的通用定义）/
      G¹-val G²-val / ★ module Normalize3（normalize: 三个单积切片 ⟹ 余项只有 r ∸ 3 项）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankForced3bGF3.agda（M43, 立项书 F-T7s 续）
      证书轨道 20（余维 6）上的 forced product, 建在 M42 上: ★ slice₂₀ / g₂₀-w / ★ normalize₂₀ / ★ S₂₀-eval / ★ Wemb /
      ★★ res-bound₂₀（余项至少 9 项）/ ★★ V₂₀-bound（轨道 20 上的张量至少 12 项）
""")
rep("""      初等机制在 V₅ 上直接只给出 4（E 表值 6）, 都低于 9。
""", """      初等机制在 V₅ 上直接只给出 4（E 表值 6）, 都低于 9。
  己  轨道 20 = V₂₀ = span{E₁₂ + 2·E₂₀, E₂₁, E₂₂}（= 第 0 行为 0 的矩阵）上的 forced product（M43, 建在通用骨架 M42 上）:
      26 个非零元全部奇异, 秩分布 1×8、2×18; 沿第三变元 z = (k′, k) 的 9 个切片的秩是 0/1/3 各三个
      （三个单积切片 z = (1, k) 各强制一项, z = (2, k) 是秩 3 切片）; 余项的闭式
      S(δ x, (a, b), (2, k)) = [b = k]·m(a, x) − [a = 2][x = 0]·E(b, k), m(a, x) = 2[a = 0][x = 0] + [a = 1][x = 1] + [a = 2][x = 2],
      与直接按定义算出的余项逐点相同（40 组随机未知量）, 且对有效未知量 E 的全部 3⁹ 种取值, 限制在 z = (2, k) 上的余项的
      y-展平秩（行 y = (a, b), 列 (x, k)）都是 9 —— 与轨道 5 不同: 这里「干净」的切片只有 2 个, 凑不满, 9 必须靠带修正项的组合;
      镜像框架的枚举（3⁹ 组全部）: 最小最优展平秩 9, 3 + 9 = 12, 与证书的 claim 相同。
      负对照: 把 E 变号、或去掉强制项的因子 [a = 2], 闭式与直接计算都有失配; 初等机制在 V₂₀ 上直接只给出 5（E 表值 6）, 都低于 12。
""")
rep("本 oracle 不重证任何定理（裁决在 Agda 内核）。它守住五件事, 每条都打印「前提成立数」并断言 > 0:",
    "本 oracle 不重证任何定理（裁决在 Agda 内核）。它守住六件事, 每条都打印「前提成立数」并断言 > 0:")

# ---- 己 一节 ----
SECTION = r'''
V20 = ((0, 0, 0, 0, 0, 1, 2, 0, 0),      # E₁₂ + 2·E₂₀（行优先）
       (0, 0, 0, 0, 0, 0, 0, 1, 0),      # E₂₁
       (0, 0, 0, 0, 0, 0, 0, 0, 1))      # E₂₂
Z20, X20 = (lambda k: (1, k)), (lambda k: (2, k))   # 单积切片 z = (1, k); 秩 3 切片、见证点 y = (2, k)


def idx(p):
    """Out 3 / Pos 3 的点 (k′, k) 的编号 3k′ + k"""
    return 3 * p[0] + p[1]


def t20(x, y, z):
    """V₂₀ 上的张量在第 x 个系数基向量处的值: [b = k]·(V₂₀ x)(k′, a)（与 Agda 的 ★ T₂₀-eval 同一公式）"""
    return H.ent(V20[x], z[0], y[0]) if y[1] == z[1] else 0


def g20(j, y):
    """单积切片的第二因子: g₂₀ j (a, b) = [a = 2][b = j]"""
    return 1 if (y[0] == 2 and y[1] == j) else 0


def G1_20(u, y):
    """第二次规范化时单积切片的第二因子（Agda 的 G¹ g₂₀ ζ₂₀ u）"""
    return (g20(1, y) - u[idx(Z20(1))] * g20(0, y)) % 3


def G2_20(u, v, y):
    """第三次规范化时单积切片的第二因子（Agda 的 G² g₂₀ ζ₂₀ u v）"""
    return (g20(2, y) - u[idx(Z20(2))] * g20(0, y) - v[idx(Z20(2))] * G1_20(u, y)) % 3


def residual_direct20(u, v, w, x, y, z):
    """三次规范化后的余项, 直接按定义算（不经过闭式）。u、v、w 是未知量: Out 3 → {0,1,2} 的函数（按 3k′ + k 编号）"""
    f = 1 if x == 0 else 0
    return (t20(x, y, z) - f * (g20(0, y) * u[idx(z)] + G1_20(u, y) * v[idx(z)] + G2_20(u, v, y) * w[idx(z)])) % 3


def E_of20(u, v, w):
    """有效未知量 E(b, k): 强制项在 y = (2, b)、z = (2, k) 处的合计（Agda 的 E₂₀）"""
    out = [[0] * 3 for _ in range(3)]
    for b in range(3):
        for k in range(3):
            y, z = X20(b), X20(k)
            out[b][k] = (g20(0, y) * u[idx(z)] + G1_20(u, y) * v[idx(z)] + G2_20(u, v, y) * w[idx(z)]) % 3
    return out


def row20(x, a):
    """(V₂₀ x) 的第 2 行第 a 列 = m(a, x) = 2[a = 0][x = 0] + [a = 1][x = 1] + [a = 2][x = 2]"""
    return H.ent(V20[x], 2, a)


def residual_closed20(x, a, b, E):
    """余项在 z = (2, k) 上的闭式（Agda 的 ★ S₂₀-eval）: [b = k]·m(a, x) − [a = 2][x = 0]·E(b, k)。返回 k = 0, 1, 2 三个值"""
    return [((1 if b == k else 0) * row20(x, a) - (1 if a == 2 else 0) * (1 if x == 0 else 0) * E[b][k]) % 3
            for k in range(3)]


def yflat20(E):
    """限制在 z = (2, k) 三片上的余项的 y-展平秩: 行 y = (a, b), 列 (x, k)"""
    return zrank([[residual_closed20(x, a, b, E)[k] for x in range(3) for k in range(3)] for a in range(3) for b in range(3)])


def best_flatten20(tt):
    """三个循环位的最优展平秩。tt[k][x][y]: k 是切片 z = (2, k) 的指标, x 是系数基向量, y 按 (a, b) 展开成 0..8"""
    return max(zrank([[tt[k][x][y] for x in range(3) for y in range(9)] for k in range(3)]),
               zrank([[tt[k][x][y] for k in range(3) for y in range(9)] for x in range(3)]),
               zrank([[tt[k][x][y] for k in range(3) for x in range(3)] for y in range(9)]))


def forced_enum20():
    """镜像框架的 forced product: 三个秩 3 切片 z = (2, k), 把三个单积切片 z = (1, k′) 按系数加进去, 枚举全部 3⁹ 组取最小。
    返回 (3 + 最小最优展平秩, 枚举的组数, 最优展平秩低于 9 的组数)。"""
    r2p = [[[t20(x, H.POS3[y], X20(k)) for y in range(9)] for x in range(3)] for k in range(3)]
    r1 = [[[t20(x, H.POS3[y], Z20(kp)) for y in range(9)] for x in range(3)] for kp in range(3)]
    mn, n, low = 99, 0, 0
    for co in itertools.product(range(3), repeat=9):
        n += 1
        tt = [[list(r) for r in r2p[k]] for k in range(3)]
        i = 0
        for k in range(3):
            for kp in range(3):
                d = co[i]
                i += 1
                if d:
                    for x in range(3):
                        for y in range(9):
                            tt[k][x][y] = (tt[k][x][y] + d * r1[kp][x][y]) % 3
        bf = best_flatten20(tt)
        mn = min(mn, bf)
        low += bf < 9
    return 3 + mn, n, low


def check_forced_v20():
    """己: 返回 (非零元的秩分布, 沿 z 的 9 个切片的秩, 有效未知量 3⁹ 种取值里 y-展平秩低于 9 的个数,
    闭式与直接计算失配的个数（40 组随机未知量, z = (2, k) 上）, 负对照: E 变号后的失配个数, 负对照: 去掉因子 [a = 2] 后的失配个数,
    框架式枚举的界, 枚举的组数, 枚举里最优展平秩低于 9 的组数, 不加强制切片时的最优展平秩,
    初等机制在 V₂₀ 上直接给出的界, 初等机制的 E 表值)"""
    nz = [tuple((a * V20[0][k] + b * V20[1][k] + c * V20[2][k]) % 3 for k in range(9))
          for a in range(3) for b in range(3) for c in range(3) if (a, b, c) != (0, 0, 0)]
    dist = sorted(rank_of(m) for m in nz)
    sz = [zrank([[t20(x, H.POS3[y], H.POS3[z]) for y in range(9)] for x in range(3)]) for z in range(9)]
    low = 0
    for E in H.MATS3:
        Emat = [[E[3 * b + k] for k in range(3)] for b in range(3)]        # 有效未知量 E(b, k) 取遍 3⁹ 种
        low += yflat20(Emat) < 9
    bad = bad_neg = bad_noa = 0
    for u, v, w in zip(H.sample_mats(40, 20261129), H.sample_mats(40, 20261130), H.sample_mats(40, 20261201)):
        E = E_of20(u, v, w)
        neg = [[(-x) % 3 for x in row] for row in E]
        noa = [[(E[b][k] if a == 2 else 0) * 0 + E[b][k] for k in range(3)] for b in range(3) for a in [0]]
        for x in range(3):
            for a in range(3):
                for b in range(3):
                    cl = residual_closed20(x, a, b, E)
                    for k in range(3):
                        d = residual_direct20(u, v, w, x, (a, b), X20(k))
                        bad += d != cl[k]
                        bad_neg += d != residual_closed20(x, a, b, neg)[k]
                        # 错法: 以为强制项不带因子 [a = 2]（在 a ≠ 2 处也有贡献）
                        wrong = ((1 if b == k else 0) * row20(x, a) - (1 if x == 0 else 0) * E[b][k]) % 3
                        bad_noa += d != wrong
    fb, ncomb, nlow = forced_enum20()
    base = best_flatten20([[[t20(x, H.POS3[y], X20(k)) for y in range(9)] for x in range(3)] for k in range(3)])
    # 初等机制 E(U) = dim U + 3·minrank(U) − 1: 在 V₂₀ 本身上直接算, 以及对 V₂₀ 的所有直线、平面取最大
    lines = {}
    for m in nz:
        lines.setdefault(H.canonical(m), []).append(rank_of(m))
    elem_direct = 3 + 3 * min(rank_of(m) for m in nz) - 1
    planes = {}
    for i in range(len(nz)):
        for j in range(i + 1, len(nz)):
            A, B = nz[i], nz[j]
            if H.canonical(A) == H.canonical(B):
                continue
            el = set()
            for s in range(3):
                for t in range(3):
                    if (s, t) != (0, 0):
                        el.add(H.canonical(tuple((s * A[k] + t * B[k]) % 3 for k in range(9))))
            planes[frozenset(el)] = min(rank_of(m) for m in nz if H.canonical(m) in el)
    elem_E = max([1 + 3 * min(r) - 1 for r in lines.values()] + [2 + 3 * mr - 1 for mr in planes.values()] + [elem_direct])
    return dist, sz, low, bad, bad_neg, bad_noa, fb, ncomb, nlow, base, elem_direct, elem_E

'''
rep("\n\ndef main():\n", SECTION + "\ndef main():\n")

# ---- main ----
rep("""    assert elem_direct == 4 and elem_E == 6
    print("Matrix3 subspace oracle: ALL_PASS")""",
    """    assert elem_direct == 4 and elem_E == 6
    d20, sz20, low20, bad20, badneg20, badnoa20, fb20, ncomb20, nlow20, base20, ed20, ee20 = check_forced_v20()
    print("M43 己 轨道 20 的 forced product: 非零元的秩分布 %s; 沿 z 的 9 个切片的秩 %s; 有效未知量 3⁹ 种取值里 y-展平秩低于 9 的个数 %d; "
          "闭式与直接计算在 40 组随机未知量上失配 %d 处, 负对照（E 变号）失配 %d 处, 负对照（去掉 [a = 2]）失配 %d 处; "
          "框架式枚举 %d 组的最小界 %d（证书 12）, 其中最优展平秩低于 9 的组数 %d; "
          "不加强制切片时的最优展平秩 %d; 初等机制在 V₂₀ 上直接给出 %d, E 表值 %d"
          % (d20, sz20, low20, bad20, badneg20, badnoa20, ncomb20, fb20, nlow20, base20, ed20, ee20))
    assert d20 == [1] * 8 + [2] * 18 and sz20 == [0, 0, 0, 1, 1, 1, 3, 3, 3]
    assert low20 == 0 and bad20 == 0 and badneg20 > 0 and badnoa20 > 0 and fb20 == 12
    assert ncomb20 == 3 ** 9 and nlow20 == 0 and base20 == 9 and ed20 == 5 and ee20 == 6
    print("Matrix3 subspace oracle: ALL_PASS")""")
with open(P, 'w', encoding='utf-8') as fh:
    fh.write(s)
print('oracle: %d → %d 字节' % (n0, len(s.encode('utf-8'))))
