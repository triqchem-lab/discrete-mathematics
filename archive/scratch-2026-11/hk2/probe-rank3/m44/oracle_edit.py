#!/usr/bin/env python3
# 把 oracle 的 庚 一节（两片叶子的精确秩）写进 engineering/oracle_matrix_subspace_gf3.py。读入 → 改 → 写, 每个锚点恰一次。
import sys

P = sys.argv[1]
s = open(P, encoding='utf-8').read()
n0 = len(s.encode('utf-8'))


def rep(a, b):
    global s
    assert s.count(a) == 1, (a[:60], s.count(a))
    s = s.replace(a, b)


rep("""      ★★ res-bound₂₀（余项至少 9 项）/ ★★ V₂₀-bound（轨道 20 上的张量至少 12 项）
""", """      ★★ res-bound₂₀（余项至少 9 项）/ ★★ V₂₀-bound（轨道 20 上的张量至少 12 项）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankForcedExactGF3.agda（M44, 两片叶子的精确秩）
      ★ module DiagBlock（dec: 基矩阵都是秩 1 块的线性组合 ⟹ TB B 有 P·3 项分解）/ ★ pieces₂₀ / dec₂₀（12 项分解）/
      ★★ T₂₀-min（T₂₀ 的秩恰为 12）/ ★ pieces₅ / dec₅（9 项分解）/ ★★ T₅-min（T₅ 的秩恰为 9）
""")
rep("""      负对照: 把 E 变号、或去掉强制项的因子 [a = 2], 闭式与直接计算都有失配; 初等机制在 V₂₀ 上直接只给出 5（E 表值 6）, 都低于 12。
""", """      负对照: 把 E 变号、或去掉强制项的因子 [a = 2], 闭式与直接计算都有失配; 初等机制在 V₂₀ 上直接只给出 5（E 表值 6）, 都低于 12。
  庚  两片 forced product 叶子的精确秩（M44）: 把张量按 Y、Z 的列切开, 每一列上是同一个 3×3×3 小张量 𝒯(c; u; v), 而 V 的基矩阵都是
      秩 1 块的线性组合（V₂₀ 四块、V₅ 三块）, 所以 𝒯 有 4 项 / 3 项分解, 整个张量有 12 项 / 9 项分解 —— 与内核的下界（12、9）相合,
      即真实秩恰为 12 与 9, 证书这两片叶子的界都是紧的。这里核对: 这两个分解在全部点上逐点正确（0 失配）, 且抽掉任何一项都拼不出
      （没有凑数的零项）; 秩 1 块按所属基矩阵加起来恰是 V 的基矩阵。对照: Laderman 的 23 项限制到 V₂₀ 后首因子不为零的还有 16 项。
""")
rep("它守住六件事, 每条都打印「前提成立数」并断言 > 0:", "它守住七件事, 每条都打印「前提成立数」并断言 > 0:")

SECTION = r'''
# ---- 庚: 两片叶子的精确秩（M44）----
# (系数, 行 u, 列 v, 所属基矩阵): 基矩阵 t = Σ 系数·e_u·e_vᵀ
PIECES20 = ((1, 1, 2, 0), (2, 2, 0, 0), (1, 2, 1, 1), (1, 2, 2, 2))   # E₁₂ + 2·E₂₀,  E₂₁,  E₂₂
PIECES5 = ((1, 1, 2, 0), (2, 2, 1, 0), (1, 2, 2, 1))                   # E₁₂ + 2·E₂₁,  E₂₂


def terms_from_pieces(pieces, dim):
    """(块 p, 列 k) 上的项: 第一因子 = 系数·c_t, 第二因子 = E(v, k), 第三因子 = E(u, k)（与 Agda 的 DiagBlock.fa / fb / fc 同一公式）"""
    out = []
    for (sg, u, v, t) in pieces:
        a = [0] * dim
        a[t] = sg
        for k in range(3):
            out.append((tuple(a), H.eye(v, k), H.eye(u, k)))
    return out


def eval_terms(terms, c, y, z, dim):
    return sum(sum(a[j] * c[j] for j in range(dim)) * H.ent(b, y[0], y[1]) * H.ent(g, z[0], z[1]) for a, b, g in terms) % 3


def check_exact(t, V, pieces):
    """庚: 返回 (项数, 逐点失配数, 抽掉某一项仍能拼出的项数, 秩 1 块按所属基矩阵加起来是否恰是 V 的基矩阵)"""
    dim = len(V)
    terms = terms_from_pieces(pieces, dim)
    val = lambda c, y, z: sum(c[j] * t(j, y, z) for j in range(dim)) % 3      # noqa: E731
    bad = 0
    for c in itertools.product(range(3), repeat=dim):
        for y in H.POS3:
            for z in H.POS3:
                bad += eval_terms(terms, c, y, z, dim) != val(c, y, z)
    probe_cs = [tuple(1 if j == i else 0 for j in range(dim)) for i in range(dim)] + [1] * dim, [2] * dim
    dead = 0
    for i in range(len(terms)):
        rest = terms[:i] + terms[i + 1:]
        dead += all(eval_terms(rest, c, y, z, dim) == val(c, y, z) for c in probe_cs for y in H.POS3 for z in H.POS3)
    span_ok = True
    for tb in range(dim):
        acc = [0] * 9
        for (sg, u, v, t) in pieces:
            if t == tb:
                m = H.as_mat9(H.eye(u, v))
                acc = [(acc[k] + sg * m[k]) % 3 for k in range(9)]
        span_ok = span_ok and tuple(acc) == tuple(V[tb])
    return len(terms), bad, dead, span_ok

'''
rep("\n\ndef main():\n", SECTION + "\ndef main():\n")
rep("""    assert ncomb20 == 3 ** 9 and nlow20 == 0 and base20 == 9 and ed20 == 5 and ee20 == 6
    print("Matrix3 subspace oracle: ALL_PASS")""",
    """    assert ncomb20 == 3 ** 9 and nlow20 == 0 and base20 == 9 and ed20 == 5 and ee20 == 6
    e20 = check_exact(t20, V20, PIECES20)
    e5 = check_exact(t5, V5, PIECES5)
    print("M44 庚 两片叶子的精确秩: T₂₀ 的显式分解 %d 项, 逐点失配 %d, 抽掉某一项仍能拼出的项数 %d, 秩 1 块张成 V₂₀ 的基矩阵 %s; "
          "T₅ 的显式分解 %d 项, 逐点失配 %d, 抽掉某一项仍能拼出的项数 %d, 秩 1 块张成 V₅ 的基矩阵 %s"
          % (e20[0], e20[1], e20[2], e20[3], e5[0], e5[1], e5[2], e5[3]))
    assert e20 == (12, 0, 0, True) and e5 == (9, 0, 0, True)
    print("Matrix3 subspace oracle: ALL_PASS")""")
with open(P, 'w', encoding='utf-8') as fh:
    fh.write(s)
print('oracle: %d → %d 字节' % (n0, len(s.encode('utf-8'))))
