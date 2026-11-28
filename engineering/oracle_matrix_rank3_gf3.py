#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""M29 oracle: 3×3 矩阵的行列式与子式 —— 秩一片 / 两片拼不出什么（零第三方依赖, 全枚举）

对应的 Agda 件: src/Sovereign/Algebra/LinearAlgebra/Matrix3DetGF3.agda（M29, 立项书 F-T5 第一步）
  · det₃ / minor₂（定义）, det₃-ext / minor₂-ext（点态相等 ⟹ 行列式 / 子式相等）
  · minor₂-rank₁ / det₃-rank₁ / ★ det₃-sum₂ —— 无前提的环恒等式, 由 TritSolver 证
  · det₃≠0→¬sum₂ / minor₂≠0→¬rank₁ —— 「拼不出」的形式

本 oracle 不重证任何定理（裁决在 Agda 内核）。它守住四件事, 每条都打印「前提成立数」并断言 > 0:
  甲  全部 3⁹ = 19683 个 3×3 矩阵: 「行列式–子式层级」（det ≠ 0 → 3; 否则某个有序 2×2 子式 ≠ 0 → 2;
      否则某个元素 ≠ 0 → 1; 否则 0）与 RREF 秩（独立实现 oracle_rank3_witness_gf3.gf3_rank）逐个相同;
      分布 (1, 338, 8112, 11232) 与闭式计数 ∏_{i<r} (q^m − q^i)(q^n − q^i) / (q^r − q^i) 一致。
  乙  全部 27⁴ = 531441 组 (u₀, v₀, u₁, v₁) ∈ (F₃³)⁴: (u₀ ⊗ v₀) + (u₁ ⊗ v₁) 的行列式为 0（det₃-sum₂）;
      像恰是行列式为 0 的 8451 个矩阵。
      负对照: 单位阵（三片之和）的行列式为 1; 同一循环里再加一片 e₃ ⊗ e₃ 后行列式非零的组数 > 0;
      「两个奇异矩阵之和的行列式为 0」是假的（抽样必须找到反例）。
  丙  全部 27² = 729 组 (u, v): u ⊗ v 的 36 个有序 2×2 子式全为 0（minor₂-rank₁）;
      像恰是 RREF 秩 ≤ 1 的 339 个矩阵（零矩阵 + 338 个秩一矩阵; 其中 u ≠ 0 且 v ≠ 0 的 676 组）。
      负对照: RREF 秩为 2 的矩阵、秩为 3 的矩阵, 都各有非零子式（8112 / 11232 个, 一个不漏）。
  丁  Laderman 的 23 个首因子: 「行列式–子式层级」的逐项值与 M28 的逐项片块数逐项相同
      （1 的 17 项 / 2 的 4 项 / 3 的 2 项, Σ = 31）。
  以下两条是下一步（5b: 秩函数 + 上界一侧）的预核对, Agda 侧未做:
  戊  闭式秩分解（factor3）在全部 19683 个矩阵上片数 = RREF 秩、逐项重建; 交叉子式判据 ⟺ 秩 ≥ 2;
      秩 2 的矩阵的消元块 B' 行列式为 0。
  己  行列式恒等式 μ(S₀T₀)·μ(S₁T₁) − μ(S₀T₁)·μ(S₁T₀) = (−1)^{r+c}·a·det A（μ 是以 (r, c) 为主元的交叉子式）
      对 19683 × 9 个 (矩阵, 位置) 成立; 去掉符号 (−1)^{r+c} 就不成立。

诚实边界: 甲–丁 是全枚举的数值事实, 不是证明; 定理以 Agda 件为准。
用法: python3 engineering/oracle_matrix_rank3_gf3.py                       # 判据 + 与 Agda 件里的两个标记块逐字对账
      python3 engineering/oracle_matrix_rank3_gf3.py --emit-solver [路径|-]  # 重新生成 Matrix3DetGF3.agda 的 det-solver 标记块
      python3 engineering/oracle_matrix_rank3_gf3.py --emit-cross [路径|-]   # 重新生成 Matrix3CrossGF3.agda 的 cross-det 标记块
      （--emit-cross 发射的九条恒等式已进内核: Matrix3CrossGF3.agda 的 ★ cross-det-r-c 与 ★★ cross-det-0）
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import oracle_rank3_witness_gf3 as O            # gf3_rank（RREF 秩, 独立实现）
import oracle_tensor_rank_capacity_gf3 as C     # laderman(), laderman_pieces()

VEC = list(itertools.product(range(3), repeat=3))                   # F₃³ 的 27 个向量
PAIRS = [(i, k) for i in range(3) for k in range(3) if i != k]      # 有序行对 / 有序列对, 各 6 个
E3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]


def det3(A):
    """Sarrus: aei + bfg + cdh − ceg − bdi − afh（与 Agda 件 det₉ 的项一致）"""
    (a, b, c), (d, e, f), (g, h, i) = A
    return (a * e * i + b * f * g + c * d * h - c * e * g - b * d * i - a * f * h) % 3


def minor2(A, i, k, j, l):
    """行 i k、列 j l 的 2×2 子式"""
    return (A[i][j] * A[k][l] - A[i][l] * A[k][j]) % 3


def rank1(u, v):
    """秩一矩阵 u ⊗ v = (u(i)·v(j))"""
    return [[u[i] * v[j] % 3 for j in range(3)] for i in range(3)]


def level(A):
    """行列式–子式层级"""
    if det3(A):
        return 3
    if any(minor2(A, i, k, j, l) for (i, k) in PAIRS for (j, l) in PAIRS):
        return 2
    if any(any(row) for row in A):
        return 1
    return 0


def rank_count_formula(q, m, n, r):
    """F_q 上 m×n 秩 r 矩阵的个数 ∏_{i<r} (q^m − q^i)(q^n − q^i)/(q^r − q^i)（先乘后除, 整除）"""
    num = den = 1
    for i in range(r):
        num *= (q ** m - q ** i) * (q ** n - q ** i)
        den *= q ** r - q ** i
    assert num % den == 0
    return num // den


def all_matrices():
    for entries in itertools.product(range(3), repeat=9):
        yield [list(entries[3 * r:3 * r + 3]) for r in range(3)]


def flat(A):
    return tuple(x for row in A for x in row)


def check_rank_levels():
    """甲: 层级 = RREF 秩（全部 19683 个）; 返回 (失配数, 各层计数, 闭式期望, 行列式为 0 的矩阵集合)"""
    bad = 0
    dist = [0, 0, 0, 0]
    singular = set()
    for A in all_matrices():
        lv = level(A)
        if lv != O.gf3_rank(A):
            bad += 1
        dist[lv] += 1
        if det3(A) == 0:
            singular.add(flat(A))
    return bad, dist, [rank_count_formula(3, 3, 3, r) for r in range(4)], singular


def check_det_sum2():
    """乙: 全部 27⁴ 组 (u₀ ⊗ v₀, u₁ ⊗ v₁)。
    返回 (两片之和行列式非零的个数, 总组数, 像的大小, 负对照: 再加一片 e₃ ⊗ e₃ 后行列式非零的个数)"""
    R = {(u, v): flat(rank1(u, v)) for u in VEC for v in VEC}
    viol = viol3 = 0
    image = set()
    F = flat(rank1((0, 0, 1), (0, 0, 1)))            # e₃ ⊗ e₃
    for (u0, v0), P in R.items():
        for (u1, v1), Q in R.items():
            S = tuple((x + y) % 3 for x, y in zip(P, Q))
            if det3((S[0:3], S[3:6], S[6:9])):
                viol += 1
            T = tuple((x + y) % 3 for x, y in zip(S, F))
            if det3((T[0:3], T[3:6], T[6:9])):
                viol3 += 1
            image.add(S)
    return viol, len(R) * len(R), len(image), viol3


def check_det_sum2_negative(singular):
    """乙的负对照: 两个奇异矩阵之和的行列式可以非零（抽样）; 返回 (找到的反例数, 抽样对数)"""
    S = sorted(singular)
    found = tried = 0
    for x in range(0, len(S), 97):
        for y in range(0, len(S), 79):
            P, Q = S[x], S[y]
            T = tuple((p + q) % 3 for p, q in zip(P, Q))
            tried += 1
            if det3((T[0:3], T[3:6], T[6:9])):
                found += 1
    return found, tried


def check_minor_rank1():
    """丙: 全部 27² 组 (u, v) 的 36 个有序子式; 返回 (有非零子式的个数, 总组数, 像的大小, 非零矩阵的组数)"""
    viol = total = 0
    image = set()
    nonzero = 0
    for u in VEC:
        for v in VEC:
            A = rank1(u, v)
            total += 1
            if any(minor2(A, i, k, j, l) for (i, k) in PAIRS for (j, l) in PAIRS):
                viol += 1
            if any(any(row) for row in A):
                nonzero += 1
            image.add(flat(A))
    return viol, total, len(image), nonzero


def check_rank23_have_minors():
    """丙的负对照: RREF 秩 2 的矩阵都有非零 2×2 子式, 秩 3 的行列式非零; 返回 (秩 2 有子式的个数, 秩 2 总数, 秩 3 总数)"""
    have = n2 = n3 = 0
    for A in all_matrices():
        rk = O.gf3_rank(A)
        if rk == 2:
            n2 += 1
            if any(minor2(A, i, k, j, l) for (i, k) in PAIRS for (j, l) in PAIRS):
                have += 1
        elif rk == 3:
            n3 += 1
            assert det3(A) != 0
    return have, n2, n3


def check_laderman_levels():
    """丁: Laderman 的 23 个首因子, 行列式–子式层级 = M28 逐项片块数; 返回 (层级列表, 片块数列表)"""
    A, _, _, _ = C.laderman()
    _, per, _ = C.laderman_pieces()
    return [level(M) for M in A], per


INV = {1: 1, 2: 2}


def other(r):
    """{0, 1, 2} ∖ {r}, 按升序"""
    return [p for p in range(3) if p != r]


def factor2(x, y, z, w):
    """2×2 奇异矩阵 [[x, y], [z, w]] 的秩一分解, 返回 (u, v): [[x, y], [z, w]] = u ⊗ v"""
    assert (x * w - y * z) % 3 == 0
    if x:
        return [x, z], [1, y * INV[x] % 3]
    if z == 0:                      # 第一列全零
        return [y, w], [0, 1]
    assert y == 0                   # 第一行全零
    return [0, 1], [z, w]


def cross(A, r, c, p, q):
    """交叉子式 μ(p, q) = a·A(p,q) − A(p,c)·A(r,q), a = A(r,c)"""
    return (A[r][c] * A[p][q] - A[p][c] * A[r][q]) % 3


def factor3(A):
    """3×3 矩阵的闭式秩分解: 返回片块 [(u, v)]（A = Σ u ⊗ v）, 片数 = 秩。
    · 秩 3: 列分解 A = Σₖ colₖ(A) ⊗ eₖ;
    · 秩 ≤ 2: 取第一个非零元 (r, c) 作主元, 看交叉子式 μ(p, q)（p ≠ r, q ≠ c）:
      全为零 ⟹ 秩 1, A = col_c(A) ⊗ (a⁻¹·row_r(A));
      否则 ⟹ 秩 2, k_p = A(p,c)·a⁻¹（p ≠ r）, 消元块 B'(p,q) = A(p,q) − k_p·A(r,q)（p ≠ r, q ≠ c）的行列式为 0,
        B' = u' ⊗ v'（factor2）, A = (e_r + k) ⊗ row_r(A) + u ⊗ v（u、v 是 u'、v' 的嵌入, 在第 r 行 / 第 c 列补零）。"""
    if det3(A):
        return [([A[i][k] for i in range(3)], [1 if j == k else 0 for j in range(3)]) for k in range(3)]
    nz = [(i, j) for i in range(3) for j in range(3) if A[i][j]]
    if not nz:
        return []
    r, c = nz[0]
    a = A[r][c]
    S, T = other(r), other(c)
    if not any(cross(A, r, c, p, q) for p in S for q in T):
        return [([A[i][c] for i in range(3)], [INV[a] * A[r][j] % 3 for j in range(3)])]
    k = [0 if p == r else A[p][c] * INV[a] % 3 for p in range(3)]
    Bp = [[(A[p][q] - k[p] * A[r][q]) % 3 for q in T] for p in S]
    up, vp = factor2(Bp[0][0], Bp[0][1], Bp[1][0], Bp[1][1])
    u0 = [(1 if p == r else 0) + k[p] for p in range(3)]
    return [(u0, [A[r][q] for q in range(3)]),
            ([up[S.index(p)] if p != r else 0 for p in range(3)], [vp[T.index(q)] if q != c else 0 for q in range(3)])]


def check_closed_form():
    """5b 预核对: 闭式分解在全部 19683 个矩阵上片数 = RREF 秩、逐项重建; 交叉子式判据 ⟺ 秩 ≥ 2;
    秩 2 的矩阵的消元块 B' 行列式为 0。
    返回 (矩阵数, 片数 ≠ 秩, 重建失配, 交叉子式判据失配, 秩 2 的个数, 其中消元块行列式非零的个数)"""
    n = badn = bad = badpivot = n2 = badblk = 0
    for A in all_matrices():
        n += 1
        rk = O.gf3_rank(A)
        pcs = factor3(A)
        badn += len(pcs) != rk
        S = [[sum(u[i] * v[j] for (u, v) in pcs) % 3 for j in range(3)] for i in range(3)]
        bad += S != A
        nz = [(i, j) for i in range(3) for j in range(3) if A[i][j]]
        if nz:
            r, c = nz[0]
            has = any(cross(A, r, c, p, q) for p in other(r) for q in other(c))
            badpivot += has != (rk >= 2)
            if rk == 2:
                n2 += 1
                a = A[r][c]
                Bp = [[(A[p][q] - A[p][c] * INV[a] * A[r][q]) % 3 for q in other(c)] for p in other(r)]
                badblk += (Bp[0][0] * Bp[1][1] - Bp[0][1] * Bp[1][0]) % 3 != 0
    return n, badn, bad, badpivot, n2, badblk


def check_cross_det():
    """5b 预核对: 行列式恒等式 μ(S₀T₀)·μ(S₁T₁) − μ(S₀T₁)·μ(S₁T₀) = (−1)^{r+c}·a·det A
    对全部 19683 个矩阵 × 9 个位置成立; 少了符号 (−1)^{r+c} 就不成立。
    返回 (带符号的失配数, 不带符号的失配数, 前提 a·det A ≠ 0 的 (矩阵, 位置) 数)"""
    signed = unsigned = prem = 0
    for A in all_matrices():
        d = det3(A)
        for r in range(3):
            for c in range(3):
                S, T = other(r), other(c)
                a = A[r][c]
                lhs = (cross(A, r, c, S[0], T[0]) * cross(A, r, c, S[1], T[1])
                       - cross(A, r, c, S[0], T[1]) * cross(A, r, c, S[1], T[0])) % 3
                sgn = 1 if (r + c) % 2 == 0 else 2
                signed += lhs != sgn * a * d % 3
                unsigned += lhs != a * d % 3
                prem += a * d != 0
    return signed, unsigned, prem


AGDA_DET = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "src", "Sovereign",
                        "Algebra", "LinearAlgebra", "Matrix3DetGF3.agda")
SOLV_BEGIN = "-- BEGIN det-solver —— 由 engineering/oracle_matrix_rank3_gf3.py --emit-solver 生成, 勿手改"
SOLV_END = "-- END det-solver"
_SUB = "₀₁₂₃₄₅₆₇₈₉"


def _sub(k):
    return "".join(_SUB[int(ch)] for ch in str(k))


def _solver_call(nvars, E, args):
    """TritSolver.solve 的调用文本。E(r, c) 是矩阵 (r, c) 项的求解器语法; 恒等式是 det₉(E) ≡ T₀。
    括号分组必须与 Agda 件 det₉ 的定义逐层相同: ((a ⊗ e) ⊗ i) ⊕ ((b ⊗ f) ⊗ g)) ⊕ …, 而且每个项自己也是乘积。"""
    def t(a, b, c):
        return "((%s) :* (%s)) :* (%s)" % (E(*a), E(*b), E(*c))

    pos = [(0, 0), (1, 1), (2, 2)], [(0, 1), (1, 2), (2, 0)], [(0, 2), (1, 0), (2, 1)]
    neg = [(0, 2), (1, 1), (2, 0)], [(0, 1), (1, 0), (2, 2)], [(0, 0), (1, 2), (2, 1)]
    vars_ = " ".join("x" + _sub(k) for k in range(1, nvars + 1))

    def open_(triples):                             # 「( t₁ :+ t₂ :+ t₃」, 右括号留给调用处
        return "\n".join(["     (" + t(*triples[0])] + ["   :+ " + t(*q) for q in triples[1:]])

    return "\n".join([
        "  TritSolver.solve %d" % nvars, "    (λ %s →" % vars_,
        open_(pos), "     ) :+", "   :- " + open_(neg), "     ) :=", "     conₜ T₀)", "    refl"]
        + ["    " + a for a in args])


def solver_block():
    """Agda 件里标记块的内容: det₃-rank₁ 与 ★ det₃-sum₂ 的陈述与证明"""
    I = ["fzero", "(fsuc fzero)", "(fsuc (fsuc fzero))"]

    def e1(r, c):                                   # 秩一矩阵的项: u(r)·v(c)
        return "x%s :* x%s" % (_sub(r + 1), _sub(4 + c))

    def e2(r, c):                                   # 两片之和的项: u₀(r)·v₀(c) + u₁(r)·v₁(c)
        return "(x%s :* x%s) :+ (x%s :* x%s)" % (_sub(r + 1), _sub(7 + c), _sub(4 + r), _sub(10 + c))

    def args(nm):                                   # (nm fzero) (nm (fsuc fzero)) (nm (fsuc (fsuc fzero)))
        return " ".join("(%s %s)" % (nm, i) for i in I)

    a1 = [args("u"), args("v")]
    a2 = [args(nm) for nm in ("u₀", "u₁", "v₀", "v₁")]
    return "\n".join([
        SOLV_BEGIN,
        "-- 秩一矩阵的行列式为零（6 个变量）",
        "det₃-rank₁ : ∀ (u v : Fin 3 → Trit) → det₃ (λ i j → u i ⊗ v j) ≡ T₀",
        "det₃-rank₁ u v =", _solver_call(6, e1, a1), "",
        "-- ★ 两个秩一矩阵之和的行列式为零（12 个变量）",
        "det₃-sum₂ : ∀ (u₀ u₁ v₀ v₁ : Fin 3 → Trit) → det₃ (λ i j → (u₀ i ⊗ v₀ j) ⊕ (u₁ i ⊗ v₁ j)) ≡ T₀",
        "det₃-sum₂ u₀ u₁ v₀ v₁ =", _solver_call(12, e2, a2),
        SOLV_END, ""])


def solver_block_in(path):
    if not os.path.exists(path):
        return None
    with open(path, encoding="utf-8") as fh:
        s = fh.read()
    i, j = s.find(SOLV_BEGIN), s.find(SOLV_END)
    if i < 0 or j < 0 or j < i:
        return None
    return s[i:j + len(SOLV_END) + 1]


def verify_solver_block(path):
    old = solver_block_in(path)
    if old is None:
        return False, "缺标记块"
    new = solver_block()
    return _verify(old, new)


def _verify(old, new):
    ol, nl = old.rstrip("\n").split("\n"), new.rstrip("\n").split("\n")
    if ol == nl:
        return True, "%d 行逐字一致" % len(ol)
    k = 0
    while k < min(len(ol), len(nl)) and ol[k] == nl[k]:
        k += 1
    return False, "第 %d 行起不一致: 文件 %r ≠ 生成 %r" % (
        k + 1, ol[k] if k < len(ol) else None, nl[k] if k < len(nl) else None)


# ---- 5b: 九个位置的行列式恒等式（TritSolver.solve 9）----
AGDA_CROSS = os.path.join(os.path.dirname(AGDA_DET), "Matrix3CrossGF3.agda")
CROSS_BEGIN = "-- BEGIN cross-det —— 由 engineering/oracle_matrix_rank3_gf3.py --emit-cross 生成, 勿手改"
CROSS_END = "-- END cross-det"


def _idx(k):
    """Fin 3 的指标文字"""
    return ["fzero", "(fsuc fzero)", "(fsuc (fsuc fzero))"][k]


def _det9_expr(x):
    """det₉ 的求解器语法; 括号分组与 Agda 件 det₉ 的定义逐层相同"""
    t = lambda a, b, c: "((%s :* %s) :* %s)" % (x(*a), x(*b), x(*c))
    return "(((%s :+ %s :+ %s) :+\n     :- (%s :+ %s :+ %s)))" % (
        t((0, 0), (1, 1), (2, 2)), t((0, 1), (1, 2), (2, 0)), t((0, 2), (1, 0), (2, 1)),
        t((0, 2), (1, 1), (2, 0)), t((0, 1), (1, 0), (2, 2)), t((0, 0), (1, 2), (2, 1)))


def cross_block():
    """Agda 件 Matrix3CrossGF3.agda 里标记块的内容: 九个位置 (r, c) 的
    μ(S₀T₀)·μ(S₁T₁) − μ(S₀T₁)·μ(S₁T₀) = (−1)^{r+c}·a·det A（μ 是 xminor A r c, a = A r c）"""
    x = lambda r, c: "x" + _sub(3 * r + c + 1)
    DET = _det9_expr(x)
    out = [CROSS_BEGIN]
    for r in range(3):
        for c in range(3):
            S, T = other(r), other(c)
            mu = lambda p, q: "((%s :* %s) :+ :- (%s :* %s))" % (x(r, c), x(p, q), x(p, c), x(r, q))
            lhs = "(%s :* %s) :+ :- (%s :* %s)" % (mu(S[0], T[0]), mu(S[1], T[1]), mu(S[0], T[1]), mu(S[1], T[0]))
            even = (r + c) % 2 == 0
            rhs = "(%s :* (%s))" % (x(r, c), DET) if even else ":- (%s :* (%s))" % (x(r, c), DET)
            xa = lambda p, q: "xminor A %s %s %s %s" % (_idx(r), _idx(c), _idx(p), _idx(q))
            out += [
                "-- 位置 (r, c) = (%d, %d)%s" % (r, c, "" if even else "  奇合: 右边带负号"),
                "cross-det-%d-%d : ∀ (A : Mat₃) →" % (r, c),
                "  ((%s ⊗ %s) ⊕ negate (%s ⊗ %s)) ≡ %s" % (
                    xa(S[0], T[0]), xa(S[1], T[1]), xa(S[0], T[1]), xa(S[1], T[0]),
                    "(A %s %s ⊗ det₃ A)" % (_idx(r), _idx(c)) if even
                    else "negate (A %s %s ⊗ det₃ A)" % (_idx(r), _idx(c))),
                "cross-det-%d-%d A =" % (r, c),
                "  TritSolver.solve 9",
                "    (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ →",
                "     %s :=" % lhs,
                "     %s)" % rhs,
                "    refl",
                "    " + " ".join("(A %s %s)" % (_idx(i), _idx(j)) for i in range(3) for j in range(3)),
                ""]
    out += [CROSS_END, ""]
    return "\n".join(out)


def _block_in(path, begin, end):
    if not os.path.exists(path):
        return None
    with open(path, encoding="utf-8") as fh:
        s = fh.read()
    i, j = s.find(begin), s.find(end)
    if i < 0 or j < 0 or j < i:
        return None
    return s[i:j + len(end) + 1]


def cross_block_in(path):
    return _block_in(path, CROSS_BEGIN, CROSS_END)


def verify_cross_block(path):
    old = cross_block_in(path)
    if old is None:
        return False, "缺标记块"
    return _verify(old, cross_block())


def _rewrite_block(path, old, text, what):
    assert old is not None, "%s 缺少标记" % path
    with open(path, encoding="utf-8") as fh:
        s = fh.read()
    s2 = s.replace(old, text, 1)
    assert len(s2) >= len(s)
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(s2)
    print("%s 已重新生成 → %s（%d 字节 → %d 字节）" % (what, path, len(s.encode("utf-8")), len(s2.encode("utf-8"))))


def main():
    if "--emit-solver" in sys.argv:
        i = sys.argv.index("--emit-solver")
        tgt = sys.argv[i + 1] if len(sys.argv) > i + 1 else AGDA_DET
        text = solver_block()
        if tgt == "-":
            sys.stdout.write(text)
        else:
            _rewrite_block(tgt, solver_block_in(tgt), text, "det-solver 块")
        return 0
    if "--emit-cross" in sys.argv:
        i = sys.argv.index("--emit-cross")
        tgt = sys.argv[i + 1] if len(sys.argv) > i + 1 else AGDA_CROSS
        text = cross_block()
        if tgt == "-":
            sys.stdout.write(text)
        else:
            _rewrite_block(tgt, cross_block_in(tgt), text, "cross-det 块")
        return 0
    # ---- 甲 ----
    bad, dist, expect, singular = check_rank_levels()
    print("M29 甲 行列式–子式层级 = RREF 秩: 全部 %d 个 3×3 矩阵, 失配 %d 个; 分布 %s, 闭式 %s"
          % (sum(dist), bad, tuple(dist), tuple(expect)))
    assert bad == 0 and sum(dist) == 3 ** 9 and dist == expect == [1, 338, 8112, 11232]
    assert len(singular) == 1 + 338 + 8112
    # ---- 乙 ----
    viol, total, image, viol3 = check_det_sum2()
    print("M29 乙 两个秩一矩阵之和（det₃-sum₂）: %d 组 (u₀, v₀, u₁, v₁) 里行列式非零的 %d 个; 像的大小 %d = 行列式为 0 的矩阵数 %d"
          % (total, viol, image, len(singular)))
    assert viol == 0 and total == 729 * 729 and image == len(singular)
    # 单位阵 = Σₖ eₖ ⊗ eₖ 是三个秩一片之和
    I3 = [[sum(rank1(e, e)[i][j] for e in E3) % 3 for j in range(3)] for i in range(3)]
    dI = det3(I3)
    found, tried = check_det_sum2_negative(singular)
    print("M29 乙 负对照: 单位阵（三片之和）的行列式 = %d ≠ 0; 同一循环里再加一片 e₃ ⊗ e₃ 后行列式非零的 %d 组; "
          "抽样 %d 对奇异矩阵, 和的行列式非零的 %d 对" % (dI, viol3, tried, found))
    assert dI == 1 and viol3 > 0 and tried > 0 and found > 0
    # ---- 丙 ----
    viol1, total1, image1, nonzero = check_minor_rank1()
    have, n2, n3 = check_rank23_have_minors()
    print("M29 丙 秩一矩阵的 36 个有序 2×2 子式（minor₂-rank₁）: %d 组 (u, v) 里 有非零子式的 %d 个; "
          "像的大小 %d = 零矩阵 + 338 个秩一矩阵（其中 u ≠ 0 且 v ≠ 0 的 %d 组）" % (total1, viol1, image1, nonzero))
    print("M29 丙 负对照: RREF 秩 2 的 %d 个矩阵都有非零子式（%d 个）; RREF 秩 3 的 %d 个矩阵行列式都非零"
          % (n2, have, n3))
    assert viol1 == 0 and total1 == 27 * 27 and image1 == 1 + 338 and nonzero == 26 * 26
    assert n2 == 8112 and have == n2 and n3 == 11232
    # ---- 丁 ----
    lv, per = check_laderman_levels()
    print("M29 丁 Laderman 23 个首因子的行列式–子式层级: 1 / 2 / 3 各 %d / %d / %d 项, Σ = %d; 与 M28 逐项片块数%s"
          % (lv.count(1), lv.count(2), lv.count(3), sum(lv), "逐项相同" if lv == per else "不同 ✗"))
    assert lv == per and (lv.count(1), lv.count(2), lv.count(3)) == (17, 4, 2) and sum(lv) == 31
    # ---- 5b 预核对（闭式秩分解 / 行列式恒等式; Agda 侧未做）----
    n, badn, bad, badpivot, n2, badblk = check_closed_form()
    print("5b 预核对 闭式秩分解: 全部 %d 个矩阵, 片数 ≠ RREF 秩 %d 个, 重建失配 %d 个, 交叉子式判据失配 %d 个; "
          "秩 2 的 %d 个矩阵里消元块 B' 行列式非零的 %d 个" % (n, badn, bad, badpivot, n2, badblk))
    assert n == 3 ** 9 and badn == 0 and bad == 0 and badpivot == 0 and n2 == 8112 and badblk == 0
    signed, unsigned, prem = check_cross_det()
    print("5b 预核对 行列式恒等式 μ₀₀μ₁₁ − μ₀₁μ₁₀ = (−1)^{r+c}·a·det A: %d 个 (矩阵, 位置) 里带符号失配 %d 个; "
          "去掉符号后失配 %d 个; 前提 a·det A ≠ 0 的 %d 个" % (n * 9, signed, unsigned, prem))
    assert signed == 0 and unsigned > 0 and prem > 0
    # ---- Agda 件里的求解器块: 缺省运行时逐字对账 ----
    if os.path.exists(AGDA_DET):
        same, msg = verify_solver_block(AGDA_DET)
        print("M29 求解器块对账(%s): %s" % (os.path.basename(AGDA_DET), msg))
        assert same
    if os.path.exists(AGDA_CROSS):
        same, msg = verify_cross_block(AGDA_CROSS)
        print("5b 行列式恒等式块对账(%s): %s" % (os.path.basename(AGDA_CROSS), msg))
        assert same
    print("Matrix3 det/minor oracle: ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
