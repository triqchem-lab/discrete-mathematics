# C-T2 (Hopcroft–Kerr 2×2 over GF(3)) —— 证明链的独立数值实现(原型)。
# 目的: 在写 Agda 之前把每个约定(A / B 的方向、残差的权重、规范化的系数)跑通。
# 零外部依赖; 禁浮点。
import random
import sys
from itertools import product

F3 = (0, 1, 2)
POS = [(0, 0), (0, 1), (1, 0), (1, 1)]      # 行主序: Fin 4 的坐标


def add(x, y):
    return (x + y) % 3


def mul(x, y):
    return (x * y) % 3


def neg(x):
    return (-x) % 3


def tensor(x, y, z):
    """⟨2,2,2⟩ 的结构常数: [x.1 = z.1][x.2 = y.1][y.2 = z.2]"""
    return 1 if (x[0] == z[0] and x[1] == y[0] and y[1] == z[1]) else 0


def T4(p, y, z):
    return tensor(POS[p], POS[y], POS[z])


# Strassen 的 7 项分解(Fin 4 坐标; 与 oracle_tensor_rank_gf3.py 的 ALPHA / BETA / C 相同)
ALPHA = [[1, 0, 0, 1], [0, 0, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1], [1, 1, 0, 0], [2, 0, 1, 0], [0, 1, 0, 2]]
BETA = [[1, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 2], [2, 0, 1, 0], [0, 0, 0, 1], [1, 1, 0, 0], [0, 0, 1, 1]]
CF = [[1, 0, 0, 1], [0, 0, 1, 2], [0, 1, 0, 1], [1, 0, 1, 0], [2, 1, 0, 0], [0, 0, 0, 1], [1, 0, 0, 0]]

# ---------------------------------------------------------------------------
# 2×2 矩阵: 行主序 4 元组 (a, b, c, d) = [[a, b],[c, d]]
# ---------------------------------------------------------------------------
I2 = (1, 0, 0, 1)
J = (0, 1, 2, 0)          # [[0,1],[-1,0]]
E22 = (0, 0, 0, 1)
KAPPA = (J, E22)          # K = span{J, E22} 的基
SK = ((0, 1, 2, 0), (0, 0, 0, 1))


def mm(a, b):
    return (add(mul(a[0], b[0]), mul(a[1], b[2])),
            add(mul(a[0], b[1]), mul(a[1], b[3])),
            add(mul(a[2], b[0]), mul(a[3], b[2])),
            add(mul(a[2], b[1]), mul(a[3], b[3])))


def tr(a):
    return (a[0], a[2], a[1], a[3])


def det(a):
    return add(mul(a[0], a[3]), neg(mul(a[1], a[2])))


def inv(a):
    """det ≠ 0 时的逆: adj(A) / det。det = 0 时返回全零(Agada 的 TritInv T₀ = T₀)。"""
    d = det(a)
    di = 0 if d == 0 else (1 if d == 1 else 2)
    return (mul(di, a[3]), neg(mul(di, a[1])), neg(mul(di, a[2])), mul(di, a[0]))


GL2 = [m for m in product(F3, repeat=4) if det(m) != 0]


# ---------------------------------------------------------------------------
# K 上的张量与残差
# ---------------------------------------------------------------------------
def TK(j, y, z):
    return sum(mul(SK[j][p], T4(p, y, z)) for p in range(4)) % 3


F = (1, 0)                 # f x = [x = a]


def delta(i, y):
    return 1 if i == y else 0


def R(u, v, x, y, z):
    """forced product 两次规范化后的残差: TK ⊕ −f⊗(g⊗u) ⊕ −f⊗(g'⊗v)"""
    return add(add(TK(x, y, z), neg(mul(F[x], mul(delta(2, y), u[z])))),
               neg(mul(F[x], mul(delta(3, y), v[z]))))


def W_of(lam, u, v, y):
    """y-切片的线性组合: Σ_x Σ_z λ x z ⊗ R(x,y,z)"""
    return sum(mul(lam[x][z], R(u, v, x, y, z)) for x in range(2) for z in range(4)) % 3


def weights(u, v):
    l1 = [[0, 0, 0, 0], [0, 0, 1, 0]]
    l2 = [[0, 0, 0, 0], [0, 0, 0, 1]]
    l3 = [[0, 0, 1, 0], [0, 0, u[2], v[2]]]
    l4 = [[0, 0, 0, 1], [0, 0, u[3], v[3]]]
    #   y=2: −u₃ + u₃·R(d,2,2) = 0;  y=3: −v₃ + v₃·R(d,3,3) = 0
    #   (首版把 R(a,b₁₁,c₀₁) 误写成 1−v₃、系数取成 v₃−1, 6561 组全部在 y=3 处失败 —— 独立实现抓到)
    return (l1, l2, l3, l4)


EXPECT = ((0, 0, 1, 0), (0, 0, 0, 1), (2, 0, 0, 0), (0, 2, 0, 0))   # δ₂, δ₃, −δ₀, −δ₁


def check_residual():
    """对全部 3⁴×3⁴ = 6561 组 (u, v): 四个权重的组合恰是 δ₂, δ₃, −δ₀, −δ₁。
    负对照: λ₃ 去掉 v[2] 那一项后, 至少有一组 (u,v) 使它在 y = 3 处不为 0。"""
    n = ok = 0
    for ut in product(F3, repeat=4):
        for vt in product(F3, repeat=4):
            u, v = list(ut), list(vt)
            for k, lam in enumerate(weights(u, v)):
                n += 1
                if tuple(W_of(lam, u, v, y) for y in range(4)) == EXPECT[k]:
                    ok += 1
    # 负对照
    bad = 0
    for ut in product(F3, repeat=4):
        for vt in product(F3, repeat=4):
            u, v = list(ut), list(vt)
            l3 = [[0, 0, 1, 0], [0, 0, u[2], 0]]        # 漏掉 v[2]·δ(d,3)
            if W_of(l3, u, v, 3) != 2:                  # 应为 −δ₀ 在 y = 3 处 = 0
                bad += 1
    return n, ok, bad


# ---------------------------------------------------------------------------
# 分类: 每个非零泛函 ℓ 的见证 (P, Q)
# ---------------------------------------------------------------------------
def idx(i, k):
    return 2 * i + k


def e(m, i, j):
    """矩阵元素 m[i][j]（行主序 4 元组）"""
    return m[2 * i + j]


def witness_data(P, Q):
    Pi = inv(P)
    Qi = inv(Q)
    PiT = tr(Pi)
    rows = tuple(tuple(mm(mm(Pi, KAPPA[j]), Q)[p] for p in range(4)) for j in range(2))
    A = [[e(Qi, jp, j) if k == kp else 0 for (j, k) in POS] for (jp, kp) in POS]        # A[y'][y]
    cA = [[e(Q, j, jp) if k == kp else 0 for (jp, kp) in POS] for (j, k) in POS]        # cA[y][y0]
    B = [[e(P, i, ip) if k == kp else 0 for (i, k) in POS] for (ip, kp) in POS]         # B[z'][z]
    cB = [[e(PiT, i, ip) if k == kp else 0 for (ip, kp) in POS] for (i, k) in POS]      # cB[z][z0]
    return rows, A, cA, B, cB


def wit_ok(P, Q, l):
    rows, A, cA, B, cB = witness_data(P, Q)
    # ker
    for j in range(2):
        if sum(mul(rows[j][p], l[p]) for p in range(4)) % 3 != 0:
            return False
    # invA / invB
    for yp in range(4):
        for y0 in range(4):
            if sum(mul(cA[y][y0], A[yp][y]) for y in range(4)) % 3 != delta(yp, y0):
                return False
            if sum(mul(cB[z][y0], B[yp][z]) for z in range(4)) % 3 != delta(yp, y0):
                return False
    # sym
    for j, y, z in product(range(2), range(4), range(4)):
        tw = sum(mul(rows[j][p], T4(p, y, z)) for p in range(4))
        rhs = sum(mul(A[yp][y], mul(B[zp][z], TK(j, yp, zp))) for yp in range(4) for zp in range(4))
        if tw % 3 != rhs % 3:
            return False
    return True


def classify_all():
    """对 80 个非零泛函各找一个 (P, Q)。返回 {ℓ: (P, Q)} 与统计。"""
    table = {}
    tried = 0
    for lt in product(F3, repeat=4):
        if lt == (0, 0, 0, 0):
            continue
        found = None
        for P in GL2:
            for Q in GL2:
                tried += 1
                if wit_ok(P, Q, lt):
                    found = (P, Q)
                    break
            if found:
                break
        assert found is not None, lt
        table[lt] = found
    return table, tried


# ---------------------------------------------------------------------------
# 端到端: Strassen 分解 → 限制 → 丢项 → 搬到 K → 两次规范化 → 残差权重
# ---------------------------------------------------------------------------
def decomp_value(A, B, Cf, x, y, z):
    return sum(mul(A[k][x], mul(B[k][y], Cf[k][z])) for k in range(len(A))) % 3


def normalize(T, c, f, g, A, B, Cf):
    """slice-normalize 的构造(镜像 Agda):
       T(x,y,c) ≡ f x ⊗ g y; 取第一个 rc i c ≠ 0 的项 i₀; w = (rc i₀ c)⁻¹·rc i₀;
       其余项 rc' i z = rc i z ⊕ −((rc i c ⊗ ki) ⊗ rc i₀ z); 去掉 i₀。"""
    r = len(A)
    i0 = next(i for i in range(r) if Cf[i][c] != 0)
    k = Cf[i0][c]
    ki = 1 if k == 1 else 2
    w = [mul(ki, Cf[i0][z]) for z in range(4)]
    assert w[c] == 1
    A2 = [A[i] for i in range(r) if i != i0]
    B2 = [B[i] for i in range(r) if i != i0]
    C2 = [[add(Cf[i][z], neg(mul(mul(Cf[i][c], ki), Cf[i0][z]))) for z in range(4)]
          for i in range(r) if i != i0]
    return w, A2, B2, C2


def check_end_to_end(verbose=False):
    """对 Strassen 7 项分解的每一项 i₀: ℓ = α_{i₀} 非零 ⇒ 见证 ⇒ T_W 有 6 项分解 ⇒ 搬到 K 仍是分解
       ⇒ 两次规范化后残差有 4 项分解 ⇒ 四个权重给出 δ。"""
    n = ok_restr = ok_transfer = ok_res = ok_w = 0
    used = set()
    for i0 in range(7):
        l = ALPHA[i0]
        (P, Q), = [classify_cache[tuple(l)]]
        used.add((P, Q))
        rows, A, cA, B, cB = witness_data(P, Q)
        keep = [i for i in range(7) if i != i0]
        As = [[sum(mul(rows[j][p], ALPHA[i][p]) for p in range(4)) % 3 for j in range(2)] for i in keep]
        Bs = [BETA[i] for i in keep]
        Cs = [CF[i] for i in keep]
        n += 1
        good = True
        for j, y, z in product(range(2), range(4), range(4)):
            tw = sum(mul(rows[j][p], T4(p, y, z)) for p in range(4))
            if decomp_value(As, Bs, Cs, j, y, z) != tw % 3:
                good = False
        ok_restr += good
        # 丢掉的那一项在 W 上恒零
        assert all(sum(mul(rows[j][p], l[p]) for p in range(4)) % 3 == 0 for j in range(2))
        # 搬到 K: rb' i y0 = Σ_y cA[y][y0]·b i y; rc' i z0 = Σ_z cB[z][z0]·c i z
        Bt = [[sum(mul(cA[y][y0], Bs[i][y]) for y in range(4)) % 3 for y0 in range(4)] for i in range(6)]
        Ct = [[sum(mul(cB[z][z0], Cs[i][z]) for z in range(4)) % 3 for z0 in range(4)] for i in range(6)]
        good = all(decomp_value(As, Bt, Ct, j, y0, z0) == TK(j, y0, z0)
                   for j, y0, z0 in product(range(2), range(4), range(4)))
        ok_transfer += good
        # 两次规范化
        g = [delta(2, y) for y in range(4)]
        g1 = [delta(3, y) for y in range(4)]
        w0, A1, B1, C1 = normalize(TK, 0, F, g, As, Bt, Ct)
        gp = [add(g1[y], neg(mul(w0[1], g[y]))) for y in range(4)]
        assert gp[3] == 1
        w1, A2, B2, C2 = normalize(TK, 1, F, gp, A1, B1, C1)
        assert len(A2) == 4
        # R₂ = TK ⊕ −f⊗g⊗w₀ ⊕ −f⊗g''⊗w₁,  g'' = g' ⊕ −(w₀₁·g)
        #    = TK ⊕ −f⊗g'⊗w₁ ⊕ −f⊗g⊗(w₀ − w₀₁·w₁)   (首版把 u 写成 w₀ + w₀₁·w₁, 7 个里错 4 个)
        u = [add(w0[z], neg(mul(w0[1], w1[z]))) for z in range(4)]
        v = w1
        good = all(decomp_value(A2, B2, C2, x, y, z) == R(u, v, x, y, z)
                   for x, y, z in product(range(2), range(4), range(4)))
        ok_res += good
        good = all(tuple(W_of(lam, u, v, y) for y in range(4)) == EXPECT[q]
                   for q, lam in enumerate(weights(u, v)))
        ok_w += good
        if verbose:
            print("i₀=%d ℓ=%s P=%s Q=%s restr=%s transfer=%s res=%s w=%s" % (i0, l, P, Q, *[], ))
    return n, ok_restr, ok_transfer, ok_res, ok_w, len(used)


if __name__ == "__main__":
    n, ok, bad = check_residual()
    print("残差权重: %d/%d (6561 组 (u,v) × 4 个权重); 负对照(漏项后出错) %d 组" % (ok, n, bad))
    assert n == 6561 * 4 and ok == n and bad > 0
    classify_cache, tried = classify_all()
    print("分类: 80 个非零泛函全部有见证; 试探 %d 对 (P,Q); 不同的 (P,Q) 共 %d 对"
          % (tried, len(set(classify_cache.values()))))
    assert len(classify_cache) == 80
    res = check_end_to_end()
    print("端到端(Strassen 的 7 项各当一次 i₀): 限制 %d/%d, 搬到 K %d/%d, 残差 %d/%d, 权重 %d/%d; 用到的 (P,Q) %d 对"
          % (res[1], res[0], res[2], res[0], res[3], res[0], res[4], res[0], res[5]))
    assert res[0] == 7 and res[1] == res[2] == res[3] == res[4] == 7
    print("proto: ALL_PASS")
