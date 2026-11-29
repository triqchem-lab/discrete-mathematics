
# ---- 癸: d = 1、2 的 flatten 条目（M52 / M53）----
FLAT_ENTRIES = ((1, 3), (2, 6), (3, 9), (4, 6), (6, 6), (7, 9), (9, 9), (10, 9), (12, 9), (15, 9))


def inv_gf3(G):
    """GF(3) 上方阵的逆（Gauss–Jordan）; 不可逆返回 None"""
    b = len(G)
    A = [list(G[j]) + [1 if i == j else 0 for i in range(b)] for j in range(b)]
    for c in range(b):
        p = next((i for i in range(c, b) if A[i][c]), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        s = 1 if A[c][c] == 1 else 2
        A[c] = [(x * s) % 3 for x in A[c]]
        for i in range(b):
            if i != c and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % 3 for x, y in zip(A[i], A[c])]
    return [row[b:] for row in A]


def flat_y(B):
    """y-展平 F[y][(x, k′, k)] = [b = k]·B[x](k′, a), y = 3a + b"""
    d = len(B)
    return {(3 * a + b, (x, kp, k)): (B[x][3 * kp + a] if b == k else 0)
            for x in range(d) for a in range(3) for b in range(3) for kp in range(3) for k in range(3)}


def submatrix(Fm, rows, cols):
    return [[Fm[(y, c)] for c in cols] for y in rows]


def choose_flat(B, bound):
    """M53 的选法: b = 9 时行全取; 否则按字典序贪心取无关的行; 列按字典序贪心取使子矩阵满秩; C = 子矩阵的逆。
    返回 (行, 列, C)"""
    d = len(B)
    Fm = flat_y(B)
    cols_all = [(x, kp, k) for x in range(d) for kp in range(3) for k in range(3)]
    rows = list(range(9))
    if bound < 9:
        rows, cur = [], []
        for y in range(9):
            if rank3(submatrix(Fm, cur + [y], cols_all), len(cols_all)) > len(cur):
                cur = cur + [y]
                rows.append(y)
        rows = rows[:bound]
    cols, G = [], []
    for c in cols_all:
        Gt = submatrix(Fm, rows, cols + [c])
        if rank3(Gt, len(cols) + 1) > len(cols):
            cols.append(c)
            G = Gt
        if len(cols) == bound:
            break
    assert len(cols) == bound, (len(cols), bound)
    C = inv_gf3(G)
    assert C is not None
    return rows, cols, C, G


def check_flat_entry(orbits, F, idx):
    """癸: 一条 flatten 条目的数据。
    返回 (约束行数, 维数, 基矩阵的秩, 三个循环展平秩, 选中的行, 选中的列, G·C = I 是否成立,
          负对照 1: 行改取字典序前 b 行时子矩阵的秩, 负对照 2: 列改取字典序前 b 列时子矩阵的秩)"""
    o = [q for q in orbits if q["index"] == idx][0]
    bound = o["rank_lower_bound"]
    B = nullspace3(rows9_of(F, o["rows"]), 9)
    d = len(B)
    assert 9 - len(o["rows"]) == d
    rks = [rank3([[B[k][3 * r + c] for c in range(3)] for r in range(3)], 3) for k in range(d)]
    cs = list(itertools.product(range(3), repeat=d))
    P3 = list(itertools.product(range(3), repeat=2))

    def T(c, y, z):
        return sum(c[k] * (1 if y[1] == z[1] else 0) * B[k][3 * z[0] + y[0]] for k in range(d)) % 3

    Tt = [[[T(c, y, z) for z in P3] for y in P3] for c in cs]
    cyc = (rank3([[Tt[i][j][k] for j in range(9) for k in range(9)] for i in range(3 ** d)], 81),
           rank3([[Tt[i][j][k] for i in range(3 ** d) for k in range(9)] for j in range(9)], 9 * 3 ** d),
           rank3([[Tt[i][j][k] for i in range(3 ** d) for j in range(9)] for k in range(9)], 9 * 3 ** d))
    if d == 1:
        assert cyc == (1, 3 * rks[0], 3 * rks[0]) and bound == 3 * rks[0], (idx, cyc, rks)
        return (len(o["rows"]), d, rks, cyc, None, None, None, None, None)
    rows, cols, C, G = choose_flat(B, bound)
    assert cyc[1] == bound and max(cyc) == bound, (idx, cyc, bound)
    ok = [[sum(G[j][q] * C[q][jp] for q in range(bound)) % 3 for jp in range(bound)] for j in range(bound)] == [
        [1 if j == jp else 0 for jp in range(bound)] for j in range(bound)]
    Fm = flat_y(B)
    cols_all = [(x, kp, k) for x in range(d) for kp in range(3) for k in range(3)]
    naive_rows = list(range(bound)) if bound < 9 else rows
    neg1 = rank3(submatrix(Fm, naive_rows, cols), bound)
    neg2 = rank3(submatrix(Fm, rows, cols_all[:bound]), bound)
    return (len(o["rows"]), d, rks, cyc, rows, cols, C, ok, (neg1, neg2))

