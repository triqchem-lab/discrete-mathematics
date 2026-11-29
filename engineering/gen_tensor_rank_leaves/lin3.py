"""GF(3) 线性代数的小工具 (零依赖): 列表形式的 RREF / 零空间 / 秩 / 3×3 逆"""
INV = (0, 1, 2)


def rref(rows, n):
    """rows: list of lists (length n). 返回 (RREF 行表, 秩, 主元列)"""
    R = [[x % 3 for x in r] for r in rows]
    piv = []
    i = 0
    for c in range(n):
        if i >= len(R):
            break
        p = next((k for k in range(i, len(R)) if R[k][c]), None)
        if p is None:
            continue
        R[i], R[p] = R[p], R[i]
        s = INV[R[i][c]]
        R[i] = [(x * s) % 3 for x in R[i]]
        for k in range(len(R)):
            if k != i and R[k][c]:
                f = R[k][c]
                R[k] = [(x - f * y) % 3 for x, y in zip(R[k], R[i])]
        piv.append(c)
        i += 1
    return R, i, piv


def rank(rows, n):
    return rref(rows, n)[1]


def nullspace(rows, n):
    R, rk, piv = rref(rows, n)
    free = [c for c in range(n) if c not in piv]
    out = []
    for f in free:
        v = [0] * n
        v[f] = 1
        for r, p in zip(R, piv):
            v[p] = (-r[f]) % 3
        out.append(tuple(v))
    return out


def inv3(M):
    """3×3 的逆 (列表的列表); 不可逆返回 None"""
    A = [list(M[i]) + [1 if i == j else 0 for j in range(3)] for i in range(3)]
    for c in range(3):
        p = next((r for r in range(c, 3) if A[r][c]), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        s = INV[A[c][c]]
        A[c] = [(x * s) % 3 for x in A[c]]
        for r in range(3):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [(x - f * y) % 3 for x, y in zip(A[r], A[c])]
    return [row[3:] for row in A]


def mul3(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % 3 for j in range(3)] for i in range(3)]


def canonical(w):
    """非零向量的规范代表: 第一个非零分量为 1"""
    fz = next(k for k in range(len(w)) if w[k])
    s = INV[w[fz]]
    return tuple((x * s) % 3 for x in w)


def hyperplanes(B):
    """V (基 B: d 个 n 位向量) 的全部超平面。返回 [(ω ∈ F^d 的坐标泛函, H 的基 (n 位向量表))]:
    H_w = {c ∈ F^d : w·c = 0}, 基映回矩阵空间 Σ_k c_k B_k; ω 取规范代表, 按字典序排列"""
    import itertools
    d, n = len(B), len(B[0])
    out = {}
    for w in itertools.product(range(3), repeat=d):
        if not any(w):
            continue
        w = canonical(w)
        if w in out:
            continue
        cs = nullspace([list(w)], d)
        out[w] = [tuple(sum(c[k] * B[k][j] for k in range(d)) % 3 for j in range(n)) for c in cs]
    return sorted(out.items())
