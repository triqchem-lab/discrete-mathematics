#!/usr/bin/env python3
# 5b 预核对（仓库外草稿）: 3×3 闭式秩分解公式 + Desnanot–Jacobi 型恒等式, 全枚举
import itertools, sys
sys.path.insert(0, '/Users/zesheng/work/discrete-mathematics/engineering')
import oracle_rank3_witness_gf3 as O

INV = {1: 1, 2: 2}
def det3(A):
    (a, b, c), (d, e, f), (g, h, i) = A
    return (a*e*i + b*f*g + c*d*h - c*e*g - b*d*i - a*f*h) % 3
def other(r):
    return [p for p in range(3) if p != r]
def rank1(u, v):
    return [[u[i]*v[j] % 3 for j in range(3)] for i in range(3)]

def factor2(x, y, z, w):
    """2×2 奇异矩阵 [[x,y],[z,w]] 的秩一分解; 返回 (u, v)"""
    assert (x*w - y*z) % 3 == 0
    if x:
        return [x, z], [1, y*INV[x] % 3]
    if z == 0:                      # 第一列全零
        return [y, w], [0, 1]
    assert y == 0                   # 第一行全零
    return [0, 1], [z, w]

def factor3(A):
    """闭式分解: 返回片块列表 [(u, v)], 片数 = 秩"""
    if det3(A):
        return [([A[i][k] for i in range(3)], [1 if j == k else 0 for j in range(3)]) for k in range(3)]
    nz = [(i, j) for i in range(3) for j in range(3) if A[i][j]]
    if not nz:
        return []
    r, c = nz[0]
    a = A[r][c]
    mu = lambda p, q: (a*A[p][q] - A[p][c]*A[r][q]) % 3        # 交叉子式: 行 (r, p), 列 (c, q)
    piv = [(p, q) for p in other(r) for q in other(c) if mu(p, q)]
    if not piv:                                                    # 秩 1
        return [([A[i][c] for i in range(3)], [INV[a]*A[r][j] % 3 for j in range(3)])]
    S, T = other(r), other(c)
    k = [0 if p == r else A[p][c]*INV[a] % 3 for p in range(3)]
    Bp = [[(A[p][q] - k[p]*A[r][q]) % 3 for q in T] for p in S]
    up, vp = factor2(*[Bp[0][0], Bp[0][1], Bp[1][0], Bp[1][1]])
    e0 = [1 if p == r else 0 for p in range(3)]
    u0 = [(e0[p] + k[p]) % 3 for p in range(3)]
    v0 = [A[r][q] for q in range(3)]
    u1 = [up[S.index(p)] if p != r else 0 for p in range(3)]
    v1 = [vp[T.index(q)] if q != c else 0 for q in range(3)]
    return [(u0, v0), (u1, v1)]

def main():
    n = bad = badn = badmu = badpivot = 0
    hist = {}
    for ent in itertools.product(range(3), repeat=9):
        A = [list(ent[3*i:3*i+3]) for i in range(3)]
        n += 1
        rk = O.gf3_rank(A)
        pcs = factor3(A)
        if len(pcs) != rk:
            badn += 1
        S = [[sum(u[i]*v[j] for (u, v) in pcs) % 3 for j in range(3)] for i in range(3)]
        if S != A:
            bad += 1
        # 每个片块确实是秩一矩阵（形如 u ⊗ v, 自动成立）; 片数 ≤ 3
        assert len(pcs) <= 3
        # 「交叉子式」判据: 固定主元 (r, c) = 第一个非零元, A 的秩 ≥ 2 ⟺ 存在 p≠r, q≠c 使 mu(p,q) ≠ 0
        nz = [(i, j) for i in range(3) for j in range(3) if A[i][j]]
        if nz:
            r, c = nz[0]
            a = A[r][c]
            has = any((a*A[p][q] - A[p][c]*A[r][q]) % 3 for p in other(r) for q in other(c))
            if has != (rk >= 2):
                badpivot += 1
            # 对任意 (r, c)（不要求是第一个非零元）只要 A[r][c] ≠ 0: 同一判据也成立
            for (rr, cc) in nz:
                aa = A[rr][cc]
                has2 = any((aa*A[p][q] - A[p][cc]*A[rr][q]) % 3 for p in other(rr) for q in other(cc))
                if has2 != (rk >= 2):
                    badpivot += 1000000
        # 行列式恒等式（无前提）: 对每个 (r, c), 记 a = A[r][c], μ(p,q) = a·A[p][q] − A[p][c]·A[r][q], S = other(r), T = other(c):
        #   μ(S0,T0)·μ(S1,T1) − μ(S0,T1)·μ(S1,T0) ≡ a · det A
        for r in range(3):
            for c in range(3):
                S_, T_ = other(r), other(c)
                a_ = A[r][c]
                mu = lambda p, q: (a_*A[p][q] - A[p][c]*A[r][q]) % 3
                lhs = (mu(S_[0], T_[0])*mu(S_[1], T_[1]) - mu(S_[0], T_[1])*mu(S_[1], T_[0])) % 3
                if lhs != a_*det3(A) % 3:
                    badmu += 1
        hist[len(pcs)] = hist.get(len(pcs), 0) + 1
    print("矩阵数 %d; 片数 ≠ 秩: %d; 重建失配: %d; 交叉子式判据失配: %d; 行列式恒等式失配: %d; 片数分布 %s"
          % (n, badn, bad, badpivot, badmu, dict(sorted(hist.items()))))

main()
