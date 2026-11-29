#!/usr/bin/env python3
# 2×2 类比暴力: traceless 非零 A 的切片 (4×4) 是否为 ≤ 3 个秩一矩阵之和; 以及 3×3 的子式行列式
import itertools, random
def mm(n, x, y, z):
    i, j = x; a, b = y; k, kk = z
    return int(i == k) * int(j == a) * int(b == kk)
def SL(n, A, y, z):
    return sum(A[i][j] * mm(n, (i, j), y, z) for i in range(n) for j in range(n)) % 3
def rank(M):
    M = [list(r) for r in M]; rows = len(M); cols = len(M[0]); r = 0
    for c in range(cols):
        p = next((i for i in range(r, rows) if M[i][c] % 3), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        iv = {1: 1, 2: 2}[M[r][c] % 3]
        M[r] = [(x * iv) % 3 for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] % 3:
                f = M[i][c]; M[i] = [(x - f * y) % 3 for x, y in zip(M[i], M[r])]
        r += 1
    return r
def is_rank1(M):
    return any(any(r) for r in M) and rank(M) == 1
V4 = [v for v in itertools.product(range(3), repeat=4) if any(v)]
reps, seen = [], set()
for u in V4:                      # 射影代表
    if u in seen: continue
    seen.add(u); seen.add(tuple((2 * x) % 3 for x in u)); reps.append(u)
R = [tuple(tuple((u[p] * v[q]) % 3 for q in range(4)) for p in range(4)) for u in reps for v in V4]
print("4×4 秩一矩阵（u 取射影代表, v 取全部非零向量）:", len(R), "= 13 × 32")
Y2 = list(itertools.product(range(3), repeat=2))
found = 0; cnt = 0
Rset = set(R)
for ent in itertools.product(range(3), repeat=4):
    if sum(ent) % 3 != 0 or not any(ent):
        continue
    A = [[ent[0], ent[1]], [ent[2], ent[3]]]
    S = tuple(tuple(SL(2, A, Y2[p], Y2[q]) for q in range(4)) for p in range(4))
    cnt += 1
    hit = False
    for M1 in R:
        for M2 in R:
            D = tuple(tuple((S[p][q] - M1[p][q] - M2[p][q]) % 3 for q in range(4)) for p in range(4))
            if (not any(any(r) for r in D)) or D in Rset:
                hit = True; break
        if hit: break
    if hit:
        found += 1
print("2×2 类比: traceless 非零矩阵 %d 个, 其中切片是 ≤ 3 个秩一矩阵之和的 %d 个" % (cnt, found))
def det3(M):
    (a, b, c), (d, e, f), (g, h, i) = M
    return (a*e*i + b*f*g + c*d*h - c*e*g - b*d*i - a*f*h) % 3
rng = random.Random(7)
bad = cnt = 0
for _ in range(2000):
    A = [[rng.randrange(3) for _ in range(3)] for _ in range(3)]
    for i0, j0 in itertools.product(range(3), repeat=2):
        if A[i0][j0] == 0: continue
        X = [[SL(3, A, (i0, b), (j0, k)) for k in range(3)] for b in range(3)]
        if det3(X) != A[i0][j0] or A[i0][j0] == 0:
            bad += 1
        cnt += 1
print("3×3: 非零元处的 3×3 子式行列式 = A[i0][j0] ≠ 0: 核对 %d 处, 失配 %d" % (cnt, bad))
