# 808,704 = 144 × 5,616 这条计数路线的全枚举核对（只读、零外部依赖；2026-12-16 实测约 20 秒）。
#
# 记号与内核一致（Logic.F27Copies / F27Reps / PlaneCanon27）：
#   · 补空间 C = {N : N₁₁ = 0}；N 无 F₃ 特值 ⟺ noEig T₀ (N 的 8 个坐标)（OrbitCount27.noEig：det(N − rI) ≠ 0，r = 0, 1, 2）
#   · 一份嵌入 S(N) = span{I, N, N²}（27 个成员）；代表元 = S(N) 里参数字典序最小的非纯量元（span-rep-param 的约定）
#   · 过 I 的平面 span{I, N}；规范代表元 r：N₁₁ = 0 且 8 个坐标里首个非零分量为 1（MatrixEnum27.canonRep）
#   · 归一化可逆矩阵：可逆，且 9 个坐标（按行读）里首个非零分量为 1
# 待核对的断言（第④段要证的双射 (k, Y) ↦ Y·span{I, repOf k}）：
#   P1 互不相同的 S(N) 恰 144 份，代表元两两不同
#   P2 归一化可逆矩阵恰 5,616 个
#   P3 (k, Y) ∈ 144 × 5,616 给出的 Y·span{I, repOf k} 两两不同，共 808,704 个，且全是全可逆的 8 元平面
#   P4 144 × 5,616 = 808,704 = 11,232 × 576 ÷ 8
#   P5 抽样：每个全可逆平面恰 4 个归一化元，对应 4 个不同的过 I 平移、4 个不同的规范代表元，其中恰 1 个在 144 里
#   P6 规范代表元恰 576 个（与 MatrixEnum27.planeRepCount-576 对账）
import itertools, sys, time

add = lambda a, b: (a + b) % 3
mul = lambda a, b: (a * b) % 3
inv3 = (1, 1, 2)          # Trit 的乘法逆（下标 0 不用）

def det(M):
    (a, b, c), (d, e, f), (g, h, i) = M
    return (a * e * i + b * f * g + c * d * h - c * e * g - b * d * i - a * f * h) % 3

def mm(A, B):
    return tuple(tuple(add(add(mul(A[i][0], B[0][j]), mul(A[i][1], B[1][j])), mul(A[i][2], B[2][j]))
                       for j in range(3)) for i in range(3))

def lin(a, b, N):          # a·I + b·N
    return tuple(tuple(add(a if r == c else 0, mul(b, N[r][c])) for c in range(3)) for r in range(3))

def par(x, y, z, N):       # x·I + y·N + z·N²
    N2 = mm(N, N)
    return tuple(tuple(add(add(x if r == c else 0, mul(y, N[r][c])), mul(z, N2[r][c])) for c in range(3)) for r in range(3))

def firstnz(flat):
    for v in flat:
        if v:
            return v
    return 0

def canon(N):              # N₁₁ = 0 的矩阵是否规范：其余 8 个坐标里首个非零分量为 1
    return firstnz([N[0][1], N[0][2], N[1][0], N[1][1], N[1][2], N[2][0], N[2][1], N[2][2]]) == 1

def noeig(N):
    # OrbitCount27.noEig：det(N) ≠ 0、det(N + I) ≠ 0、det(N + 2I) ≠ 0（即 N 没有 F₃ 特征值）
    return all(det(tuple(tuple((N[i][j] + t) % 3 if i == j else N[i][j] for j in range(3)) for i in range(3)))
               for t in range(3))

I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
flat9 = lambda M: [M[r][c] for r in range(3) for c in range(3)]
allmat = list(itertools.product(range(3), repeat=9))     # 3⁹ = 19,683 个矩阵，坐标按行读
mats = [tuple(tuple(m[3 * r + c] for c in range(3)) for r in range(3)) for m in allmat]

t0 = time.time()
fails = 0
def check(name, ok, detail=""):
    global fails
    fails += 0 if ok else 1
    print(("PASS " if ok else "FAIL ") + name + (("：" + detail) if detail else ""))

# ---- P1：144 份，代表元两两不同
copies = {}                # 代表元 -> 是否已见
for N in mats:
    if N[0][0] != 0 or not noeig(N):
        continue
    members = [par(x, y, z, N) for x in range(3) for y in range(3) for z in range(3) if (y, z) != (0, 0)]
    rep = min(members, key=flat9)
    copies[rep] = True
reps = sorted(copies, key=flat9)
check("P1 互不相同的份 = 144，代表元两两不同", len(reps) == 144, f"{len(reps)} 份 / {len(set(reps))} 个代表元")

# ---- P2：归一化可逆矩阵
def minv(M):
    # (det M)⁻¹ · adj M；adj M 是余子式矩阵的转置
    D = det(M)
    if D == 0:
        return None
    adj = [[0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            rows = [r for r in range(3) if r != i]
            cols = [c for c in range(3) if c != j]
            m = [[M[r][c] for c in cols] for r in rows]
            cof = (mul(m[0][0], m[1][1]) - mul(m[0][1], m[1][0])) * (-1) ** (i + j)
            adj[j][i] = cof % 3
    return tuple(tuple(mul(inv3[D], adj[r][c]) for c in range(3)) for r in range(3))

check("P0 minv 确实是双边逆（全部 11,232 个可逆矩阵）",
      all(mm(M, minv(M)) == I and mm(minv(M), M) == I for M in mats if det(M) != 0))
nrm = [M for M in mats if det(M) != 0 and firstnz(flat9(M)) == 1]
check("P2 归一化可逆矩阵 = 5,616", len(nrm) == 5616, f"{len(nrm)} 个")
check("P2' 可逆矩阵 = 11,232", sum(1 for M in mats if det(M) != 0) == 11232)

# ---- P3：双射
planes = set()
t1 = time.time()
notallinv = 0
for k in reps:
    for Y in nrm:
        el = [mm(Y, lin(a, b, k)) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
        if any(det(E) == 0 for E in el):
            notallinv += 1
            continue
        planes.add(frozenset(el))
t2 = time.time()
check("P3 (k, Y) 给出的平面两两不同、共 808,704 个", len(planes) == 808704 and notallinv == 0,
      f"{len(planes)} 个；不是全可逆的 {notallinv} 个；用时 {t2 - t1:.1f} 秒")

# ---- P4：算术
check("P4 144 × 5,616 = 808,704 = 11,232 × 576 ÷ 8", 144 * 5616 == 808704 == 11232 * 576 // 8)

# ---- P5 / P6
goodreps = set()
for N in mats:
    if N[0][0] == 0 and canon(N) and all(det(lin(a, b, N)) for a in range(3) for b in range(3) if (a, b) != (0, 0)):
        goodreps.add(N)
check("P6 规范代表元 = 576", len(goodreps) == 576, f"{len(goodreps)} 个")

import random
random.seed(20261216)
sample = random.sample(sorted(planes, key=lambda p: sorted(flat9(E) for E in p)), 40)
ok5 = True
for P in sample:
    ns = [E for E in P if firstnz(flat9(E)) == 1]
    thr = {frozenset(mm(minv(Y), E) for E in P) for Y in ns}            # 过 I 的平移 Y⁻¹·P
    cr = set()
    for Q in thr:
        gen = [E for E in Q if E != I]
        r = [E for E in gen if E[0][0] == 0 and canon(E)]
        cr.add(r[0] if r else None)
    ok5 &= (len(ns) == 4 and len(thr) == 4 and len(cr) == 4 and None not in cr
            and sum(1 for r in cr if r in reps) == 1 and cr <= goodreps)
check("P5 抽样 40 个平面：4 个归一化元、4 个过 I 平移、4 个规范代表元、恰 1 个在 144 里", ok5)
print(f"用时 {time.time() - t0:.1f} 秒；失败 {fails} 项")
sys.exit(1 if fails else 0)
