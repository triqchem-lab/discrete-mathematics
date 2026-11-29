# 互补幂等恒等式的 oracle 原型（外部文档「阶段 1」的数学内核; 2026-11-28）。
# 论断: 设 T = Σ_t A_t ⊗ B_t ⊗ C_t 是 ⟨n,n,n⟩ 的分解。A_t = L_t R_tᵀ 取满秩分解 (r_t = rank A_t),
#   X = [L_t ⊗ vec(B_t)], Y = [R_t ⊗ vec(C_t)] (n³ × N, N = Σ r_t), 则 P = XYᵀ 是 n³×n³ 置换矩阵;
#   Γ = Yᵀ P⁻¹ X 幂等; Π = I − Γ = U Vᵀ (秩 ρ);
#   l_t = L_t U_t, m_s = R_s V_s (n×ρ), 则对一切 t, s:
#       A_t B_s C_tᵀ A_s = δ_ts A_t − l_t m_sᵀ        (行主序向量化: b[(j,k)] = B[j][k], c[(i,k)] = C[i][k])
#   当 ρ = 0 (Δ = 0) 时: A_t B_s C_tᵀ A_s = δ_ts A_t, 特别地 R_tᵀ B_t C_tᵀ L_t = I_{r_t},
#   故 rank B_t ≥ r_t, rank C_t ≥ r_t。
# 在真实分解上核对: Laderman 23 项 (3×3, GF(3)) 与 Strassen 7 项 (2×2, GF(3)); 带负对照。零外部依赖, 禁浮点。
import sys
from collections import Counter

sys.path.insert(0, 'engineering')
import oracle_rank3_witness_gf3 as O          # LAD 表, mm_tab, check_scheme, gf3_rank
import oracle_tensor_rank_gf3 as S            # Strassen 的 ALPHA / BETA / C


def inv(a):
    return {1: 1, 2: 2}[a % 3]


def mat(col, n):
    return [[col[n * i + j] % 3 for j in range(n)] for i in range(n)]


def mul(M1, M2):
    """GF(3) 矩阵乘; 内维为 0 时乘积是全零(列数取 M1 的列数, 供 ρ = 0 时 l_t m_sᵀ 用)"""
    n = len(M1)
    m = len(M2)
    if m == 0:
        cols = len(M1[0]) if (M1 and M1[0]) else 0
        return [[0] * cols for _ in range(n)]
    p = len(M2[0])
    return [[sum(M1[i][k] * M2[k][j] for k in range(m)) % 3 for j in range(p)] for i in range(n)]


def tr(M):
    return [list(r) for r in zip(*M)]


def add(M1, M2):
    return [[(a + b) % 3 for a, b in zip(r1, r2)] for r1, r2 in zip(M1, M2)]


def rankM(M):
    return O.gf3_rank([list(r) for r in M]) if M and M[0] else 0


def full_rank_factor(A, n):
    """A = L Rᵀ: L = A 的主元列 (n×r), Rᵀ = A 的 RREF 非零行 (r×n)"""
    rows = [list(r) for r in A]
    pivcols = []
    r0 = 0
    for c in range(n):
        p = next((i for i in range(r0, n) if rows[i][c] % 3), None)
        if p is None:
            continue
        rows[r0], rows[p] = rows[p], rows[r0]
        iv = inv(rows[r0][c])
        rows[r0] = [(x * iv) % 3 for x in rows[r0]]
        for i in range(n):
            if i != r0 and rows[i][c] % 3:
                f = rows[i][c]
                rows[i] = [(x - f * y) % 3 for x, y in zip(rows[i], rows[r0])]
        pivcols.append(c)
        r0 += 1
    L = [[A[i][c] for c in pivcols] for i in range(n)]
    Rt = rows[:r0]
    return L, Rt


def kron_cols(L, v):
    """L ⊗ v: 行指标 (i, (j,k)) = i * len(v) + p, 列指标 = L 的列"""
    return [[L[i][a] * v[p] % 3 for a in range(len(L[0]))] for i in range(len(L)) for p in range(len(v))]


def Tmat(M):
    return [list(r) for r in zip(*M)]


def mmM(M1, M2):
    return mul(M1, M2)


def check_idempotent(A, B, C, n, label):
    r = len(A)
    ok_all = True
    Ls, Rts, rs = [], [], []
    for t in range(r):
        L, Rt = full_rank_factor(A[t], n)
        assert mul(L, Rt) == [[x % 3 for x in row] for row in A[t]], 'factorization'
        Ls.append(L); Rts.append(Rt); rs.append(len(Rt))
    N = sum(rs)
    # X, Y: n³ × N, 块 t 占 rs[t] 列
    X = [[0] * N for _ in range(n ** 3)]
    Y = [[0] * N for _ in range(n ** 3)]
    off = 0
    for t in range(r):
        bt = sum(B[t], []); ct = sum(C[t], [])
        Xt = kron_cols(Ls[t], bt); Yt = kron_cols(Tmat(Rts[t]), ct)
        for row in range(n ** 3):
            X[row][off:off + rs[t]] = Xt[row]
            Y[row][off:off + rs[t]] = Yt[row]
        off += rs[t]
    # P = XYᵀ
    P = mul(X, Tmat(Y))
    perm = all(sorted(row) == [0] * (n ** 3 - 1) + [1] for row in P) and all(
        sorted(col) == [0] * (n ** 3 - 1) + [1] for col in zip(*P))
    # P 应等于张量自己的 (A 行 ⊗ B | A 列 ⊗ C) 展平
    Pexp = [[0] * (n ** 3) for _ in range(n ** 3)]
    # 重新按定义填: 列指标 (i', (i'', k')) 行指标 (i, (j,k)): 值 Σ_t A_t[i][i'] B_t[j][k] C_t[i''][k']
    for i in range(n):
        for j in range(n):
            for k in range(n):
                for ip in range(n):
                    for ipp in range(n):
                        for kp in range(n):
                            Pexp[i * n * n + j * n + k][ip * n * n + ipp * n + kp] = sum(
                                A[t][i][ip] * B[t][j][k] * C[t][ipp][kp] for t in range(r)) % 3
    P_is_expected = (P == Pexp)
    # Γ = Yᵀ Pᵀ X
    G = mul(mul(Tmat(Y), Tmat(P)), X)
    G2 = mul(G, G)
    idem = (G2 == G)
    rkG = O.gf3_rank(G)
    Pi = [[(1 if i == j else 0) - G[i][j] % 3 for j in range(N)] for i in range(N)]
    # Π 的满秩分解 Π = U Vᵀ: U = 主元列, Vᵀ = RREF 非零行
    rows = [list(row) for row in Pi]
    pivcols = []; r0 = 0
    for c in range(N):
        p = next((i for i in range(r0, N) if rows[i][c] % 3), None)
        if p is None:
            continue
        rows[r0], rows[p] = rows[p], rows[r0]
        iv = inv(rows[r0][c]); rows[r0] = [(x * iv) % 3 for x in rows[r0]]
        for i in range(N):
            if i != r0 and rows[i][c] % 3:
                f = rows[i][c]; rows[i] = [(x - f * y) % 3 for x, y in zip(rows[i], rows[r0])]
        pivcols.append(c); r0 += 1
    rho = r0
    Vt = rows[:rho]
    if rho > 0:
        U = [[Pi[i][c] for c in pivcols] for i in range(N)]
        assert mul(U, Vt) == [[x % 3 for x in row] for row in Pi], 'Π = U Vᵀ'
        V = Tmat(Vt)                                      # N × ρ
        ls = [mul(Ls[t], [U[off + a] for a in range(rs[t])]) for t, off in zip(range(r), [sum(rs[:t]) for t in range(r)])]
        ms = [mul(Tmat(Rts[t]), [V[off + a] for a in range(rs[t])]) for t, off in zip(range(r), [sum(rs[:t]) for t in range(r)])]
    else:
        assert all(x % 3 == 0 for row in Pi for x in row), 'ρ = 0 但 Π 非零'
        ls = [[[] for _ in range(n)] for t in range(r)]   # n × 0
        ms = [[[] for _ in range(n)] for t in range(r)]
    # 恒等式: A_t B_s C_tᵀ A_s + l_t m_sᵀ = δ_ts A_t ; 也测不带转置的写法
    def lmm(t, s):
        return [[0] * n for _ in range(n)] if rho == 0 else mul(ls[t], Tmat(ms[s]))
    bad_T, bad_noT = 0, 0
    for t in range(r):
        for s in range(r):
            rhs = [[(1 if t == s else 0) * A[t][i][j] for j in range(n)] for i in range(n)]
            lhs_T = add(mul(mul(mul(A[t], B[s]), Tmat(C[t])), A[s]), lmm(t, s))
            lhs_no = add(mul(mul(mul(A[t], B[s]), C[t]), A[s]), lmm(t, s))
            bad_T += sum(1 for i in range(n) for j in range(n) if lhs_T[i][j] != rhs[i][j])
            bad_noT += sum(1 for i in range(n) for j in range(n) if lhs_no[i][j] != rhs[i][j])
    prof = Counter(rs)
    print('=== %s: r = %d, n = %d' % (label, r, n))
    print('  首因子秩剖面 (n1,n2,n3) = (%d,%d,%d), Σ r_t = %d, Δ = Σ r_t − n³ = %d' % (prof.get(1, 0), prof.get(2, 0), prof.get(3, 0), N, N - n ** 3))
    print('  rank X = %d, rank Y = %d (N = %d) | P 是置换矩阵: %s | P = 张量的 (A行⊗B | A列⊗C) 展平: %s' % (O.gf3_rank(X), O.gf3_rank(Y), N, perm, P_is_expected))
    print('  Γ 幂等: %s | rank Γ = %d | rank Π = ρ = %d' % (idem, rkG, rho))
    print('  恒等式失配数: 带转置 A_t B_s C_tᵀ A_s: %d ; 不带转置 A_t B_s C_t A_s: %d  (共 %d 个 3×3 块... 共 %d 对 (t,s))' % (bad_T, bad_noT, n * n * r * r, r * r))
    if rho == 0:
        bad_rank = 0
        for t in range(r):
            M = mul(mul(Rts[t], B[t]), mul(Tmat(C[t]), Ls[t]))     # R_tᵀ B_t C_tᵀ L_t
            bad_rank += sum(1 for i in range(rs[t]) for j in range(rs[t]) if M[i][j] != (1 if i == j else 0))
        print('  Δ = 0: R_tᵀ B_t C_tᵀ L_t = I 的失配数: %d' % bad_rank)
    ok_all = perm and P_is_expected and idem and (bad_T == 0 or bad_noT == 0)
    return ok_all, (bad_T == 0), (bad_noT == 0)


def laderman():
    A = [mat([O.LAD['U'][x][k] for x in range(9)], 3) for k in range(23)]
    B = [mat([O.LAD['V'][x][k] for x in range(9)], 3) for k in range(23)]
    C = [mat([O.LAD['W'][x][k] for x in range(9)], 3) for k in range(23)]
    return A, B, C, 3


def strassen():
    A = [mat([S.ALPHA[k][x] for x in range(4)], 2) for k in range(7)]
    B = [mat([S.BETA[k][x] for x in range(4)], 2) for k in range(7)]
    C = [mat([S.C[k][z] for z in range(4)], 2) for k in range(7)]
    return A, B, C, 2


if __name__ == '__main__':
    # 先确认这两组确实是分解
    badL = O.check_scheme(O.LAD['U'], O.LAD['V'], O.LAD['W'], lambda x: x % 3)[0]
    print('Laderman 23 项在 GF(3) 上逐点核对: 失配 %d / 729' % badL)
    assert badL == 0
    A, B, C, n = laderman()
    okL, okLT, okLn = check_idempotent(A, B, C, n, 'Laderman 23 项, GF(3)')
    A2, B2, C2, n2 = strassen()
    # Strassen 的表对应 T(x,y,z) = tensor(x,y,z); 用库内 oracle 的判据核对
    badS = sum(1 for x in range(4) for y in range(4) for z in range(4)
               if S.decomp_value(S.m22_tables()[0], S.m22_tables()[1], S.m22_tables()[2], x, y, z) != S.tensor(S.POS[x], S.POS[y], S.POS[z]))
    print('Strassen 7 项在 GF(3) 上逐点核对: 失配 %d / 64' % badS)
    assert badS == 0
    okS, okST, okSn = check_idempotent(A2, B2, C2, n2, 'Strassen 7 项, GF(3)')
    # 负对照: 把 Laderman 的一个系数改掉 (不再是分解), 恒等式必须失败
    A1 = [ [row[:] for row in M] for M in A ]
    A1[0][0][0] = (A1[0][0][0] + 1) % 3
    okN, _, _ = check_idempotent(A1, B, C, n, '负对照(改动一个系数)')
    print('--- 结论: Laderman 恒等式成立(带转置/不带转置) = %s/%s ; Strassen = %s/%s ; 负对照必须为 False: %s' % (okLT, okLn, okST, okSn, not okN))
    assert (okLT or okLn) and (okST or okSn) and not okN
    print('idempotent oracle: ALL_PASS')
