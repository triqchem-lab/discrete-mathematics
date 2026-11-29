#!/usr/bin/env python3
# 搬运公式的第五版（按库里 SL 的约定重推）: Φ_M((a,b),(k′,k)) = [b = k]·M(k′,a) = tr(M·E_ab·E_kk′)。
#   第二因子点 (a,b) ↔ E_ab; 第三因子点 (k′,k) ↔ E_kk′（行 = 第二个分量）。
#   无转置: C = L·N·R,  Φ_C(u,v) = Φ_N(w, v′), Ê(w) = R·Ê(u), Ê(v′) = Ê(v)·L
#            ⟹ Φ_N(y,z) = Φ_C(αR(R⁻¹)·y, βT(L⁻¹)·z)
#   有转置: C = (L·N·R)ᵀ, Φ_C(u,v) = Φ_N(w, v′), Ê(w) = R·Ê(v)ᵀ, Ê(v′) = Ê(u)ᵀ·L
#            ⟹ Φ_N(y,z) = Φ_C(γL(L⁻¹)·z, αR(R⁻¹)·y)   （源张量对换 y、z）
# 其中 L = q_lᵀ, R = s_r⁻ᵀ, L⁻¹ = q_l⁻ᵀ, R⁻¹ = s_rᵀ。
# 用法: conv5.py <仓库根>
import sys, os
from collections import Counter
root = sys.argv[1]
sys.path.insert(0, '/tmp/hk2/probe-rank3/m45')
sys.path.insert(0, os.path.join(root, 'engineering'))
import lin3
import wang_cert_check as base
import wang_cert_check_fq as F
F.P = 3
CERT = os.path.join(root, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt')
orbits = base.parse_certificate(CERT)['orbits']
archive = base.load_btp(CERT[:-7] + '.btp')
for o in orbits:
    o['r'] = list(F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9))
    o['r9'] = [tuple(F.digit(v, k) for k in range(9)) for v in o['r']]
    if o['rank_lower_bound'] is None:
        o['rank_lower_bound'] = 0
INDEX_OF = {tuple(o['r']): o for o in orbits}

def md(m): return [[F.mdigit(m, i, j) for j in range(3)] for i in range(3)]
def mul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(3)) % 3 for j in range(3)] for i in range(3)]
def tr(A): return [[A[j][i] for j in range(3)] for i in range(3)]
def sl(M, y, z):
    (a, b), (k1, k) = y, z
    return M[k1][a] if b == k else 0

def tab(kind, M):
    T = [[0] * 9 for _ in range(9)]
    for i in range(9):
        a, b = divmod(i, 3)
        for ip_ in range(9):
            r, c = divmod(ip_, 3)
            if kind == 'αR':   T[i][ip_] = M[r][a] if c == b else 0        # 右乘: E_ab ↦ R·E_ab
            elif kind == 'αT': T[i][ip_] = M[c][a] if r == b else 0        # 右乘再转置
            elif kind == 'βL': T[i][ip_] = M[b][c] if r == a else 0        # 左乘: E_ab ↦ E_ab·M … (第一分量保持)
            elif kind == 'βT': T[i][ip_] = M[a][r] if c == b else 0        # Ê(v)·M: 第二分量保持
            elif kind == 'γL': T[i][ip_] = M[a][r] if b == c else 0        # Ê(u)ᵀ·M: 第一分量经 M, 第二分量保持
    return T

stat = Counter(); bad = {}
tot = 0
for o in orbits:
    if 9 - len(o['r']) != 3 or o['kind'] != 'backtracking':
        continue
    rows = list(o['r'])
    minimal = F.build_minimal_fq(rows)
    pr = base.decode_proof(archive[o['index']])
    pi = [0]
    def dfs(max_idx, path):
        global tot
        p = pi[0]
        if len(path) == pr['sizes'][p]:
            mask = pr['masks'][p]
            ext = rows + [minimal[path[q]] for q in range(len(path)) if (mask >> q) & 1]
            q_raw, s_raw = pr['queries'][p], pr['stores'][p]
            q_l, q_t, s_r = q_raw & 0xFFFF, (q_raw >> 16) & 0xFFFF, s_raw
            tgt = INDEX_OF[tuple(F.canonical_from_witness_fq(ext, q_raw, s_raw))]
            W = lin3.nullspace([tuple(F.digit(v, k) for k in range(9)) for v in ext], 9)
            if len(W) == 2:
                tot += 1
                Bp = lin3.nullspace(tgt['r9'], 9)
                Bm = [[[Bp[kk][3 * r + c] for c in range(3)] for r in range(3)] for kk in range(2)]
                L = tr(md(q_l)); Rt = tr(md(F.mat_inv_fq(s_r)))
                Linv = tr(md(F.mat_inv_fq(q_l))); Rinv = tr(md(s_r))
                C = []
                for kk in range(2):
                    Ck = mul(mul(L, Bm[kk]), Rt)
                    C.append(tr(Ck) if q_t else Ck)
                found = []
                for (ka, Ma) in [('αR', Rinv), ('αR', Linv), ('αT', Linv), ('αT', Rinv)]:
                    for (kb, Mb) in [('βL', Linv), ('βL', Rinv), ('βT', Linv), ('βT', Rinv), ('γL', Linv), ('γL', Rinv)]:
                        for sw in (False, True):
                            al, be = tab(ka, Ma), tab(kb, Mb)
                            ok = True
                            for kk in range(2):
                                for y in range(9):
                                    for z in range(9):
                                        rhs = 0
                                        for i in range(9):
                                            if al[y][i] == 0: continue
                                            for j in range(9):
                                                if be[z][j]:
                                                    rhs += al[y][i] * be[z][j] * (sl(C[kk], divmod(j, 3), divmod(i, 3)) if sw else sl(C[kk], divmod(i, 3), divmod(j, 3)))
                                        if rhs % 3 != sl(Bm[kk], divmod(y, 3), divmod(z, 3)):
                                            ok = False; break
                                    if not ok: break
                                if not ok: break
                            if ok:
                                found.append((ka, 'Rinv' if Ma is Rinv else 'Linv', kb, 'Rinv' if Mb is Rinv else 'Linv', sw))
                key = (q_t, tuple(found))
                stat[key] += 1
                if len(found) != 1:
                    bad.setdefault(key, (o['index'], path, tgt['index']))
            pi[0] += 1
            return
        for i in range(max_idx + 1):
            path.append(i); dfs(i, path); path.pop()
    dfs(12, [])
print('平面叶子', tot)
for k, v in sorted(stat.items(), key=str):
    print(k, v, bad.get(k))
