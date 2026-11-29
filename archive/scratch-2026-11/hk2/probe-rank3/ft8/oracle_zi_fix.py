p = 'engineering/oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
a = s.index("\n\n# ---- 子: d = 3 的回溯轻条目（M49 增补 / M54 / M55）----")
b = s.index("\n\ndef main():\n")
new = r'''

# ---- 子: d = 3 的回溯轻条目（M49 增补 / M54 / M55）----
D3_LIGHT_TREES = (23, 24, 25, 27, 29, 30, 33, 37, 38, 51, 71, 73, 79, 100, 101)
# M41 的 B₅ = span{E₁₂ + 2E₂₁, E₂₂}（按 Agda 的子句逐项求值读出）; 证书规范基是 span{2E₁₂ + E₂₁, E₂₂}。
# 规范基左乘、右乘 X5 = Y5 = diag(1, 2, 1) 就得到 B₅（同一个平面的两组基, 基向量差一个倍数）
LIB5 = (((0, 0, 0), (0, 0, 1), (0, 2, 0)), ((0, 0, 0), (0, 0, 0), (0, 0, 1)))
X5 = ((1, 0, 0), (0, 2, 0), (0, 0, 1))
Y5 = X5


def mul3(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % 3 for j in range(3)] for i in range(3)]


def tr3(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


def mat3(v9):
    """9 元组（3i + j）→ 3×3 表"""
    return [[v9[3 * r + c] for c in range(3)] for r in range(3)]


def vec9(M):
    return tuple(M[r][c] for r in range(3) for c in range(3))


def read_sl(M, y, z):
    """Agda 的读法: SL M (a, b) (k′, k) = [b = k]·M(k′, a)"""
    (a, b), (kp, k) = y, z
    return M[kp][a] if b == k else 0


def tab_alpha(kind, M):
    """9×9 的数值表, 第一指标是原点（3a + b）, 第二指标是像的基元素。
    kind = "αR": y ↦ R·y; "βT": v ↦ Ê_v·L（Agda 里 M54 的两张表）; "αT" / "βL": 第一版的读法（第三因子按 E_k′k 读, 错的）"""
    T = [[0] * 9 for _ in range(9)]
    for i in range(9):
        a, b = divmod(i, 3)
        for ip in range(9):
            r, c = divmod(ip, 3)
            if kind == "αR":
                T[i][ip] = M[r][a] if c == b else 0
            elif kind == "αT":
                T[i][ip] = M[c][a] if r == b else 0
            elif kind == "βT":
                T[i][ip] = M[a][r] if c == b else 0
            else:
                T[i][ip] = M[b][c] if r == a else 0
    return T


def transport_bad(al, be, C, Bm, sw):
    """逐点等式 SL(B′_k) y z = Σ_i α y i ⊗ Σ_j β z j ⊗ SL(C_k) (…) 的不成立点数（sw: 两个变元交叉）"""
    bad = 0
    for kk in range(2):
        for y in range(9):
            for z in range(9):
                rhs = 0
                for i in range(9):
                    if al[y][i] == 0:
                        continue
                    for j in range(9):
                        if be[z][j]:
                            rhs += al[y][i] * be[z][j] * (read_sl(C[kk], divmod(j, 3), divmod(i, 3)) if sw
                                                           else read_sl(C[kk], divmod(i, 3), divmod(j, 3)))
                bad += rhs % 3 != read_sl(Bm[kk], divmod(y, 3), divmod(z, 3))
    return bad


def d3_tree_transport(orbits, archive, base, F, idx):
    """子: 一条 d = 3 回溯条目。重放树, 按叶子子空间把平面叶子分块（每块取第一片叶子的见证）, 核对搬运的数据:
    eqA（坐标）、eqB（L̂·C_k(ᵀ)·R̂ = B′_k）、修正后公式的逐点等式; 并数出第一版公式不成立的点。
    返回 (界, 叶子数, 内部节点数, 直线叶子数, 平面叶子数, 平面块数, 有转置的块数, 落到轨道 5 的块数,
          eqA 失配, eqB 失配, 修正公式不成立的点, 第一版公式被否的块数, 第一版公式不成立的点)"""
    o = [q for q in orbits if q["index"] == idx][0]
    rows = list(o["rows"])
    rows9 = rows9_of(F, rows)
    B = nullspace3(rows9, 9)
    assert len(B) == 3
    minimal = F.build_minimal_fq(rows)
    min9 = rows9_of(F, minimal)
    W = [tuple(ip3(b, m) for b in B) for m in min9]
    index_of = {tuple(q["rows"]): q for q in orbits}
    pr = base.decode_proof(archive[idx])
    leaves = []
    nodes = [0]
    pi = [0]

    def dfs(max_idx, path):
        p = pi[0]
        n = len(path)
        if n == pr["sizes"][p]:
            mask = pr["masks"][p]
            pos = [q for q in range(n) if (mask >> q) & 1]
            assert pos and pos[-1] == n - 1
            ext = rows + [minimal[path[q]] for q in pos]
            tgt = index_of[tuple(F.canonical_from_witness_fq(ext, pr["queries"][p], pr["stores"][p]))]
            hs = nullspace3([list(W[path[q]]) for q in pos], 3)
            assert len(hs) in (1, 2) and 3 - len(hs) == rank3([list(W[path[q]]) for q in pos], 3)
            ns9 = nullspace3(rows9_of(F, ext), 9)
            assert len(ns9) == len(hs)
            leaves.append((tuple(path), tuple(pos), hs, ns9, tuple(rows9_of(F, ext)), tgt["index"], tgt["rank_lower_bound"],
                           pr["queries"][p], pr["stores"][p]))
            pi[0] += 1
            return
        nodes[0] += 1
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(len(minimal) - 1, [])
    assert pi[0] == len(pr["sizes"])
    blocks = {}
    nline = nplane = badA = badB = badNew = nOldBlk = badOld = n5 = 0
    for (path, pos, hs, ns9, ext9, tgt, hb, q_raw, s_raw) in leaves:
        span = [tuple(sum(h[j] * B[j][t] for j in range(3)) % 3 for t in range(9)) for h in hs]
        assert rank3(span, 9) == rank3(span + list(ns9), 9) == len(hs)
        if len(hs) == 1:                                     # 直线叶子: 界 = 3·rk
            nline += 1
            rk = rank3(mat3(span[0]), 3)
            assert 3 * rk == hb, (idx, path, rk, hb)
            continue
        nplane += 1
        key = tuple(rref3(ext9, 9)[0][:rank3(ext9, 9)])
        if key in blocks:
            continue
        q_l, q_t, s_r = q_raw & 0xFFFF, (q_raw >> 16) & 0xFFFF, s_raw
        L = tr3(mat3(rows9_of(F, [F.mdigit(q_l, i, j) for i in range(3) for j in range(3)])))
        R = tr3(mat3(rows9_of(F, [F.mdigit(F.mat_inv_fq(s_r), i, j) for i in range(3) for j in range(3)])))
        Li = tr3(mat3(rows9_of(F, [F.mdigit(F.mat_inv_fq(q_l), i, j) for i in range(3) for j in range(3)])))
        Ri = tr3(mat3(rows9_of(F, [F.mdigit(s_r, i, j) for i in range(3) for j in range(3)])))
        Bp = nullspace3(rows9_of(F, [q for q in orbits if q["index"] == tgt][0]["rows"]), 9)
        assert len(Bp) == 2
        Bm = [mat3(Bp[k]) for k in range(2)]
        C = []
        for kk in range(2):                                  # C_k = L·B′_k·R, 有转置时取转置
            Ck = mul3(mul3(L, Bm[kk]), R)
            C.append(tr3(Ck) if q_t else Ck)
        # eqA: C_k 在 V 的基上的坐标存在且唯一
        for kk in range(2):
            sol = [a for a in itertools.product(range(3), repeat=3)
                   if tuple(sum(a[l] * B[l][t] for l in range(3)) % 3 for t in range(9)) == vec9(C[kk])]
            badA += len(sol) != 1
        # eqB: L̂·C_k(ᵀ)·R̂ = B′_k
        for kk in range(2):
            badB += mul3(mul3(Li, tr3(C[kk]) if q_t else C[kk]), Ri) != Bm[kk]
        # 修正后的公式: α = αR R̂, β = βT L̂（有转置时两个变元交叉）
        badNew += transport_bad(tab_alpha("αR", Ri), tab_alpha("βT", Li), C, Bm, bool(q_t))
        # 第一版公式: βL / αT, 不交叉
        old = transport_bad(*( (tab_alpha("αT", Li), tab_alpha("βL", Ri)) if q_t else (tab_alpha("αR", Ri), tab_alpha("βL", Li))),
                            C, Bm, False)
        nOldBlk += old > 0
        badOld += old
        assert rank3([vec9(c) for c in C] + list(ns9), 9) == 2
        if tgt == 5:                                         # 落到规范基之后再搬一次才得到 M41 的 B₅
            n5 += 1
            for kk in range(2):
                badB += [list(r) for r in mul3(mul3(list(X5), Bm[kk]), list(Y5))] != [list(r) for r in LIB5[kk]]
        blocks[key] = bool(q_t)
    return (o["rank_lower_bound"], len(leaves), nodes[0], nline, nplane, len(blocks), sum(blocks.values()), n5,
            badA, badB, badNew, nOldBlk, badOld)
'''
s = s[:a] + new + s[b:]
a0 = s.index('    d3_want = {23: (10, 13, 4)')
b0 = s.index('    print("Matrix3 subspace oracle: ALL_PASS")')
main_new = r'''    d3_want = {23: (10, 13, 4), 24: (10, 13, 1), 25: (10, 13, 4), 27: (10, 17, 2), 29: (10, 13, 1), 30: (10, 13, 4),
               33: (12, 24, 24), 37: (11, 39, 80), 38: (11, 39, 80), 51: (12, 24, 24), 71: (12, 61, 48), 73: (12, 61, 48),
               79: (13, 24, 16), 100: (13, 13, 1), 101: (13, 13, 1)}
    assert sorted(d3_want) == list(D3_LIGHT_TREES)
    d3_tot = [0] * 7
    d3_bad = [0] * 3
    d3_old = [0, 0]
    for idx in D3_LIGHT_TREES:
        r = d3_tree_transport(orbits, archive, wbase, wF, idx)
        print("子 轨道 %d: 界 %d, 叶子 %d（直线 %d、平面 %d）, 内部节点 %d, 平面块 %d（有转置 %d, 落到轨道 5 的 %d）; "
              "搬运数据失配: eqA %d, eqB %d, 修正公式的逐点等式 %d; 第一版公式: 被否的块 %d, 不成立的点 %d"
              % ((idx,) + r[:3] + r[3:5] + (r[2],) + r[5:]))
        assert (r[0], r[1], r[2]) == d3_want[idx] and r[3] + r[4] == r[1], (idx, r)
        assert r[5] == 13, (idx, r)
        d3_tot = [a + b for a, b in zip(d3_tot, (r[1], r[2], r[3], r[4], r[5], r[6], r[7]))]
        d3_bad = [a + b for a, b in zip(d3_bad, r[8:11])]
        d3_old = [a + b for a, b in zip(d3_old, r[11:13])]
    print("子 合计: 叶子 %d, 内部节点 %d, 直线 %d, 平面 %d, 平面块 %d（有转置 %d, 落到轨道 5 的 %d）; "
          "搬运数据失配合计 (eqA, eqB, 修正公式的逐点等式) = %s; 第一版公式被否的块 %d, 不成立的点 %d"
          % tuple(d3_tot + [tuple(d3_bad)] + d3_old))
    assert d3_tot == [380, 338, 0, 380, 195, 5, 19] and d3_bad == [0, 0, 0], (d3_tot, d3_bad)
    assert d3_old[0] == 5 and d3_old[1] > 0, d3_old
'''
s = s[:a0] + main_new + s[b0:]
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert s2 == s
print('oracle: %d 字符' % len(s2))
