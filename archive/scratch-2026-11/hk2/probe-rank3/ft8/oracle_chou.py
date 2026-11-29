p = 'engineering/oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
n0 = len(s)
new = r'''

# ---- 丑: d = 3 的 degenerate 与 flatten 条目（M56 / M57）----
D3_DEGENERATE = (34, 46, 47, 48, 52, 53, 54, 56, 57, 59, 61, 62, 66, 68, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87,
                 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99)          # 轨道 19、22 已在 M46
D3_FLAT = (18, 21, 26, 42)


def d3_degenerate(orbits, F, idx):
    """丑: 一条 d = 3 的 degenerate 条目（不在 M46 里的 39 条之一）。
    返回 (界, 目标轨道, 目标界, 有转置, 加的约束独立, 搬来的基张成超平面, eqA 失配, eqB 失配)"""
    o = [q for q in orbits if q["index"] == idx][0]
    index_of = {tuple(q["rows"]): q for q in orbits}
    B = nullspace3(rows9_of(F, o["rows"]), 9)
    assert len(B) == 3
    ext = list(o["rows"]) + [o["extra_constraint"]]
    ext9 = rows9_of(F, ext)
    tgt = index_of[tuple(F.canonical_from_witness_fq(ext, o["query_elem"], o["store_elem"]))]
    q_raw, s_raw = o["query_elem"], o["store_elem"]
    q_l, q_t, s_r = q_raw & 0xFFFF, (q_raw >> 16) & 0xFFFF, s_raw
    L = tr3([[F.mdigit(q_l, i, j) for j in range(3)] for i in range(3)])
    R = tr3([[F.mdigit(F.mat_inv_fq(s_r), i, j) for j in range(3)] for i in range(3)])
    Li = tr3([[F.mdigit(F.mat_inv_fq(q_l), i, j) for j in range(3)] for i in range(3)])
    Ri = tr3([[F.mdigit(s_r, i, j) for j in range(3)] for i in range(3)])
    Bm = [mat3(b) for b in nullspace3(rows9_of(F, tgt["rows"]), 9)]
    assert len(Bm) == 2 and 9 - len(tgt["rows"]) == 2
    C = []
    for kk in range(2):
        Ck = mul3(mul3(L, Bm[kk]), R)
        C.append(tr3(Ck) if q_t else Ck)
    ns9 = nullspace3(ext9, 9)
    badA = badB = 0
    for kk in range(2):
        sol = [a for a in itertools.product(range(3), repeat=3)
               if tuple(sum(a[l] * B[l][t] for l in range(3)) % 3 for t in range(9)) == vec9(C[kk])]
        badA += len(sol) != 1
        badB += mul3(mul3(Li, tr3(C[kk]) if q_t else C[kk]), Ri) != Bm[kk]
    return (o["rank_lower_bound"], tgt["index"], tgt["rank_lower_bound"], bool(q_t), rank3(ext9, 9) == 7,
            len(ns9) == 2 and rank3([vec9(c) for c in C] + list(ns9), 9) == 2, badA, badB)
'''
a = s.index("\n\ndef main():\n")
s = s[:a] + new + s[a:]
a = '    assert d3_tot == [380, 338, 0, 380, 195, 5, 8] and d3_bad == [0, 0, 0], (d3_tot, d3_bad)\n    assert d3_old == [104, 4328], d3_old\n'
assert s.count(a) == 1
s = s.replace(a, a + r'''    d3d_tot = [0, 0]
    d3d_tgt = {}
    for idx in D3_DEGENERATE:
        r = d3_degenerate(orbits, wbase, wF, idx)
        assert r[0] == r[2] and r[4] and r[5] and r[6] == 0 and r[7] == 0, (idx, r)
        d3d_tot[0] += 1
        d3d_tot[1] += r[3]
        d3d_tgt[(r[1], r[2])] = d3d_tgt.get((r[1], r[2]), 0) + 1
    print("丑 degenerate: d = 3 的 39 条（另 2 条已在 M46）: 界继承目标 %d 条, 有转置 %d 条; 目标 (轨道, 界) 计数 %s; "
          "eqA / eqB 失配合计 0" % (d3d_tot[0], d3d_tot[1], sorted(d3d_tgt.items())))
    assert d3d_tot == [39, 0] and sorted(d3d_tgt.items()) == [(13, 11, 6), (16, 11, 13), (17, 12, 20)], (d3d_tot, d3d_tgt)
    want_cyc = {18: (3, 9, 3), 21: (3, 9, 6), 26: (3, 9, 6), 42: (3, 9, 9)}
    for idx in D3_FLAT:
        fe = check_flat_entry(orbits, wF, idx)
        print("丑 flatten: 轨道 %d（3 维, 界 %d）: 约束 %d 条, 基矩阵的秩 %s, 三个循环展平秩 %s; 行 %s, 列 %s, G·C = I %s"
              % (idx, fe[3][1], fe[0], fe[2], fe[3], fe[4], fe[5], fe[7]))
        assert fe[1] == 3 and fe[2] == [1, 1, 1] and fe[3] == want_cyc[idx] and fe[7], (idx, fe[:4], fe[7])
        assert fe[4] == list(range(9)) and len(fe[5]) == 9
''')
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert s2 == s
print('oracle: %d → %d 字符' % (n0, len(s2)))
