p = 'engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
n0 = len(s)
def rep(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a[:70])
    s = s.replace(a, b)
rep('AGDA_L3T = os.path.join(LIN, "TensorRankLeaves3TreeGF3.agda")\n',
    'AGDA_L3T = os.path.join(LIN, "TensorRankLeaves3TreeGF3.agda")\nAGDA_L3D = os.path.join(LIN, "TensorRankLeaves3DegenerateGF3.agda")\nAGDA_L3F = os.path.join(LIN, "TensorRankLeaves3FlatGF3.agda")\n')
rep("""             ★★ transport-mat / ★★ transport-matᵀ（闭项矩阵等式 B′_k = Li·C_k·Ri ⟹ 分解的搬运）/ ★ leaf-coef
""", """             ★★ transport-mat / ★★ transport-matᵀ（闭项矩阵等式 B′_k = Li·C_k·Ri ⟹ 分解的搬运）/ ★ leaf-coef /
             ★ restrict-basis（V 上的分解限制到 A 给出的子空间; leaf-coef 的反向）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3DegenerateGF3.agda（M56; 实例, 生成器）
             证书 d = 3 的 39 条 degenerate 条目（另 2 条轨道 19 / 22 在 M46）: 目标轨道 13 / 16 / 17, 界 11 / 11 / 12: ★★ V-bound
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3FlatGF3.agda（M57; 实例, 生成器）
             证书 d = 3 的 4 条 flatten 条目（轨道 18 / 21 / 26 / 42 ≥ 9, SubMatrix e = 3）: ★★ V-bound
""")
rep("""  · 检查件 : ~/work/checks/CheckTensorRankTransport.agda（M49 增补 / M54 / M55）、""",
    """  · 检查件 : ~/work/checks/CheckTensorRankTransport.agda（M49 增补 / M54 / M55）、
             ~/work/checks/CheckTensorRankLeaves3Rest.agda（M56 / M57）、""")
rep("""     （检查件 chk-pt-L / chk-pt-new / chk-pt-old / chk-old-no 由内核归约给出同一点的三个读数 0 / 0 / 1）。""",
    """     （检查件 chk-pt-L / chk-pt-new / chk-pt-old / chk-old-no 由内核归约给出同一点的三个读数 0 / 0 / 1）;
     d = 3 的 39 条 degenerate: 加的约束独立、搬来的基张成超平面、两条矩阵等式成立; d = 3 的 4 条 flatten: 沿 y 的展平秩 = 9 = 界, 子矩阵可逆。""")
rep('"transport-mat", "transport-matᵀ", "leaf-coef"):\n            self.assertTrue(sig_in(text, name), "签名缺失: " + name)\n        for name in ("αT", "βL", "γL", "transport-swap"):',
    '"transport-mat", "transport-matᵀ", "leaf-coef", "restrict-basis"):\n            self.assertTrue(sig_in(text, name), "签名缺失: " + name)\n        for name in ("αT", "βL", "γL", "transport-swap"):')
rep("""    def test_flat_entries(self):
        # oracle 癸: 十条 flatten 条目的数值与负对照
""", r'''    def test_agda_leaves3degenerate_file_and_signatures(self):
        # M56: d = 3 的 39 条 degenerate 条目; 轨道 19 / 22 已在 M46, 这里不得重做
        self.assertTrue(os.path.exists(AGDA_L3D), AGDA_L3D)
        text = read(AGDA_L3D)
        M = self.mod
        sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
        no_axioms(self, text)
        code = strip_comments(text)
        orbits, archive, base, F = M.load_certificate()
        self.assertEqual(len(M.D3_DEGENERATE), 39)
        self.assertNotIn(19, M.D3_DEGENERATE)
        self.assertNotIn(22, M.D3_DEGENERATE)
        for idx in M.D3_DEGENERATE:
            n = str(idx).translate(sub)
            r = M.d3_degenerate(orbits, F, idx)
            t = str(r[1]).translate(sub)
            self.assertEqual(r[0], r[2])
            self.assertTrue(sig_in(text, "V" + n + "-bound"), "签名缺失: V%s-bound" % n)
            self.assertTrue(sig_in(text, "B" + n), "签名缺失: B%s" % n)
            self.assertIn("V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r" % (n, n, r[0]), code)
            self.assertIn("V%s-bound r ρ = V%s-bound r (transport-mat C%s L̂%s R̂%s B%s eqB%s (restrict-basis B%s A%s C%s eqA%s ρ)))"
                          % (n, t, n, n, n, t, n, n, n, n, n), code)
            self.assertEqual(len(re.findall(r"^eqB%s [^:]" % n, code, re.M)), 18)
            self.assertEqual(len(re.findall(r"^eqA%s [^:]" % n, code, re.M)), 18)
            self.assertIn("C%s k = (mm₃ L%s (mm₃ (B%s k) R%s))" % (n, n, t, n), code)
        for n in ("₁₉", "₂₂"):
            self.assertFalse(sig_in(text, "V" + n + "-bound"), "轨道 %s 已在 M46, 不得重做" % n)
        self.assertIn("轨道 19、22 已在 M46", text)

    def test_agda_leaves3flat_file_and_signatures(self):
        # M57: d = 3 的 4 条 flatten 条目, SubMatrix e = 3; 行、列、右逆与 oracle 的贪心选法逐字相同
        self.assertTrue(os.path.exists(AGDA_L3F), AGDA_L3F)
        text = read(AGDA_L3F)
        M = self.mod
        sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")

        def fin(k):
            return "fzero" if k == 0 else "(fsuc " * k + "fzero" + ")" * k

        trit = ("T₀", "T₁", "T₂")
        no_axioms(self, text)
        code = strip_comments(text)
        orbits, archive, base, F = M.load_certificate()
        self.assertEqual(M.D3_FLAT, (18, 21, 26, 42))
        for idx in M.D3_FLAT:
            n = str(idx).translate(sub)
            fe = M.check_flat_entry(orbits, F, idx)
            self.assertEqual((fe[1], fe[3], fe[2]), (3, fe[3], [1, 1, 1]))
            self.assertEqual(fe[3][1], 9)
            self.assertTrue(fe[7])
            self.assertTrue(sig_in(text, "V" + n + "-bound"), "签名缺失: V%s-bound" % n)
            self.assertIn("V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → 9 ≤ r" % (n, n), code)
            self.assertIn("module SM%s = SubMatrix 3 9 (ix B%s) Hm%s read%s row%s col%s C%s cert%s" % ((n,) * 8), code)
            self.assertIn("V%s-bound r ρ = SM%s.bound (rank-ix B%s ρ)" % (n, n, n), code)
            for j, y in enumerate(fe[4]):
                self.assertIn("row%s %s = (%s , %s)" % (n, fin(j), fin(y // 3), fin(y % 3)), code)
            for q, (x, kp, k) in enumerate(fe[5]):
                self.assertIn("col%s %s = (%s , %s , %s)" % (n, fin(q), fin(x), fin(kp), fin(k)), code)
            for q in range(9):
                for jp in range(9):
                    self.assertIn("C%s %s %s = %s" % (n, fin(q), fin(jp), trit[fe[6][q][jp]]), code)
            self.assertEqual(len(re.findall(r"^cert%s [^:]" % n, code, re.M)), 81)

    def test_d3_degenerate_and_flat(self):
        # oracle 丑: 39 条 degenerate 的搬运数据与 4 条 flatten 的子矩阵证书
        M = self.mod
        orbits, archive, base, F = M.load_certificate()
        tgt = {}
        for idx in M.D3_DEGENERATE:
            r = M.d3_degenerate(orbits, F, idx)
            self.assertEqual(r[0], r[2])
            self.assertTrue(r[4] and r[5])
            self.assertEqual(r[6:], (0, 0))
            tgt[(r[1], r[2])] = tgt.get((r[1], r[2]), 0) + 1
        self.assertEqual(sorted(tgt.items()), [((13, 11), 6), ((16, 11), 13), ((17, 12), 20)])
        # 两条已在 M46 的: 目标是轨道 5, 界 9
        for idx in (19, 22):
            r = M.d3_degenerate(orbits, F, idx)
            self.assertEqual(r[:5], (9, 5, 9, False, True))
            self.assertTrue(r[5])
            self.assertEqual(r[6:], (0, 0))
        want_cyc = {18: (3, 9, 3), 21: (3, 9, 6), 26: (3, 9, 6), 42: (3, 9, 9)}
        for idx in M.D3_FLAT:
            fe = M.check_flat_entry(orbits, F, idx)
            self.assertEqual((fe[1], fe[2], fe[3]), (3, [1, 1, 1], want_cyc[idx]))
            self.assertTrue(fe[7])
            self.assertEqual(fe[4], list(range(9)))
            self.assertEqual(len(fe[5]), 9)
            # 负对照: 列改取字典序前 9 列（全在 x = 0 里）时子矩阵降秩
            Fm = M.flat_y([b for b in M.nullspace3(M.rows9_of(F, [q for q in orbits if q["index"] == idx][0]["rows"]), 9)])
            cols_all = [(x, kp, k) for x in range(3) for kp in range(3) for k in range(3)]
            self.assertLess(M.rank3(M.submatrix(Fm, list(range(9)), cols_all[:9]), 9), 9)

    def test_flat_entries(self):
        # oracle 癸: 十条 flatten 条目的数值与负对照
''')
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert s2 == s
print('测试文件: %d → %d 字符' % (n0, len(s2)))
