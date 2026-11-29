p = '/Users/zesheng/work/discrete-mathematics/engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
a = 'AGDA_LP = os.path.join(LIN, "TensorRankLeavesPlaneGF3.agda")\n'
assert s.count(a) == 1
s = s.replace(a, a + 'AGDA_SUB = os.path.join(LIN, "TensorRankSubmatrixGF3.agda")\nAGDA_PF = os.path.join(LIN, "TensorRankPlaneFlatGF3.agda")\n')
a = "    def test_bt_plane_trees(self):\n"
assert s.count(a) == 1
new = '''    def test_agda_submatrix_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_SUB), AGDA_SUB)
        text = read(AGDA_SUB)
        self.assertIn("module SubMatrix", strip_comments(text))
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("module SubMatrix (e b : ℕ) (TH : Fin e → Pos 3 → Out 3 → Trit) (Hm : Fin e → Fin 3 → Fin 3 → Trit)", code)
        self.assertIn("(read : ∀ (x : Fin e) (a b k' k : Fin 3) → (TH x (a , b) (k' , k)) ≡ ((δc b k) ⊗ (Hm x k' a)))", code)
        self.assertIn("(cert : ∀ j j' → sumFin (λ q → ((δc (proj₂ (row j)) (proj₂ (proj₂ (col q)))) ⊗", code)
        self.assertIn("bound : ∀ {r} → RankLE (Fin e) (Pos 3) (Out 3) TH r → b ≤ r", code)
        self.assertIn("bound ρ = rows-bound-y TH ρ row inj", code)

    def test_agda_planeflat_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_PF), AGDA_PF)
        text = read(AGDA_PF)
        M = self.mod
        sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")

        def fin(k):
            return "fzero" if k == 0 else "(fsuc " * k + "fzero" + ")" * k

        trit = ("T₀", "T₁", "T₂")
        no_axioms(self, text)
        code = strip_comments(text)
        orbits, archive, base, F = M.load_certificate()
        self.assertEqual(dict(M.FLAT_ENTRIES), {1: 3, 2: 6, 3: 9, 4: 6, 6: 6, 7: 9, 9: 9, 10: 9, 12: 9, 15: 9})
        tot_cert = 0
        for idx, bound in M.FLAT_ENTRIES:
            n = sub(idx)
            fe = M.check_flat_entry(orbits, F, idx)
            self.assertTrue(sig_in(text, "V" + n + "-bound"), "签名缺失: V%s-bound" % n)
            self.assertTrue(sig_in(text, "B" + n), "签名缺失: B%s" % n)
            if fe[1] == 1:
                self.assertIn("V%s-bound : ∀ r → RankLE (Fin 1 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r" % (n, n, bound), code)
                self.assertIn("V%s-bound r ρ =" % n, code)
                self.assertIn("line-bound≡ B%s (λ c k → δc c k) %d refl (rank-cong" % (n, bound), code)
                continue
            self.assertIn("V%s-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r" % (n, n, bound), code)
            self.assertIn("V%s-bound r ρ = SM%s.bound (rank-ix B%s ρ)" % (n, n, n), code)
            self.assertIn("module SM%s = SubMatrix 2 %d (ix B%s) Hm%s read%s row%s col%s C%s cert%s" % (n, bound, n, n, n, n, n, n, n), code)
            # 选中的行、列与右逆: 与 oracle 的贪心选法逐字相同
            for j, y in enumerate(fe[4]):
                self.assertIn("row%s %s = (%s , %s)" % (n, fin(j), fin(y // 3), fin(y % 3)), code)
            for q, (x, kp, k) in enumerate(fe[5]):
                self.assertIn("col%s %s = (%s , %s , %s)" % (n, fin(q), fin(x), fin(kp), fin(k)), code)
            for q in range(bound):
                for jp in range(bound):
                    self.assertIn("C%s %s %s = %s" % (n, fin(q), fin(jp), trit[fe[6][q][jp]]), code)
            self.assertEqual(len(re.findall(r"^cert%s [^:]" % n, code, re.M)), bound * bound)
            tot_cert += bound * bound
        self.assertEqual(tot_cert, 477)
        self.assertEqual(len(re.findall(r"^V[₀-₉]+-bound r ρ =\\n", code)), 0)      # 无子句的等式都写成多行
        self.assertIn("证书里 1 ≤ d ≤ 2 的 17 条全部有了内核下界", text)

    def test_flat_entries(self):
        # oracle 癸: 十条 flatten 条目的数值与负对照
        M = self.mod
        orbits, archive, base, F = M.load_certificate()
        self.assertEqual(dict(M.FLAT_ENTRIES), {1: 3, 2: 6, 3: 9, 4: 6, 6: 6, 7: 9, 9: 9, 10: 9, 12: 9, 15: 9})
        want_cyc = {1: (1, 3, 3), 2: (1, 6, 6), 3: (1, 9, 9), 4: (2, 6, 3), 6: (2, 6, 6), 7: (2, 9, 6),
                    9: (2, 9, 6), 10: (2, 9, 9), 12: (2, 9, 9), 15: (2, 9, 9)}
        want_rk = {1: [1], 2: [2], 3: [3], 4: [1, 1], 6: [1, 1], 7: [2, 1], 9: [2, 2], 10: [2, 2], 12: [2, 1], 15: [2, 2]}
        neg = [0, 0]
        for idx, bound in M.FLAT_ENTRIES:
            fe = M.check_flat_entry(orbits, F, idx)
            self.assertEqual((fe[1], fe[3], fe[2]), (len(fe[2]), want_cyc[idx], want_rk[idx]))
            self.assertEqual(fe[3][1], bound)
            self.assertEqual(max(fe[3]), bound)
            if fe[1] == 2:
                self.assertTrue(fe[7])
                self.assertEqual(len(fe[4]), bound)
                self.assertEqual(len(fe[5]), bound)
                neg[0] += fe[8][0] < bound
                neg[1] += fe[8][1] < bound
        self.assertEqual(neg, [2, 7])

'''
s = s.replace(a, new + a)
open(p, 'w', encoding='utf-8').write(s)
compile(s, 'x', 'exec')
print('测试补丁完成', s.count('\n'), '行')
