p = '/Users/zesheng/work/discrete-mathematics/engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()

a = ('AGDA_TREE = os.path.join(LIN, "TensorRankTreeGF3.agda")\nAGDA_LV2 = os.path.join(LIN, "TensorRankLeaves2GF3.agda")\n')
assert s.count(a) == 1
s = s.replace(a, ('AGDA_BT = os.path.join(LIN, "TensorRankBacktrackGF3.agda")\nAGDA_LINE = os.path.join(LIN, "TensorRankLineGF3.agda")\n'
                  'AGDA_LP = os.path.join(LIN, "TensorRankLeavesPlaneGF3.agda")\n'))

a = '        # 头部如实写着: 一般深度的树在 M47 / M48, 部分\tmask 的 287 条还没有引理\n        self.assertIn("mask 只取路径一部分的 287 条还没有引理", text)\n'
if s.count(a) != 1:
    a = None
    for line in s.split('\n'):
        if 'mask 只取路径一部分的 287 条还没有引理' in line and 'assertIn' in line:
            a = line + '\n'
    assert a is not None
    s = s.replace(a, '        # 头部如实写着: 一般深度的回溯树在 M49, 实例在 M51\n        self.assertIn("一般深度的回溯树在 M49", text)\n')
else:
    s = s.replace(a, '        # 头部如实写着: 一般深度的回溯树在 M49, 实例在 M51\n        self.assertIn("一般深度的回溯树在 M49", text)\n')

i = s.index("    def test_agda_tree_file_and_signatures(self):\n")
k = s.index("    def test_leaf_shape_stats(self):\n")
new = '''    def test_agda_backtrack_file_and_signatures(self):
        # M47 / M48 已退役（M47 只做 mask = 整条路径的树, 是 M49 的特例）; 这里逐字核对 M49
        self.assertFalse(os.path.exists(os.path.join(LIN, "TensorRankTreeGF3.agda")))
        self.assertFalse(os.path.exists(os.path.join(LIN, "TensorRankLeaves2GF3.agda")))
        self.assertTrue(os.path.exists(AGDA_BT), AGDA_BT)
        text = read(AGDA_BT)
        for name in ("sumFin-cut", "pad-inject+", "pad-raise", "rank-pad′", "no-suc≡0", "fin0-elim", "unskip", "unskip-skip",
                     "skip≢", "skip-inj", "inj-≤", "drops", "path-nth", "argmax-ℕ", "suc≤-absurd", "idx-absurd",
                     "nz-or-zero", "bt-refute-body", "bt-refute", "bt-sound"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("pad : ∀ {X : Set} (r D : ℕ) → (Fin r → X → Trit) → Fin (r + D) → X → Trit", code)
        self.assertIn("rank-pad : ∀ {X Y Z : Set} (T : X → Y → Z → Trit) {r D : ℕ} (ρ : RankLE X Y Z T r) → RankLE X Y Z T (r + D)", code)
        self.assertIn("data BPath (N : ℕ) : ℕ → Set where", code)
        # path-nth 从最新的一格数起（实例里 mask 的值是证书位置倒过来的）
        self.assertIn("path-nth (p ▷ i) fzero = i", code)
        self.assertIn("path-nth (p ▷ i) (fsuc q) = path-nth p q", code)
        # 叶子: mask 选出的格子互不相同, A 是叶子子空间在根坐标下的基, 与 mask 各格的候选正交; 内部节点深度 < L
        self.assertIn("data BT (N L d : ℕ) (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) :", code)
        self.assertIn("leaf : ∀ {j p b} (e m : ℕ) (A : Fin e → Fin d → Trit) (M : Fin m → Fin (suc j)) →", code)
        self.assertIn("(∀ c q → sumFin (λ k → (A c k) ⊗ (ω (path-nth p (M q)) k)) ≡ T₀) →", code)
        self.assertIn("L ≤ m + hb → BT N L d ω Y Z T (suc j) p b", code)
        self.assertIn("node : ∀ {j p b} (hl : suc j < L) →", code)
        # 走树: 在没挑走的项里取类最大的, 沿它的类往下走; 叶子处把分解限制到叶子的子空间, 同时丢弃 mask 的 m 项
        self.assertIn("pick′ = argmax-ℕ (λ t → toℕ (cl (unp t)))", code)
        self.assertIn("ρA = rank-restrict T A ρ′", code)
        self.assertIn("rest = drops _ m ρA pick pick-inj pick-zero", code)
        self.assertIn("bt-sound {N} {L} {d} ω Y Z T n₁ cov tree r ρ with L ≤? r", code)
        self.assertIn("bt-refute-body ω Y Z T fzero cov tree (rank-pad′ T (≤-pred hr) ρ)", code)
        # 头部如实写着: 把叶子子空间搬到轨道代表上的搬运引理不在本件
        self.assertIn("[未验证·路线推测]", text)

    def test_agda_line_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_LINE), AGDA_LINE)
        text = read(AGDA_LINE)
        for name in ("line-bound", "line-bound≡"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("line-bound B A ρ = SL-sum-rank {A = par B (A fzero)} {m = r} (record", code)
        self.assertIn("(3 * (rk (rankF (par B (A fzero))))) ≤ r", code)
        self.assertIn("line-bound≡ {d} B A {r} ρ = …", code) if False else None
        self.assertIn("line-bound≡ B A q h ρ = ≤-trans (≤-reflexive h) (line-bound B A ρ)", code)

    def test_agda_plane_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_LP), AGDA_LP)
        text = read(AGDA_LP)
        M = self.mod
        sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")

        def fin(k):
            return "fzero" if k == 0 else "(fsuc " * k + "fzero" + ")" * k

        trit = ("T₀", "T₁", "T₂")
        no_axioms(self, text)
        code = strip_comments(text)
        orbits, archive, base, F = M.load_certificate()
        want = {8: (8, 15, 16), 11: (10, 4, 7), 13: (11, 15, 40), 14: (10, 7, 16), 16: (11, 15, 40), 17: (12, 40, 81)}
        tot_pop = 0
        for idx, (b, nl, nn) in want.items():
            n = str(idx).translate(sub)
            for name in ("B" + n, "T" + n, "ω" + n, "cov" + n, "tree" + n, "V" + n + "-bound"):
                self.assertTrue(sig_in(text, name), "签名缺失: " + name)
            self.assertIn("V%s-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r" % (n, n, b), code)
            self.assertIn("V%s-bound r ρ = bt-sound ω%s (Pos 3) (Out 3) T%s fzero cov%s tree%s r (rank-ix B%s ρ)" % (n, n, n, n, n, n), code)
            self.assertIn("tree%s : BT 4 %d 2 ω%s (Pos 3) (Out 3) T%s zero ε 4" % (n, b, n, n), code)
            tr = M.replay_tree_full(orbits, archive, base, F, idx)
            # 候选泛函逐字相同
            for k in range(4):
                self.assertIn("ω%s %s = vec₂ %s %s" % (n, fin(k), trit[tr[3][k][0]], trit[tr[3][k][1]]), code)
            # 每片叶子: A、hyp、闭项 orth 的子句数 = popcount
            pops = []
            for lf, (path, pos, kpos, h, brk, tgt, hb) in enumerate(tr[7]):
                self.assertIn("A%sₗ%d fzero %s = %s" % (n, lf, "fzero", trit[h[0]]), code)
                self.assertIn("A%sₗ%d fzero (fsuc fzero) = %s" % (n, lf, trit[h[1]]), code)
                self.assertIn("hyp%sₗ%d = line-bound≡ B%s A%sₗ%d %d refl" % (n, lf, n, n, lf, hb), code)
                self.assertIn("M%sₗ%d : Fin %d → Fin %d" % (n, lf, len(pos), len(path)), code)
                # 内核里 mask 的值是证书位置倒过来的
                for q in range(len(pos)):
                    self.assertIn("M%sₗ%d %s = %s" % (n, lf, fin(q), fin(len(path) - 1 - pos[q])), code)
                pops.append(len(pos))
            self.assertEqual(len(re.findall(r"^orth%sₗ[0-9]+ fzero [^=]*= refl$" % n, code, re.M)), sum(pops))
            self.assertEqual(len(re.findall(r"^M%sₗ[0-9]+-inj [^=]*=" % n, code, re.M)), sum(x * x for x in pops))
            tot_pop += sum(pops)
        self.assertEqual(len(re.findall(r"^hyp[₀-₉]+ₗ[0-9]+ = line-bound≡ B", code, re.M)), 96)
        self.assertEqual(tot_pop, 290)
        # 头部如实写着: 只是 6 条条目, 界是下界
        self.assertIn("其中 5 条的树有叶子只选路径的一部分", text)

    def test_bt_plane_trees(self):
        # oracle 壬: 六棵树的重放、mask 的方向、负对照的区分力
        M = self.mod
        orbits, archive, base, F = M.load_certificate()
        #          界   叶子 节点  部分mask叶子  方向读错  候选错读
        want = {8: (8, 15, 16, 11, 11, 15), 11: (10, 4, 7, 0, 0, 4), 13: (11, 15, 40, 11, 11, 15),
                14: (10, 7, 16, 3, 3, 7), 16: (11, 15, 40, 11, 11, 15), 17: (12, 40, 81, 36, 36, 39)}
        tot = [0, 0, 0]
        for idx, (b, nl, nn, part, n1, n2) in want.items():
            tr = M.replay_tree_full(orbits, archive, base, F, idx)
            self.assertEqual((tr[0], tr[4], tr[5], tr[6]), (b, nl, nn, part))
            self.assertEqual(M.check_bt_tree_negatives(orbits, archive, base, F, idx), (n1, n2))
            for (path, pos, kpos, h, brk, tgt, hb) in tr[7]:
                self.assertEqual(pos[-1], len(path) - 1)                      # mask 含最新一格
                self.assertEqual(kpos, tuple(len(path) - 1 - q for q in pos))  # 内核的值是倒过来的
                self.assertEqual(brk, hb)                                      # 界 = 3·rk
            tot[0] += nl; tot[1] += nn; tot[2] += part
        self.assertEqual(tot, [96, 200, 72])
        # 轨道 11 的那棵与 check_bt_orbit11 的叶子逐条相同
        tr11 = M.replay_tree_full(orbits, archive, base, F, 11)
        r11 = M.check_bt_orbit11(orbits, archive, base, F)
        self.assertEqual([(p, m, t, hb) for (p, m, _, _, hb, t, _) in tr11[7]] if False else
                         [(p, sum(1 << q for q in pos), t, hb) for (p, pos, _, _, _, t, hb) in tr11[7]],
                         [(p, m, t, hb) for (p, m, t, _, hb) in r11[6]])

'''
s = s[:i] + new + s[k:]
open(p, 'w', encoding='utf-8').write(s)
compile(s, 'x', 'exec')
print('测试补丁完成', s.count('\n'), '行')
