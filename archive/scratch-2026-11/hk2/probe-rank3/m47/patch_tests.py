p = '/Users/zesheng/work/discrete-mathematics/engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()

a = 'AGDA_EX = os.path.join(LIN, "TensorRankForcedExactGF3.agda")\n'
assert s.count(a) == 1
s = s.replace(a, a + 'AGDA_LEAF = os.path.join(LIN, "TensorRankLeafGF3.agda")\nAGDA_LV3 = os.path.join(LIN, "TensorRankLeaves3GF3.agda")\n'
                   'AGDA_TREE = os.path.join(LIN, "TensorRankTreeGF3.agda")\nAGDA_LV2 = os.path.join(LIN, "TensorRankLeaves2GF3.agda")\n')

a = "    # ---- 4. 两轨对账: 检查件里的读数用 Python 复算 ---------------------------\n"
assert s.count(a) == 1
tests = '''    # ---- 3b. degenerate 与 backtracking 两类叶子（M45–M48, oracle 辛）-------

    def test_agda_leaf_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_LEAF), AGDA_LEAF)
        text = read(AGDA_LEAF)
        for name in ("ix", "TB-ix", "rank-ix", "rank-coef", "kill", "kill-drop", "rows-bound", "rows-bound-y", "bt₁", "degen",
                     "pick₃", "vec-ext", "all-zero", "tab-eq"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("module FlattenRows", code)
        self.assertIn("bound : ∀ {r} → RankLE (Fin e) (Pos 3) (Out 3) TH r → 9 ≤ r", code)
        # bt₁ 的前提: 每个候选超平面至少 b 项（项数隐式, 直接接 FlattenRows.bound）, 每个非零向量都与某条候选成比例
        self.assertIn("(∀ i {r} → RankLE (Fin e) Y Z (λ j y z → sumFin (λ k → (A i j k) ⊗ (T k y z))) r → b ≤ r) →", code)
        self.assertIn("bt₁ T ω A b orth hyp cov k₀ y₀ z₀ nz (suc r) ρ = s≤s (hyp i ρ′)", code)
        self.assertIn("degen B B′ s eq ρ = rank-coef B′ (rank-cong h (rank-restrict (ix B) s (rank-ix B ρ)))", code)
        # vec₃ 是 import 来的, 不是重复定义
        self.assertNotIn("\\nvec₃ : ", code)
        self.assertIn("open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)", code)
        # 头部如实写着: 一般深度的树在 M47 / M48, 部分	mask 的 287 条还没有引理
        self.assertIn("mask 只取路径一部分的 287 条还没有引理", text)

    def test_agda_leaves3_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_LV3), AGDA_LV3)
        text = read(AGDA_LV3)
        for name in ("B₁₉", "s₁₉", "eq₁₉", "V₁₉-bound′", "B₂₂", "s₂₂", "eq₂₂", "V₂₂-bound′",
                     "B₂₈", "T₂₈", "ω₂₈", "A₂₈", "orth₂₈", "sel₂₈", "Cm₂₈", "TH₂₈", "Hm₂₈", "read₂₈", "cert₂₈", "hyp₂₈", "cov₂₈", "V₂₈-bound",
                     "B₆₃", "T₆₃", "ω₆₃", "A₆₃", "orth₆₃", "cert₆₃", "hyp₆₃", "cov₆₃", "V₆₃-bound"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("V₁₉-bound′ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₁₉) r → 9 ≤ r", code)
        self.assertIn("V₂₂-bound′ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₂₂) r → 9 ≤ r", code)
        self.assertIn("V₁₉-bound′ r ρ = V₅-bound r (degen B₁₉ B₅ s₁₉ eq₁₉ ρ)", code)
        self.assertIn("V₂₂-bound′ r ρ = V₅-bound r (degen B₂₂ B₅ s₂₂ eq₂₂ ρ)", code)
        for n in ("₂₈", "₆₃"):
            self.assertIn("V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → 10 ≤ r" % (n, n), code)
            self.assertIn("  bt₁ T%s ω%s A%s 9 orth%s hyp%s cov%s fzero (fzero , fzero) ((fsuc fzero) , fzero) (λ ()) r (rank-ix B%s ρ)"
                          % (n, n, n, n, n, n, n), code)
            self.assertIn("hyp%s i = FR%s.bound i" % (n, n), code)
        # V₅ 在 V₁₉ / V₂₂ 的基上的坐标: 与 oracle 辛(2) 的读数相同（逐字）
        self.assertIn("s₁₉ fzero = vec₃ T₁ T₂ T₀", code)
        self.assertIn("s₁₉ (fsuc fzero) = vec₃ T₀ T₀ T₁", code)
        self.assertIn("s₂₂ fzero = vec₃ T₀ T₂ T₀", code)
        self.assertIn("s₂₂ (fsuc fzero) = vec₃ T₀ T₀ T₁", code)
        # 每个超平面一张 3×3 证书: 13 × 27 条 refl
        for n in ("₂₈", "₆₃"):
            self.assertEqual(code.count("cert%s " % n), 13 * 27 + 1, n)
        self.assertIn("不是证书的内核化", text)

    def test_agda_tree_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_TREE), AGDA_TREE)
        text = read(AGDA_TREE)
        for name in ("argmax", "BT", "res-eq", "res", "zero-sound", "sound", "nz-or-zero", "bt-sound"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("data BT (N L d : ℕ) (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) :", code)
        # 叶子带深度 < L, 内部节点带 suc j < L: 这两条来自验证端（内部节点深度 < L−1）
        self.assertIn("leaf : ∀ {j e A b} (hb : ℕ) (hj : j < L) (hyp : ∀ {r} → RankLE (Fin e) Y Z (λ c y z → sumFin (λ k → (A c k) ⊗ (T k y z))) r → hb ≤ r) →", code)
        self.assertIn("node : ∀ {j e A b} (hl : suc j < L) →", code)
        # 两个递归: zero-sound 按燃料 f, sound 按项数
        self.assertIn("(toℕ i₀) < b → (f : ℕ) → j + f ≡ L →", code)
        self.assertIn("zero-sound ω Y Z T i₀ (suc j) e′ A′ (suc (toℕ i₀)) (s≤s ≤-refl) f′ hf′ sub (res T A S ρ)", code)
        self.assertIn("killed = kill S w orth (ra ρ t) (μ t) (inv t)", code)
        self.assertIn("  1 ≤ r → L ≤ j + r", code)
        # 头部如实写着: 只覆盖 mask = 整条路径; 52 / 20 / 287 的数字与 oracle 辛(1) 相同
        self.assertIn("[未验证·路线推测", text)
        self.assertIn("339 条 backtracking 里 52 条的全部叶子都是这种", text)
        self.assertIn("其余 287 条有叶子只选路径的一部分", text)

    def test_agda_leaves2_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_LV2), AGDA_LV2)
        text = read(AGDA_LV2)
        for name in ("B₁₁", "T₁₁", "ω₁₁", "vec₂", "cov₁₁", "S₁", "TH₁", "Hm₁", "read₁", "sel₁", "C₀₁", "Cm₁", "cert₁", "hyp₁",
                     "hyp₂", "hyp₃", "S₀", "I₁", "A₁", "A₇", "TL", "tl-eq", "rows₇", "inj₇", "hyp₇", "tree₁₁", "V₁₁-bound"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("V₁₁-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₁) r → 10 ≤ r", code)
        self.assertIn("V₁₁-bound r ρ = bt-sound ω₁₁ (Pos 3) (Out 3) T₁₁ fzero cov₁₁ tree₁₁ r (rank-ix B₁₁ ρ)", code)
        # 树的形状: 根 4 个孩子; 孩子 0 一路七层到叶子; 其余三个是深度 1 的叶子（与证书重放的 4 片叶子相同）
        self.assertIn("tree₁₁ : BT 4 10 2 ω₁₁ (Pos 3) (Out 3) T₁₁ zero 2 (λ c k → δc c k) 4", code)
        self.assertIn("nd₇ : BT 4 10 2 ω₁₁ (Pos 3) (Out 3) T₁₁ 7 1 A₇ 1", code)
        self.assertIn("nd₇ = leaf 3 ", code)
        for q in range(1, 7):
            self.assertIn("nd%s : BT 4 10 2 ω₁₁ (Pos 3) (Out 3) T₁₁ %d 1 A%s 1" % ("₁₂₃₄₅₆"[q - 1], q, "₁₂₃₄₅₆"[q - 1]), code)
            self.assertIn(", nd%s ; (fsuc i″) h → ⊥-elim (no-lt₁ i″ h) })" % "₁₂₃₄₅₆七"[q], code)
        self.assertEqual(code.count("leaf 9 ("), 3)
        # 候选的泛函与四条直线: 与 oracle 辛(4) 的读数逐字相同
        for line in ("ω₁₁ fzero = vec₂ T₂ T₀", "ω₁₁ (fsuc fzero) = vec₂ T₀ T₁", "ω₁₁ (fsuc (fsuc fzero)) = vec₂ T₂ T₁",
                     "ω₁₁ (fsuc (fsuc (fsuc fzero))) = vec₂ T₁ T₁",
                     "S₀ fzero fzero = T₀", "S₀ fzero (fsuc fzero) = T₁",
                     "S₁ fzero fzero = T₁", "S₁ fzero (fsuc fzero) = T₀",
                     "S₂ fzero fzero = T₁", "S₂ fzero (fsuc fzero) = T₁",
                     "S₃ fzero fzero = T₂", "S₃ fzero (fsuc fzero) = T₁"):
            self.assertIn(line, code)
        self.assertEqual(code.count(" = refl"), 3 * (81 + 27) + 9 + 6 + 6 + 7 + 7 + 3 + 2)   # read 81×3, cert 27×3, tl-eq 9, 其余逐条数出
        self.assertIn("[直觉·未验证]", text)

    def test_leaf_shape_stats(self):
        # oracle 辛(1): 数字进 PROVEN 与 Agda 文件头之前先在这里读出来
        M = self.mod
        orbits, archive, base, F = M.load_certificate()
        kinds, dtargets, inherit, depth, full, full_deep, leaves = M.leaf_shape_stats(orbits, archive, base, F)
        self.assertEqual(kinds, (("backtracking", 339), ("degenerate", 380), ("flatten", 15), ("forced", 2)))
        self.assertEqual(dict(dtargets), {("backtracking", 11): 19, ("backtracking", 12): 85, ("backtracking", 13): 152,
                                          ("backtracking", 14): 74, ("backtracking", 15): 4, ("degenerate", 12): 17,
                                          ("degenerate", 13): 19, ("forced", 9): 2, ("forced", 12): 8})
        self.assertEqual(inherit, 380)
        self.assertEqual(depth, ((1, 32), (2, 12), (3, 8), (4, 13), (5, 19), (6, 34), (7, 31), (8, 32), (9, 31),
                                 (10, 46), (11, 50), (12, 27), (13, 4)))
        self.assertEqual((full, full_deep, leaves), (52, 20, 18822872))

    def test_leaf_instances_and_negative_controls(self):
        # oracle 辛(2)–(4): 实例的数值 + 负对照的区分力
        M = self.mod
        orbits, archive, base, F = M.load_certificate()
        d19, d22, dneg = M.check_degenerate_leaves(orbits, F)
        self.assertEqual(d19, (6, 3, [(1, 2, 0), (0, 0, 1)], True, True, 5, "forced", 9, 9))
        self.assertEqual(d22, (6, 3, [(0, 2, 0), (0, 0, 1)], True, True, 5, "forced", 9, 9))
        self.assertEqual(dneg, 2)                                    # V₂₀ 的生成元里 2 个不在轨道 19 的超平面里
        for idx in (28, 63):
            self.assertEqual(M.check_bt_depth1(orbits, archive, base, F, idx),
                             (6, 3, 13, 13, True, 13, True, True, (9,), 10, 10, 13))
        r11 = M.check_bt_orbit11(orbits, archive, base, F)
        self.assertEqual(r11[0], 7)
        self.assertEqual(r11[1], 2)
        self.assertEqual(r11[2], ((2, 0), (0, 1), (2, 1), (1, 1)))
        self.assertEqual(r11[3], ((0, 1), (1, 0), (1, 1), (2, 1)))
        self.assertEqual(r11[4], (1, 3, 3, 3))
        self.assertEqual(r11[5], (3, 9, 9, 9))
        self.assertEqual(r11[6], (((0, 0, 0, 0, 0, 0, 0), 127, 1, "flatten", 3), ((1,), 1, 3, "flatten", 9),
                                  ((2,), 1, 3, "flatten", 9), ((3,), 1, 3, "flatten", 9)))
        self.assertEqual(r11[7], 10)
        self.assertEqual(r11[8], 10)
        self.assertEqual(r11[9], 4)                                  # 负对照: 错读候选时四条直线全不同
        self.assertEqual(r11[10], 9)                                 # 负对照: 链截到深度 6, 6 + 3 = 9 < 10

'''
s = s.replace(a, tests + a)
open(p, 'w', encoding='utf-8').write(s)
compile(s, 'x', 'exec')
print('测试补丁完成', s.count('\n'), '行')
