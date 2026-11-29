p = 'engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
n0 = len(s)
def rep(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a[:70])
    s = s.replace(a, b)
rep('AGDA_PF = os.path.join(LIN, "TensorRankPlaneFlatGF3.agda")\n',
    'AGDA_PF = os.path.join(LIN, "TensorRankPlaneFlatGF3.agda")\nAGDA_TP = os.path.join(LIN, "TensorRankTransportGF3.agda")\nAGDA_L3T = os.path.join(LIN, "TensorRankLeaves3TreeGF3.agda")\n')
rep("""  · 检查件 : ~/work/checks/CheckMatrix3Subspace.agda、~/work/checks/CheckMatrix3SliceRank.agda、""",
    """  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankTransportGF3.agda（M54, 立项书 F-T8b）
             pos₉ / unpos₉ / αR / βT / ★ SL-·ʳ / ★ SL-·ˡ / ★ SL-ᵀ / ★ push₂ / push₃ / ★★ transport /
             ★★ transport-mat / ★★ transport-matᵀ（闭项矩阵等式 B′_k = Li·C_k·Ri ⟹ 分解的搬运）/ ★ leaf-coef
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3TreeGF3.agda（M55; 实例, 生成器）
             证书 d = 3 的 15 条轻 backtracking 条目（轨道 23 / 24 / 25 / 27 / 29 / 30 / 33 / 37 / 38 / 51 / 71 / 73 / 79 / 100 / 101,
             界 10 / 10 / 10 / 10 / 10 / 10 / 12 / 11 / 11 / 12 / 12 / 12 / 13 / 13 / 13）: ★★ V₂₃-bound … V₁₀₁-bound;
             M49 的增补（tab₁ / tab₂ / tab₃ 与单射引理、kids / kids-tab / upto）
  · 检查件 : ~/work/checks/CheckTensorRankTransport.agda（M49 增补 / M54 / M55）、
             ~/work/checks/CheckMatrix3Subspace.agda、~/work/checks/CheckMatrix3SliceRank.agda、""")
rep("""     两片叶子的精确秩: 显式分解（12 项 / 9 项）在全部点上逐点正确、无冗余项, 与内核的下界相合。""",
    """     两片叶子的精确秩: 显式分解（12 项 / 9 项）在全部点上逐点正确、无冗余项, 与内核的下界相合。
     d = 3 的回溯轻条目: 每块的两条矩阵等式与修正后公式的逐点等式在数值上成立; 第一版公式在 104 个块上不成立
     （检查件 chk-pt-L / chk-pt-new / chk-pt-old / chk-old-no 由内核归约给出同一点的三个读数 0 / 0 / 1）。""")
rep("""                     "nz-or-zero", "bt-refute-body", "bt-refute", "bt-sound"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("pad : ∀ {X : Set}""", """                     "nz-or-zero", "bt-refute-body", "bt-refute", "bt-sound",
                     "tab₁", "tab₁-inj", "tab₂", "tab₂-inj", "tab₃", "tab₃-inj", "emb", "emb-≡", "kids", "kids-tab", "upto"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("kids : ∀ n (P : Fin (suc n) → Set) → Set", code)
        self.assertIn("kids (suc n) P = P (fromℕ (suc n)) × kids n (λ q → P (inject₁ q))", code)
        self.assertIn("kids-tab : ∀ n (P : Fin (suc n) → Set) → kids n P → ∀ q → P q", code)
        self.assertIn("tab₂-inj : ∀ {n} (p q : Fin n) → p ≢ q → ∀ a b → (tab₂ p q a) ≡ (tab₂ p q b) → a ≡ b", code)
        self.assertIn("pad : ∀ {X : Set}""")
rep("""        # 头部如实写着: 把叶子子空间搬到轨道代表上的搬运引理不在本件
        self.assertIn("[未验证·路线推测]", text)
""", """        # 头部如实写着: 把叶子子空间搬到轨道代表上的搬运定理在 M54
        self.assertIn("搬运定理在 M54（transport-mat / transport-matᵀ）", text)
""")
rep("""    def test_flat_entries(self):
        # oracle 癸: 十条 flatten 条目的数值与负对照
""", r'''    def test_agda_transport_file_and_signatures(self):
        # M54: 三条恒等式、两条搬运定理、leaf-coef; 头部记着第一版的教训
        self.assertTrue(os.path.exists(AGDA_TP), AGDA_TP)
        text = read(AGDA_TP)
        for name in ("pos₉", "unpos₉", "unpos-combine", "αR", "βT", "rank-coef-gen", "to-basis", "pull₂", "pull₃", "push₂", "push₃",
                     "swap-yz", "transport", "mm₃", "tr₃", "pin-⊗ʳ", "pin-⊗ˡ", "G-eqʳ", "G-eqˡ", "SL-·ʳ", "SL-·ˡ", "SL-ᵀ", "·-ᵀ",
                     "transport-mat", "transport-matᵀ", "leaf-coef"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        for name in ("αT", "βL", "γL", "transport-swap"):
            self.assertFalse(sig_in(text, name), "第一版的（或弃用的）定义还在: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("SL-·ʳ : ∀ M R (y : Pos 3) (z : Out 3) → (SL (mm₃ M R) y z) ≡ sumFin (λ i → (αR R (pos₉ y) i) ⊗ (SL M (unpos₉ i) z))", code)
        self.assertIn("SL-·ˡ : ∀ X M (y : Pos 3) (z : Out 3) → (SL (mm₃ X M) y z) ≡ sumFin (λ j → (βT X (pos₉ z) j) ⊗ (SL M y (unpos₉ j)))", code)
        self.assertIn("SL-ᵀ : ∀ M (y : Pos 3) (z : Out 3) → (SL (tr₃ M) y z) ≡ (SL M z y)", code)
        self.assertIn("mm₃ X Y i j = sumFin (λ k → (X i k) ⊗ (Y k j))", code)
        self.assertIn("(tr₃ M) i j = M j i", code)
        self.assertIn("βT L j j′ = (δc (proj₂ (unpos₉ j)) (proj₂ (unpos₉ j′))) ⊗ (L (proj₁ (unpos₉ j)) (proj₁ (unpos₉ j′)))", code)
        self.assertIn("transport-mat : ∀ {e r} (C : Fin e → Mat₃) (Li Ri : Mat₃) (B′ : Fin e → Mat₃) →", code)
        self.assertIn("(∀ k i j → (mm₃ (mm₃ Li (C k)) Ri) i j ≡ (B′ k i j)) →", code)
        self.assertIn("transport-matᵀ : ∀ {e r} (C : Fin e → Mat₃) (Li Ri : Mat₃) (B′ : Fin e → Mat₃) →", code)
        self.assertIn("(∀ k i j → (mm₃ (mm₃ Li (tr₃ (C k))) Ri) i j ≡ (B′ k i j)) →", code)
        # 两条定理都经一般的 transport 证出, 不靠闭项
        self.assertIn("transport (λ k y z → SL (C k) y z) (αR Ri) (βT Li) B′", code)
        self.assertIn("transport S (αR Ri) (αR (tr₃ Li)) B′", code)
        self.assertIn("旧公式只在 8,185 片上成立", text)                 # 头部记着第一版的教训（数值见下）

    def test_agda_leaves3tree_file_and_signatures(self):
        # M55: d = 3 的 15 条轻条目; 轨道 28 / 63 已在 M46, 这里不得重做
        self.assertTrue(os.path.exists(AGDA_L3T), AGDA_L3T)
        text = read(AGDA_L3T)
        M = self.mod
        sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
        no_axioms(self, text)
        code = strip_comments(text)
        want = {23: 10, 24: 10, 25: 10, 27: 10, 29: 10, 30: 10, 33: 12, 37: 11, 38: 11, 51: 12, 71: 12, 73: 12, 79: 13, 100: 13, 101: 13}
        self.assertEqual(dict(zip(M.D3_LIGHT_TREES, [want[i] for i in M.D3_LIGHT_TREES])), want)
        for idx, bound in want.items():
            n = str(idx).translate(sub)
            self.assertTrue(sig_in(text, "V" + n + "-bound"), "签名缺失: V%s-bound" % n)
            self.assertTrue(sig_in(text, "B" + n), "签名缺失: B%s" % n)
            self.assertTrue(sig_in(text, "tree" + n), "签名缺失: tree%s" % n)
            self.assertIn("V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r" % (n, n, bound), code)
            self.assertIn("tree%s : BT 13 %d 3 ω%s (Pos 3) (Out 3) T%s zero ε 13" % (n, bound, n, n), code)
            self.assertIn("bt-sound ω%s (Pos 3) (Out 3) T%s fzero cov%s tree%s r (rank-ix B%s ρ)" % (n, n, n, n, n), code)
            # 每条恰 13 个平面块, 每块两条 18 项的闭项矩阵等式, 经搬运定理接到规范平面
            self.assertEqual(len(re.findall(r"^eqB%sₚ[0-9]+ fzero fzero fzero = refl" % n, code, re.M)), 13)
            self.assertEqual(len(re.findall(r"^eqA%sₚ[0-9]+ fzero fzero fzero = refl" % n, code, re.M)), 13)
            self.assertEqual(len(re.findall(r"^hyp%sₚ[0-9]+ \{r\} ρ = V[₀-₉]+-bound r \(transport-mat" % n, code, re.M)), 13)
        for n in ("28", "63"):
            self.assertFalse(sig_in(text, "V" + n + "-bound"), "轨道 %s 已在 M46, 不得重做" % n)
        # 节点只写真实的孩子; mask 用通用引理
        self.assertEqual(len(re.findall(r"^\s*\(leaf ", code, re.M)), 0)
        self.assertGreater(code.count("upto (s≤s"), 300)
        self.assertGreater(code.count("(tab₃ "), 40)
        self.assertGreater(code.count("(tab₂ "), 80)
        # 轨道 5: 规范基 Bc₅ 经 X₅、Y₅ 得到 M41 的 B₅
        self.assertIn("eqBc₅ : ∀ k i j → (mm₃ (mm₃ X₅ (Bc₅ k)) Y₅) i j ≡ (B₅ k i j)", code)
        self.assertEqual(code.count("(transport-mat Bc₅ X₅ Y₅ B₅ eqBc₅ (to-basis Bc₅ "), 8)
        self.assertIn("轨道 28、63 已在 M46", text)
        self.assertIn("其余 21 条未做", text)

    def test_d3_light_trees(self):
        # oracle 子: 15 条轻条目的重放、分块、搬运数据; 与 Agda 件的块数一致
        M = self.mod
        orbits, archive, base, F = M.load_certificate()
        want = {23: (10, 13, 4), 24: (10, 13, 1), 25: (10, 13, 4), 27: (10, 17, 2), 29: (10, 13, 1), 30: (10, 13, 4),
                33: (12, 24, 24), 37: (11, 39, 80), 38: (11, 39, 80), 51: (12, 24, 24), 71: (12, 61, 48), 73: (12, 61, 48),
                79: (13, 24, 16), 100: (13, 13, 1), 101: (13, 13, 1)}
        tot = [0] * 7
        bad = [0] * 3
        old = [0, 0]
        for idx in M.D3_LIGHT_TREES:
            r = M.d3_tree_transport(orbits, archive, base, F, idx)
            self.assertEqual(r[:3], want[idx])
            self.assertEqual(r[3] + r[4], r[1])
            self.assertEqual(r[5], 13)                                  # 每条恰 13 个平面块 = V 的 13 个超平面
            self.assertEqual(r[8:11], (0, 0, 0), idx)                    # eqA、eqB、修正公式的逐点等式
            self.assertEqual(len(r[13]), 13)
            tot = [a + b for a, b in zip(tot, (r[1], r[2], r[3], r[4], r[5], r[6], r[7]))]
            bad = [a + b for a, b in zip(bad, r[8:11])]
            old = [a + b for a, b in zip(old, r[11:13])]
        self.assertEqual(tot, [380, 338, 0, 380, 195, 5, 8])
        self.assertEqual(old, [104, 4328])

    def test_oracle_catches_wrong_transport(self):
        # oracle 子的区分力: 第一版公式（第三因子按 E_k′k 读）在有转置的块与 104 个无转置的块上不成立; 交叉读法用错也不成立
        M = self.mod
        orbits, archive, base, F = M.load_certificate()
        r23 = M.d3_tree_transport(orbits, archive, base, F, 23)
        # 块 0: 有转置, 目标轨道 4
        tgt, qt, C, Bm, Li, Ri, old = r23[13][0]
        self.assertEqual((tgt, qt, old), (4, True, 32))
        self.assertEqual(M.transport_bad(M.tab_alpha("αR", Ri), M.tab_alpha("βT", Li), C, Bm, True), 0)
        self.assertGreater(M.transport_bad(M.tab_alpha("αR", Ri), M.tab_alpha("βT", Li), C, Bm, False), 0)    # 忘了交叉
        self.assertEqual(M.transport_bad(M.tab_alpha("αT", Li), M.tab_alpha("βL", Ri), C, Bm, False), 32)      # 第一版
        # 块 4: 无转置, 目标轨道 7; 检查件里的读数在这一点上
        tgt, qt, C, Bm, Li, Ri, old = r23[13][4]
        self.assertEqual((tgt, qt, old), (7, False, 18))
        self.assertEqual(M.transport_bad(M.tab_alpha("αR", Ri), M.tab_alpha("βT", Li), C, Bm, False), 0)
        self.assertEqual(M.transport_bad(M.tab_alpha("αR", Ri), M.tab_alpha("βL", Li), C, Bm, False), 18)
        y, z = 0, 3                                                     # y = (0, 0), z = (1, 0)
        new = sum(M.tab_alpha("αR", Ri)[y][i] * M.tab_alpha("βT", Li)[z][j] * M.read_sl(C[0], divmod(i, 3), divmod(j, 3))
                  for i in range(9) for j in range(9)) % 3
        oldv = sum(M.tab_alpha("αR", Ri)[y][i] * M.tab_alpha("βL", Li)[z][j] * M.read_sl(C[0], divmod(i, 3), divmod(j, 3))
                   for i in range(9) for j in range(9)) % 3
        self.assertEqual((M.read_sl(Bm[0], (0, 0), (1, 0)), new, oldv), (0, 0, 1))                    # 检查件 chk-pt-L / new / old
        # 基读错也不成立: 把 B₅ 当成证书规范基（我第一次就是这样写的, 内核在 eqA 处报 T₁ ≠ T₂）
        r24 = M.d3_tree_transport(orbits, archive, base, F, 24)
        tgt, qt, C, Bm, Li, Ri, old = r24[13][0]
        self.assertEqual((tgt, qt), (5, False))
        for kk in range(2):
            self.assertEqual(M.mul3(M.mul3([list(r) for r in M.X5], Bm[kk]), [list(r) for r in M.Y5]), [list(r) for r in M.LIB5[kk]])
            self.assertNotEqual(Bm[kk], [list(r) for r in M.LIB5[kk]])                            # 规范基 ≠ M41 的基
            self.assertEqual(M.vec9(Bm[kk]), (0, 0, 0, 0, 0, 2, 0, 1, 0) if kk == 0 else (0, 0, 0, 0, 0, 0, 0, 0, 1))
        self.assertEqual(M.vec9([list(r) for r in M.LIB5[0]]), (0, 0, 0, 0, 0, 1, 0, 2, 0))

    def test_flat_entries(self):
        # oracle 癸: 十条 flatten 条目的数值与负对照
''')
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert s2 == s
print('测试文件: %d → %d 字符' % (n0, len(s2)))
