#!/usr/bin/env python3
# 给 engineering/tests/test_oracle_matrix_subspace_gf3.py 加 M44 的测试。读入 → 改 → 写, 每个锚点恰一次。
import sys

P = sys.argv[1]
s = open(P, encoding='utf-8').read()
n0 = len(s.encode('utf-8'))


def rep(a, b):
    global s
    assert s.count(a) == 1, (a[:60], s.count(a))
    s = s.replace(a, b)


rep("""             ★★ res-bound₂₀（余项至少 9 项）/ ★★ V₂₀-bound（轨道 20 上的张量至少 12 项）
""", """             ★★ res-bound₂₀（余项至少 9 项）/ ★★ V₂₀-bound（轨道 20 上的张量至少 12 项）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankForcedExactGF3.agda (M44, 两片叶子的精确秩)
             ★ module DiagBlock（dec）/ ★ pieces₂₀ / dec₂₀（12 项分解）/ ★★ T₂₀-min（T₂₀ 的秩恰为 12）
             ★ pieces₅ / dec₅（9 项分解）/ ★★ T₅-min（T₅ 的秩恰为 9）
""")
rep("""             ~/work/checks/CheckTensorRankForced3b.agda（不在仓库里）
""", """             ~/work/checks/CheckTensorRankForced3b.agda、~/work/checks/CheckTensorRankForcedExact.agda（不在仓库里）
""")
rep("""     轨道 20 的 forced product: 同上, 框架式枚举（3⁹ 组全部）给 12 = 证书的 claim。
""", """     轨道 20 的 forced product: 同上, 框架式枚举（3⁹ 组全部）给 12 = 证书的 claim;
     两片叶子的精确秩: 显式分解（12 项 / 9 项）在全部点上逐点正确、无冗余项, 与内核的下界相合。
""")
rep("""AGDA_FP2 = os.path.join(LIN, "TensorRankForced3bGF3.agda")
""", """AGDA_FP2 = os.path.join(LIN, "TensorRankForced3bGF3.agda")
AGDA_EX = os.path.join(LIN, "TensorRankForcedExactGF3.agda")
""")
rep("""        self.assertEqual(M.check_forced_v20(), ([1] * 8 + [2] * 18, [0, 0, 0, 1, 1, 1, 3, 3, 3], 0, 0, 225, 450, 12, 19683, 0, 9, 5, 6))
""", """        self.assertEqual(M.check_forced_v20(), ([1] * 8 + [2] * 18, [0, 0, 0, 1, 1, 1, 3, 3, 3], 0, 0, 225, 450, 12, 19683, 0, 9, 5, 6))
        self.assertEqual(M.check_exact(M.t20, M.V20, M.PIECES20), (12, 0, 0, True))
        self.assertEqual(M.check_exact(M.t5, M.V5, M.PIECES5), (9, 0, 0, True))
""")
rep("""        self.assertEqual(fp2.groups(), ("[1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]",
                                        "[0, 0, 0, 1, 1, 1, 3, 3, 3]", "0", "0", "225", "450", "19683", "12", "0", "9", "5", "6"))
""", """        self.assertEqual(fp2.groups(), ("[1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]",
                                        "[0, 0, 0, 1, 1, 1, 3, 3, 3]", "0", "0", "225", "450", "19683", "12", "0", "9", "5", "6"))
        ex = re.search(r"T₂₀ 的显式分解 (\\d+) 项, 逐点失配 (\\d+), 抽掉某一项仍能拼出的项数 (\\d+), 秩 1 块张成 V₂₀ 的基矩阵 (\\w+); "
                       r"T₅ 的显式分解 (\\d+) 项, 逐点失配 (\\d+), 抽掉某一项仍能拼出的项数 (\\d+), 秩 1 块张成 V₅ 的基矩阵 (\\w+)", out)
        self.assertIsNotNone(ex)
        self.assertEqual(ex.groups(), ("12", "0", "0", "True", "9", "0", "0", "True"))
""")
rep("""    # ---- 3. Agda 件 ---------------------------------------------------------
""", """    def test_oracle_catches_wrong_pieces(self):
        # 显式分解的表不是「怎么写都对」: 行、列写反（我第一次手抄的错法）, 或多塞一个零块, 都会被抓到
        M = self.mod
        swapped = tuple((s, v, u, t) for (s, u, v, t) in M.PIECES20)
        n, bad, dead, ok = M.check_exact(M.t20, M.V20, swapped)
        self.assertGreater(bad, 0)
        self.assertFalse(ok)
        padded = M.PIECES20 + ((0, 0, 0, 0),)
        n, bad, dead, ok = M.check_exact(M.t20, M.V20, padded)
        self.assertEqual((n, bad, dead), (15, 0, 3))             # 零块给出 3 个凑数的项: 抽掉它们仍能拼出
        # 块数 3 个不够: 去掉任何一块都拼不出
        for i in range(4):
            n, bad, dead, ok = M.check_exact(M.t20, M.V20, M.PIECES20[:i] + M.PIECES20[i + 1:])
            self.assertGreater(bad, 0)

    # ---- 3. Agda 件 ---------------------------------------------------------
""")
rep("""    # ---- 4. 两轨对账: 检查件里的读数用 Python 复算 ---------------------------
""", """    def test_agda_exact_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_EX), AGDA_EX)
        text = read(AGDA_EX)
        for name in ("bas₂₀", "sgn₂₀", "rw₂₀", "cl₂₀", "pieces₂₀", "dec₂₀", "T₂₀-min",
                     "bas₅", "sgn₅", "rw₅", "cl₅", "pieces₅", "dec₅", "T₅-min"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("module DiagBlock", code)
        self.assertIn("dec : RankLE (Fin n → Trit) (Pos 3) (Out 3) (TB B) (P * 3)", code)
        self.assertIn("dec₂₀ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ 12", code)
        self.assertIn("dec₅ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ 9", code)
        # 精确性 = 分解 + 下界: 两个分量都指名引自 M43 / M41
        self.assertIn("T₂₀-min = 12 , (dec₂₀ , V₂₀-bound)", code)
        self.assertIn("T₅-min = 9 , (dec₅ , V₅-bound)", code)
        # 头部如实写着没有检验过的范围
        self.assertIn("[未验证·路线推测]", text)
        self.assertIn("[直觉·未验证]", text)

    # ---- 4. 两轨对账: 检查件里的读数用 Python 复算 ---------------------------
""")
rep("""        self.assertEqual(M.residual_closed20(1, 1, 1, O), [0, 1, 0])
""", """        self.assertEqual(M.residual_closed20(1, 1, 1, O), [0, 1, 0])
        # 检查件 ~/work/checks/CheckTensorRankForcedExact.agda 的读数: 第 0 项 (块 0, 列 0) 的三个因子
        terms = M.terms_from_pieces(M.PIECES20, 3)
        self.assertEqual(terms[0], ((1, 0, 0), M.H.eye(2, 0), M.H.eye(1, 0)))      # c₀ ⊗ [a = 2][b = 0] ⊗ [k′ = 1][k = 0]
        self.assertEqual(terms[3], ((2, 0, 0), M.H.eye(0, 0), M.H.eye(2, 0)))      # 2c₀ ⊗ [a = 0][b = 0] ⊗ [k′ = 2][k = 0]
        self.assertEqual(M.terms_from_pieces(M.PIECES5, 2)[0], ((1, 0), M.H.eye(2, 0), M.H.eye(1, 0)))
        self.assertEqual([sum(a) for a, _, _ in terms], [1, 2, 1, 1] * 3)
""")
with open(P, 'w', encoding='utf-8') as fh:
    fh.write(s)
print('tests: %d → %d 字节' % (n0, len(s.encode('utf-8'))))
