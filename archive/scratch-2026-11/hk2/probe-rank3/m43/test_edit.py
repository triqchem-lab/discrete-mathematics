#!/usr/bin/env python3
# 给 engineering/tests/test_oracle_matrix_subspace_gf3.py 加 M42 / M43 的测试。读入 → 改 → 写, 每个锚点断言恰一次。
import sys

P = sys.argv[1]
s = open(P, encoding='utf-8').read()
n0 = len(s.encode('utf-8'))


def rep(a, b):
    global s
    assert s.count(a) == 1, (a[:60], s.count(a))
    s = s.replace(a, b)


rep("""             ★★ res-bound₅（余项至少 6 项）/ ★★ V₅-bound（轨道 5 上的张量至少 9 项）
""", """             ★★ res-bound₅（余项至少 6 项）/ ★★ V₅-bound（轨道 5 上的张量至少 9 项）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankForcedGenGF3.agda (M42, 通用骨架)
             r+3 / arith₃ / ★ span-bound / G¹ G² R¹ R² Res / G¹-val G²-val / ★ module Normalize3（normalize）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankForced3bGF3.agda (M43, 立项书 F-T7s 续)
             证书轨道 20（余维 6）上的 forced product, 建在 M42 上: ★ slice₂₀ / g₂₀-w / ★ normalize₂₀ / ★ S₂₀-eval / ★ Wemb /
             ★★ res-bound₂₀（余项至少 9 项）/ ★★ V₂₀-bound（轨道 20 上的张量至少 12 项）
""")
rep("""             ~/work/checks/CheckMatrix3F27.agda、~/work/checks/CheckTensorRankForced3.agda（不在仓库里）
""", """             ~/work/checks/CheckMatrix3F27.agda、~/work/checks/CheckTensorRankForced3.agda、
             ~/work/checks/CheckTensorRankForced3b.agda（不在仓库里）
""")
rep("""     轨道 5 的 forced product: 余项的闭式与直接按定义算出的余项逐点相同, 框架式枚举给 9 = 证书的 claim。
""", """     轨道 5 的 forced product: 余项的闭式与直接按定义算出的余项逐点相同, 框架式枚举给 9 = 证书的 claim;
     轨道 20 的 forced product: 同上, 框架式枚举（3⁹ 组全部）给 12 = 证书的 claim。
""")
rep("""AGDA_FP = os.path.join(LIN, "TensorRankForced3GF3.agda")
""", """AGDA_FP = os.path.join(LIN, "TensorRankForced3GF3.agda")
AGDA_GEN = os.path.join(LIN, "TensorRankForcedGenGF3.agda")
AGDA_FP2 = os.path.join(LIN, "TensorRankForced3bGF3.agda")
""")
rep("""        self.assertEqual(fp.groups(), ("[1, 1, 2, 2, 2, 2, 2, 2]", "[0, 0, 0, 1, 1, 1, 2, 2, 2]", "0", "0", "112", "27", "9", "6", "4", "6"))
""", """        self.assertEqual(fp.groups(), ("[1, 1, 2, 2, 2, 2, 2, 2]", "[0, 0, 0, 1, 1, 1, 2, 2, 2]", "0", "0", "112", "27", "9", "6", "4", "6"))
        fp2 = re.search(r"轨道 20 的 forced product: 非零元的秩分布 (\\[[0-9, ]+\\]); 沿 z 的 9 个切片的秩 (\\[[0-9, ]+\\]); "
                        r"有效未知量 3⁹ 种取值里 y-展平秩低于 9 的个数 (\\d+); 闭式与直接计算在 40 组随机未知量上失配 (\\d+) 处, "
                        r"负对照（E 变号）失配 (\\d+) 处, 负对照（去掉 \\[a = 2\\]）失配 (\\d+) 处; "
                        r"框架式枚举 (\\d+) 组的最小界 (\\d+)（证书 12）, 其中最优展平秩低于 9 的组数 (\\d+); "
                        r"不加强制切片时的最优展平秩 (\\d+); 初等机制在 V₂₀ 上直接给出 (\\d+), E 表值 (\\d+)", out)
        self.assertIsNotNone(fp2)
        self.assertEqual(fp2.groups(), ("[1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]",
                                        "[0, 0, 0, 1, 1, 1, 3, 3, 3]", "0", "0", "225", "450", "19683", "12", "0", "9", "5", "6"))
""")
rep("""        self.assertEqual(M.check_forced_v5(), ([1, 1, 2, 2, 2, 2, 2, 2], [0, 0, 0, 1, 1, 1, 2, 2, 2], 0, 0, 112, 9, 27, 6, 4, 6))
""", """        self.assertEqual(M.check_forced_v5(), ([1, 1, 2, 2, 2, 2, 2, 2], [0, 0, 0, 1, 1, 1, 2, 2, 2], 0, 0, 112, 9, 27, 6, 4, 6))
        self.assertEqual(M.check_forced_v20(), ([1] * 8 + [2] * 18, [0, 0, 0, 1, 1, 1, 3, 3, 3], 0, 0, 225, 450, 12, 19683, 0, 9, 5, 6))
""")
rep("""    # ---- 3. Agda 件 ---------------------------------------------------------
""", """    def test_oracle_catches_wrong_residual_model_v20(self):
        # 轨道 20 的闭式同样不是「怎么写都对」: E 变号、去掉强制项的因子 [a = 2], 都会失配
        M = self.mod
        n_neg = n_noa = 0
        for u, v, w in zip(M.H.sample_mats(10, 3), M.H.sample_mats(10, 5), M.H.sample_mats(10, 9)):
            E = M.E_of20(u, v, w)
            neg = [[(-x) % 3 for x in row] for row in E]
            for x in range(3):
                for a in range(3):
                    for b in range(3):
                        for k in range(3):
                            d = M.residual_direct20(u, v, w, x, (a, b), M.X20(k))
                            n_neg += d != M.residual_closed20(x, a, b, neg)[k]
                            wrong = ((1 if b == k else 0) * M.row20(x, a) - (1 if x == 0 else 0) * E[b][k]) % 3
                            n_noa += d != wrong
        self.assertGreater(n_neg, 0)
        self.assertGreater(n_noa, 0)
        # 单积切片的形状: z = (1, k) 处是 [x = 0]·[a = 2]·[b = k]; 见证点 g₂₀ k (2, k′) = [k = k′]
        for x in range(3):
            for a in range(3):
                for b in range(3):
                    for k in range(3):
                        self.assertEqual(M.t20(x, (a, b), M.Z20(k)), 1 if (x == 0 and a == 2 and b == k) else 0)
        for k in range(3):
            for kp in range(3):
                self.assertEqual(M.g20(k, M.X20(kp)), 1 if k == kp else 0)
        # 「干净」切片只有 2 个: x = 1、2 处余项 = T₂₀ 自己, 作为 z 的函数都是 [k′ = 2][b = k]（同一个函数）
        for b in range(3):
            f1 = [M.t20(1, (2, b), M.H.POS3[z]) for z in range(9)]
            f2 = [M.t20(2, (2, b), M.H.POS3[z]) for z in range(9)]
            self.assertEqual(f1, f2)

    # ---- 3. Agda 件 ---------------------------------------------------------
""")
rep("""    # ---- 4. 两轨对账: 检查件里的读数用 Python 复算 ---------------------------
""", """    def test_agda_forced_gen_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_GEN), AGDA_GEN)
        text = read(AGDA_GEN)
        for name in ("r+3", "arith₃", "span-bound", "G¹", "G²", "R¹", "R²", "Res", "G¹-val", "G²-val"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("module Normalize3", code)
        self.assertIn("arith₃ : ∀ d r → suc d ≤ pred (pred (pred r)) → suc d + 3 ≤ r", code)
        self.assertIn("module Normalize3", code)                      # 通用模块在
        self.assertIn("d ≤ r", code)
        # 余项的通用定义与 slice-normalize 的余项逐字同形
        self.assertIn("R¹ T f g u c y z = (T c y z) ⊕ negate (f c ⊗ (g fzero y ⊗ u z))", code)
        # 头部如实标着没有检验过的范围
        self.assertIn("[未验证·路线推测]", text)

    def test_agda_forced3b_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_FP2), AGDA_FP2)
        text = read(AGDA_FP2)
        for name in ("B₂₀", "T₂₀", "T₂₀-eval", "f₂₀", "row₂₀", "par-B₂₀₁", "par-B₂₀₂", "ζ₂₀", "ω₂₀", "g₂₀", "slice₂₀",
                     "g₂₀-w", "T₁≢T₀", "Res₂₀", "normalize₂₀", "χ₂₀", "E₂₀", "S₂₀-eval", "S₂₀", "res-bound₂₀", "V₂₀-bound"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("V₂₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ r → 12 ≤ r", code)
        self.assertIn("res-bound₂₀ : ∀ r₃ u v w → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (Res₂₀ u v w) r₃ → 9 ≤ r₃", code)
        # 规范化、计数下界、算术都取自 M42（不是又抄了一份）
        self.assertIn("normalize₂₀ r ρ = N₃.normalize r ρ", code)
        self.assertIn("module N₃ = Normalize3", code)
        self.assertIn("arith₃ 8 r (res-bound₂₀", code)
        self.assertNotIn("lin-dim", code)                              # lin-dim 只经 span-bound 进入
        # 头部如实写着边界
        self.assertIn("12 不是这个张量的真实秩的断言 [直觉·未验证]", text)
        self.assertIn("[未验证·路线推测]", text)

    # ---- 4. 两轨对账: 检查件里的读数用 Python 复算 ---------------------------
""")
rep("""        self.assertEqual(M.residual_closed(1, 2, 0, 0, [[1] * 3 for _ in range(3)]), 1)   # x = 1 处不受未知量影响
""", """        self.assertEqual(M.residual_closed(1, 2, 0, 0, [[1] * 3 for _ in range(3)]), 1)   # x = 1 处不受未知量影响
        # 检查件 ~/work/checks/CheckTensorRankForced3b.agda 的读数: T₂₀ (δ₀) (0,0) (2,0) = 2; 初等机制给 5, 强制积给 12
        # （y = (a, b) 的 a 是 A 的列、z = (k′, k) 的 k′ 是 A 的行 —— 我第一次把取 2 的位置写成了 y = (2,0), 程序算出是 0）
        self.assertEqual(M.t20(0, (0, 0), (2, 0)), 2)
        self.assertEqual(M.t20(0, (2, 0), (2, 0)), 0)                     # (行 2, 列 2) 上 B₂₀ 0 为 0
        self.assertEqual(M.t20(0, (2, 0), (1, 0)), 1)                     # E₁₂: 行 1, 列 2
        self.assertEqual(M.t20(0, (2, 1), (1, 0)), 0)                     # [b = k] 把它挡掉
        self.assertEqual(M.V20[0], (0, 0, 0, 0, 0, 1, 2, 0, 0))             # E₁₂ + 2·E₂₀
        # 闭式的逐点读数（程序算出后回填）: E = 0 时 (x, a, b) = (0, 2, 1) 处是 [b = k]·m(2, 0) = 0;
        # E 全 1 时强制项带因子 [a = 2][x = 0] 而**不带** [b = k]: (0, 2, 1) 处三个 k 都是 2; x = 1、2 处不受 E 影响
        Z = [[0] * 3 for _ in range(3)]
        O = [[1] * 3 for _ in range(3)]
        self.assertEqual(M.residual_closed20(0, 2, 1, Z), [0, 0, 0])
        self.assertEqual(M.residual_closed20(0, 2, 1, O), [2, 2, 2])
        self.assertEqual(M.residual_closed20(2, 2, 1, O), [0, 1, 0])
        self.assertEqual(M.residual_closed20(1, 1, 1, O), [0, 1, 0])
""")
with open(P, 'w', encoding='utf-8') as fh:
    fh.write(s)
print('tests: %d → %d 字节' % (n0, len(s.encode('utf-8'))))
