#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""M29 oracle 的回归测试（unittest, 零外部依赖）

对应:
  · oracle : engineering/oracle_matrix_rank3_gf3.py
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/Matrix3DetGF3.agda (M29, 立项书 F-T5 第一步)
             ★ det₃-sum₂（两个秩一矩阵之和的行列式为零, 12 个变量, 整条交给 TritSolver）
             ★ det₃≠0→¬sum₂ / minor₂≠0→¬rank₁（「拼不出」的形式）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/Matrix3SumOfGF3.agda (M30 第一块, F-T5c 的机制核对)
             ★ sumOf-++（拼接）、★ det-sumOf≤2 / minor-sumOf≤1（M29 的推论换成 SumOf 的形状）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/Matrix3CrossGF3.agda (M30 第二块, F-T5b 的第一小步)
             ★ cross-det-r-c（九个位置的带符号行列式恒等式, 标记块）、★★ cross-det-0
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/Matrix3Factor2GF3.agda (M31, F-T5b ②)
             ★ factor₂（2×2 奇异矩阵 ⟹ 秩一）、★ factor₁（主元非零 + 交叉子式全零 ⟹ SumOf 1 A）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/Matrix3Factor23GF3.agda (M32, F-T5b ③)
             ★ factor₂₃（主元非零 + det A = 0 ⟹ SumOf 2 A; 消元块 = a⁻¹·交叉子式, 用 cross-det-0 与 factor₂）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/Matrix3RankGF3.agda (M33, F-T5b ④)
             ★★ rankF : ∀ A → RankF A（rk / upper / lower; 秩 = 能拼成的最少片数）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/Matrix3SigmaRankGF3.agda (M34, F-T5c)
             ★★ Σ-rank（首因子由 N 个片拼成 ⟹ Σ 秩 ≤ N）、★★ laderman-Σrk（= 31）、★ laderman-30→⊥
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/Matrix3PiecesOfGF3.agda (M35, F-T5c 余下一步)
             ★ pieces-cons / piecesOf（每项的 SumOf 拼回 Pieces）、★★★ Σ-rank-budget（真实分解 Σ 秩 ≥ 27）、★ laderman-Σrk-between

本测试不重证任何定理（裁决在 Agda 内核）; 它守住四件事:
  1. oracle 全部通过, 且**非空转**（枚举总数、负对照的反例数 > 0）;
  2. oracle 有区分力: 行列式少一项、子式写错号、把「两片」换成「三片」都必须被抓到;
  3. Agda 件在盘上、主签名原样在、零 postulate、零 REWRITE 规则、零洞;
     求解器块与 oracle 生成的一致（改一个字符就不一致）;
  4. 两轨的数字一致: 分布 (1, 338, 8112, 11232); 像的大小 8451 / 339; Laderman 的 17 / 4 / 2 = 31;
  5. 5b 预核对（Agda 侧未做）: 闭式秩分解在全枚举上片数 = 秩、逐项重建;
     行列式恒等式 μ₀₀μ₁₁ − μ₀₁μ₁₀ = (−1)^{r+c}·a·det A 带符号成立、去掉符号就不成立。
"""

import importlib.util
import io
import os
import re
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
ORACLE = os.path.join(ROOT, "engineering", "oracle_matrix_rank3_gf3.py")
LIN = os.path.join(ROOT, "src", "Sovereign", "Algebra", "LinearAlgebra")
AGDA_DET = os.path.join(LIN, "Matrix3DetGF3.agda")
AGDA_SUM = os.path.join(LIN, "Matrix3SumOfGF3.agda")
AGDA_CROSS = os.path.join(LIN, "Matrix3CrossGF3.agda")
AGDA_F2 = os.path.join(LIN, "Matrix3Factor2GF3.agda")
AGDA_F23 = os.path.join(LIN, "Matrix3Factor23GF3.agda")
AGDA_RANK = os.path.join(LIN, "Matrix3RankGF3.agda")
AGDA_SIG = os.path.join(LIN, "Matrix3SigmaRankGF3.agda")
AGDA_POF = os.path.join(LIN, "Matrix3PiecesOfGF3.agda")


def load_oracle():
    spec = importlib.util.spec_from_file_location("oracle_matrix_rank3_gf3", ORACLE)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def read(path):
    with open(path, encoding="utf-8") as fh:
        return fh.read()


def strip_comments(text):
    return "\n".join(line.split("--")[0] for line in text.split("\n"))


def sig_in(text, name):
    """顶层签名 `name … :` 原样在（不看注释）"""
    return re.search(r"^(record\s+)?%s(?![A-Za-z0-9₀-₉′ʳˡᵀ₁₂₃])[^:=]*:" % re.escape(name),
                     strip_comments(text), re.M) is not None


class Matrix3DetOracle(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.mod = load_oracle()

    # ---- 1. 全部通过 + 非空转 ------------------------------------------------

    def test_main_all_pass(self):
        buf = io.StringIO()
        argv = sys.argv
        sys.argv = ["oracle_matrix_rank3_gf3.py"]
        try:
            with redirect_stdout(buf):
                rc = self.mod.main()
        finally:
            sys.argv = argv
        out = buf.getvalue()
        self.assertEqual(rc, 0)
        self.assertIn("Matrix3 det/minor oracle: ALL_PASS", out)
        self.assertRegex(out, r"全部 19683 个 3×3 矩阵, 失配 0 个; 分布 \(1, 338, 8112, 11232\), 闭式 \(1, 338, 8112, 11232\)")
        self.assertRegex(out, r"531441 组 \(u₀, v₀, u₁, v₁\) 里行列式非零的 0 个; 像的大小 8451 = 行列式为 0 的矩阵数 8451")
        # 负对照的反例数必须 > 0
        three = re.search(r"再加一片 e₃ ⊗ e₃ 后行列式非零的 (\d+) 组", out)
        sampled = re.search(r"抽样 (\d+) 对奇异矩阵, 和的行列式非零的 (\d+) 对", out)
        self.assertGreater(int(three.group(1)), 0)
        self.assertGreater(int(sampled.group(1)), 0)
        self.assertGreater(int(sampled.group(2)), 0)
        self.assertRegex(out, r"729 组 \(u, v\) 里 有非零子式的 0 个; 像的大小 339 = 零矩阵 \+ 338 个秩一矩阵（其中 u ≠ 0 且 v ≠ 0 的 676 组）")
        self.assertRegex(out, r"秩 2 的 8112 个矩阵都有非零子式（8112 个）; RREF 秩 3 的 11232 个矩阵行列式都非零")
        self.assertRegex(out, r"1 / 2 / 3 各 17 / 4 / 2 项, Σ = 31; 与 M28 逐项片块数逐项相同")
        self.assertRegex(out, r"求解器块对账\(Matrix3DetGF3\.agda\): \d+ 行逐字一致")
        self.assertRegex(out, r"5b 行列式恒等式块对账\(Matrix3CrossGF3\.agda\): \d+ 行逐字一致")
        # 5b 预核对（Agda 侧未做）: 闭式秩分解、带符号的行列式恒等式
        self.assertRegex(out, r"5b 预核对 闭式秩分解: 全部 19683 个矩阵, 片数 ≠ RREF 秩 0 个, 重建失配 0 个, "
                               r"交叉子式判据失配 0 个; 秩 2 的 8112 个矩阵里消元块 B' 行列式非零的 0 个")
        cross = re.search(r"5b 预核对 行列式恒等式 [^:]*: 177147 个 \(矩阵, 位置\) 里带符号失配 0 个; "
                          r"去掉符号后失配 (\d+) 个; 前提 a·det A ≠ 0 的 (\d+) 个", out)
        self.assertIsNotNone(cross)
        self.assertGreater(int(cross.group(1)), 0)      # 符号 (−1)^{r+c} 少不得
        self.assertGreater(int(cross.group(2)), 0)      # 前提非空转

    def test_rank_levels_exact(self):
        bad, dist, expect, singular = self.mod.check_rank_levels()
        self.assertEqual((bad, dist, expect, len(singular)), (0, [1, 338, 8112, 11232], [1, 338, 8112, 11232], 8451))

    def test_det_sum2_values(self):
        # (两片违例, 总组数, 像的大小, 负对照: 再加一片后行列式非零的组数)
        self.assertEqual(self.mod.check_det_sum2(), (0, 531441, 8451, 186624))

    def test_minor_values(self):
        self.assertEqual(self.mod.check_minor_rank1(), (0, 729, 339, 676))
        self.assertEqual(self.mod.check_rank23_have_minors(), (8112, 8112, 11232))

    def test_laderman_levels(self):
        lv, per = self.mod.check_laderman_levels()
        self.assertEqual(lv, per)
        self.assertEqual(per, [1, 1, 1, 1, 3, 1, 2, 1, 1, 1, 1, 2, 1, 1, 3, 2, 2, 1, 1, 1, 1, 1, 1])

    def test_det_and_count_formula_by_hand(self):
        """行列式、子式、闭式计数各手算两个对照"""
        m = self.mod
        A = [[1, 2, 0], [0, 1, 1], [1, 0, 2]]
        self.assertEqual(m.det3(A), 1)                                   # 1·1·2 + 2·1·1 = 4 ≡ 1
        self.assertEqual(m.det3([[1, 2, 0], [2, 1, 0], [0, 0, 1]]), 0)   # 前两行成比例
        self.assertEqual(m.minor2(A, 0, 2, 1, 2), 1)                     # 2·2 − 0·0 = 4 ≡ 1
        self.assertEqual(m.minor2(A, 0, 1, 0, 2), 1)                     # 1·1 − 0·0 = 1
        self.assertEqual([m.rank_count_formula(2, 2, 2, r) for r in range(3)], [1, 9, 6])   # F₂ 上 2×2
        self.assertEqual(m.rank_count_formula(3, 1, 3, 1), 26)           # 非零 1×3 向量

    # ---- 1b. 5b 预核对（闭式秩分解 / 行列式恒等式; Agda 侧未做）------------------

    def test_closed_form_values(self):
        # (矩阵数, 片数 ≠ 秩, 重建失配, 交叉子式判据失配, 秩 2 的个数, 其中消元块行列式非零的个数)
        self.assertEqual(self.mod.check_closed_form(), (19683, 0, 0, 0, 8112, 0))

    def test_cross_det_values(self):
        signed, unsigned, prem = self.mod.check_cross_det()
        self.assertEqual(signed, 0)
        self.assertGreater(unsigned, 0)
        self.assertGreater(prem, 0)

    def test_factor3_by_hand(self):
        """闭式分解在三个具体矩阵上的读法: 零矩阵 0 片、秩一 1 片、秩二 2 片、单位阵 3 片"""
        m = self.mod
        Z = [[0] * 3 for _ in range(3)]
        I3 = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
        R1 = m.rank1((1, 1, 1), (1, 2, 0))
        R2 = [[1, 0, 0], [0, 1, 0], [1, 1, 0]]
        self.assertEqual(m.factor3(Z), [])
        self.assertEqual(len(m.factor3(I3)), 3)
        self.assertEqual(len(m.factor3(R1)), 1)
        self.assertEqual(len(m.factor3(R2)), 2)
        for A in (I3, R1, R2):
            S = [[sum(u[i] * v[j] for (u, v) in m.factor3(A)) % 3 for j in range(3)] for i in range(3)]
            self.assertEqual(S, A)

    def test_oracle_catches_broken_factor2(self):
        """2×2 奇异分解写错（右向量不除以 x）: 闭式分解的重建必须失配"""
        m = self.mod
        good = m.factor2
        m.factor2 = lambda x, y, z, w: ([x, z], [1, y])     # 第二项应为 y·x⁻¹
        try:
            self.assertGreater(m.check_closed_form()[2], 0)
        finally:
            m.factor2 = good

    # ---- 2. 区分力（负对照）--------------------------------------------------

    def test_oracle_catches_wrong_det(self):
        """行列式少一项（不减 afh）: 甲的「层级 = RREF 秩」与乙的零违例都必须被破坏"""
        m = self.mod
        good = m.det3

        def bad_det(A):
            (a, b, c), (d, e, f), (g, h, i) = A
            return (a * e * i + b * f * g + c * d * h - c * e * g - b * d * i) % 3
        m.det3 = bad_det
        try:
            bad, dist, expect, singular = m.check_rank_levels()
            self.assertGreater(bad, 0)
            viol, total, image, viol3 = m.check_det_sum2()
            self.assertGreater(viol, 0)
        finally:
            m.det3 = good

    def test_oracle_catches_wrong_minor(self):
        """子式写成加号: 丙的零违例必须被破坏"""
        m = self.mod
        good = m.minor2
        m.minor2 = lambda A, i, k, j, l: (A[i][j] * A[k][l] + A[i][l] * A[k][j]) % 3
        try:
            viol1, total1, image1, nonzero = m.check_minor_rank1()
            self.assertGreater(viol1, 0)
        finally:
            m.minor2 = good

    def test_three_pieces_out_of_scope(self):
        """三片不在定理范围内: 单位阵 = 三片之和, 行列式为 1"""
        m = self.mod
        R = [m.rank1(e, e) for e in m.E3]
        I3 = [[sum(r[i][j] for r in R) % 3 for j in range(3)] for i in range(3)]
        self.assertEqual(I3, [[1, 0, 0], [0, 1, 0], [0, 0, 1]])
        self.assertEqual(m.det3(I3), 1)

    def test_solver_block_reconcile(self):
        """生成的求解器块与 Agda 件里的块逐字一致; 改一个变量下标就不再一致"""
        m = self.mod
        text = m.solver_block()
        same, msg = m.verify_solver_block(AGDA_DET)
        self.assertTrue(same, msg)
        self.assertEqual(re.findall(r"(?m)^(det₃-[A-Za-z₀-₉]+) :", text), ["det₃-rank₁", "det₃-sum₂"])   # 块里恰这两条定理
        self.assertEqual(text.count("("), text.count(")"))
        self.assertRegex(text, r"TritSolver\.solve 6\n")
        self.assertRegex(text, r"TritSolver\.solve 12\n")
        s = read(AGDA_DET)
        with tempfile.NamedTemporaryFile("w", suffix=".agda", delete=False, encoding="utf-8") as fh:
            fh.write(s.replace("x₁₂", "x₁₁", 1))
            tmp = fh.name
        try:
            same2, msg2 = m.verify_solver_block(tmp)
            self.assertFalse(same2)
            self.assertIn("不一致", msg2)
        finally:
            os.unlink(tmp)

    # ---- 3. Agda 件: 在盘、签名在、零 postulate / REWRITE / 洞 -----------------

    def test_agda_file_and_signatures(self):
        text = read(AGDA_DET)
        for name in ("Mat₃", "det₉", "det₃", "minor₂", "cong₄", "cong₉", "det₃-ext", "minor₂-ext",
                     "det₃-rank₁", "det₃-sum₂", "minor₂-rank₁", "det₃≠0→¬sum₂", "minor₂≠0→¬rank₁",
                     "I₃", "det₃-I₃", "I₃-¬sum₂"):
            self.assertTrue(sig_in(text, name), name)
        code = strip_comments(text)
        self.assertNotRegex(code, r"(?m)^\s*postulate\b")
        self.assertNotIn("{-# REWRITE", text)
        self.assertNotRegex(code, r"(?m)^\s*[^ \t-][^\n]*?\s\?\s*$")     # 顶层洞
        # 主定理的形状
        self.assertRegex(code, r"det₃-sum₂ : ∀ \(u₀ u₁ v₀ v₁ : Fin 3 → Trit\) → det₃ \(λ i j → \(u₀ i ⊗ v₀ j\) ⊕ \(u₁ i ⊗ v₁ j\)\) ≡ T₀")
        self.assertRegex(code, r"det₃≠0→¬sum₂ : ∀ \(u₀ u₁ v₀ v₁ : Fin 3 → Trit\) \(A : Mat₃\) → det₃ A ≢ T₀ →\s*\n"
                               r"\s*¬ \(∀ i j → A i j ≡ \(u₀ i ⊗ v₀ j\) ⊕ \(u₁ i ⊗ v₁ j\)\)")
        self.assertRegex(code, r"minor₂≠0→¬rank₁ : ∀ \(u v : Fin 3 → Trit\) \(A : Mat₃\) \(i k j l : Fin 3\) → minor₂ A i k j l ≢ T₀ →\s*\n"
                               r"\s*¬ \(∀ p q → A p q ≡ u p ⊗ v q\)")
        self.assertEqual(sorted(int(k) for k in re.findall(r"TritSolver\.solve (\d+)", code)), [4, 6, 12])

    def test_agda_sumof_file_and_signatures(self):
        """M30（第一块）: SumOf 记录与拼接引理（F-T5c 的机制核对）"""
        text = read(AGDA_SUM)
        for name in ("SumOf", "sumOf-0", "sumOf-suc", "sumOf-cong", "sumOf-pad", "tailM", "sumOf-tail",
                     "sumOf-head-tail", "sumOf-++", "det-sumOf2", "det-sumOf≤2", "≤1-cases", "minor-sumOf≤1"):
            self.assertTrue(sig_in(text, name), name)
        code = strip_comments(text)
        self.assertNotRegex(code, r"(?m)^\s*postulate\b")
        self.assertNotIn("{-# REWRITE", text)
        self.assertNotRegex(code, r"(?m)^\s*[^ \t-][^\n]*?\s\?\s*$")     # 顶层洞
        # 主定理的形状
        self.assertRegex(code, r"sumOf-\+\+ : ∀ \{k\} \{m\} \{A B : Mat₃\} → SumOf k A → SumOf m B → "
                               r"SumOf \(k \+ m\) \(λ i j → \(A i j\) ⊕ \(B i j\)\)")
        self.assertRegex(code, r"det-sumOf≤2 : ∀ \{k\} \{A : Mat₃\} → k ≤ 2 → SumOf k A → det₃ A ≡ T₀")
        self.assertRegex(code, r"minor-sumOf≤1 : ∀ \{k\} \{A : Mat₃\} → k ≤ 1 → SumOf k A → ∀ i k' j l → minor₂ A i k' j l ≡ T₀")

    def test_cross_block_and_signatures(self):
        """M30（第二块）: 九个位置的行列式恒等式（带符号）与 cross-det-0; 生成的块与 Agda 件逐字一致"""
        m = self.mod
        text = read(AGDA_CROSS)
        same, msg = m.verify_cross_block(AGDA_CROSS)
        self.assertTrue(same, msg)
        blk = m.cross_block()
        # 九条定理, 每条一次 TritSolver.solve 9
        self.assertEqual(re.findall(r"(?m)^(cross-det-\d-\d) :", blk),
                         ["cross-det-%d-%d" % (r, c) for r in range(3) for c in range(3)])
        self.assertEqual(blk.count("TritSolver.solve 9"), 9)
        # 奇合位置（四个）的右边带负号, 偶合位置（五个）不带
        self.assertEqual(blk.count("negate (A "), 4)
        self.assertEqual(blk.count("≡ (A "), 5)
        for name in ("xminor", "o₀", "cross-det-0", "⊗-zero-of", "neg-⊗-zero-of"):
            self.assertTrue(sig_in(text, name), name)
        code = strip_comments(text)
        self.assertNotRegex(code, r"(?m)^\s*postulate\b")
        self.assertNotIn("{-# REWRITE", text)
        self.assertNotRegex(code, r"(?m)^\s*[^ \t-][^\n]*?\s\?\s*$")     # 顶层洞
        self.assertRegex(code, r"cross-det-0 : ∀ \(A : Mat₃\) \(r c : Fin 3\) → det₃ A ≡ T₀ →")
        self.assertRegex(code, r"(?m)^xminor : Mat₃ → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Trit")

    def test_agda_factor2_file_and_signatures(self):
        """M31（5b ②）: factor₂（2×2 奇异 ⟹ 秩一）、factor₁（主元非零 + 交叉子式全零 ⟹ 一片）; 交叉子式的两条读法"""
        text = read(AGDA_F2)
        for name in ("⊗-inv-cancel", "⊗-invʳ", "⊖-zero→≡", "neg-zero→zero", "factor₂-w", "factor₂", "factor₁"):
            self.assertTrue(sig_in(text, name), name)
        code = strip_comments(text)
        self.assertNotRegex(code, r"(?m)^\s*postulate\b")
        self.assertNotIn("{-# REWRITE", text)
        self.assertNotRegex(code, r"(?m)^\s*[^ \t-][^\n]*?\s\?\s*$")     # 顶层洞
        self.assertRegex(code, r"factor₁ : ∀ \(A : Mat₃\) \(r c : Fin 3\) → A r c ≢ T₀ → \(∀ p q → xminor A r c p q ≡ T₀\) → SumOf 1 A")
        self.assertRegex(code, r"factor₂ : ∀ \(x y z w : Trit\) → \(\(x ⊗ w\) ⊕ negate \(y ⊗ z\)\) ≡ T₀ →")
        cross = read(AGDA_CROSS)
        for name in ("xminor-minor", "xminor-rank₁"):
            self.assertTrue(sig_in(cross, name), name)
        self.assertNotIn("{-# REWRITE", cross)

    def test_agda_factor23_file_and_signatures(self):
        """M32（5b ③）: factor₂₃（主元非零 + det A = 0 ⟹ SumOf 2 A）; 不用 with 做情形分解"""
        text = read(AGDA_F23)
        for name in ("dec⊎", "δ-pick", "o₀≢", "o₁≢", "o₀≢o₁", "≢→o", "factor₂₃"):
            self.assertTrue(sig_in(text, name), name)
        code = strip_comments(text)
        self.assertNotRegex(code, r"(?m)^\s*postulate\b")
        self.assertNotIn("{-# REWRITE", text)
        self.assertNotRegex(code, r"(?m)^\s*[^ \t-][^\n]*?\s\?\s*$")     # 顶层洞
        self.assertRegex(code, r"factor₂₃ : ∀ \(A : Mat₃\) \(r c : Fin 3\) → A r c ≢ T₀ → det₃ A ≡ T₀ → SumOf 2 A")
        # with 抽象在这个上下文里跑不完（PROVEN §二十五）: 件内不得出现 with
        self.assertNotRegex(code, r"(?m)\bwith\b")

    def test_agda_rank_file_and_signatures(self):
        """M33（5b ④）: 秩记录 RankF（rk / upper / lower）与 ★★ rankF"""
        text = read(AGDA_RANK)
        for name in ("≮→≥", "≤0→≡0", "nz?", "≢-no", "find₁", "find₂", "col-sum₃", "col-decomp₃",
                     "RankF", "lower3", "lower1", "lower2", "lower0", "rankF"):
            self.assertTrue(sig_in(text, name), name)
        code = strip_comments(text)
        self.assertNotRegex(code, r"(?m)^\s*postulate\b")
        self.assertNotIn("{-# REWRITE", text)
        self.assertNotRegex(code, r"(?m)^\s*[^ \t-][^\n]*?\s\?\s*$")     # 顶层洞
        self.assertNotRegex(code, r"(?m)\bwith\b")                      # 情形分解不用 with
        self.assertRegex(code, r"rankF : ∀ \(A : Mat₃\) → RankF A")
        self.assertRegex(code, r"rk    : ℕ\s*\n\s*upper : SumOf rk A\s*\n\s*lower : ∀ k → SumOf k A → rk ≤ k")
        # 下界一侧用的都是已入库的定理
        self.assertIn("det-sumOf≤2", code)
        self.assertIn("minor-sumOf≤1", code)
        self.assertIn("xminor-minor", code)

    def test_agda_sigma_file_and_signatures(self):
        """M34（5c）: 聚合 ★★ Σ-rank 与 Laderman 上的读法（Σ 秩 = 31, 30 片拼不出）"""
        text = read(AGDA_SIG)
        for name in ("Σℕ-cong", "Σℕ-zero", "Σℕ-mono", "δN-eq", "δN-neq", "Σℕ-point", "rk-cong", "rk-sub",
                     "matP", "tailP", "tailA", "pieces-tail", "pieces-head-tail", "term-bound",
                     "Σ-rank", "laderman-Σrk", "laderman-30→⊥", "laderman-pieces=Σrk"):
            self.assertTrue(sig_in(text, name), name)
        code = strip_comments(text)
        self.assertNotRegex(code, r"(?m)^\s*postulate\b")
        self.assertNotIn("{-# REWRITE", text)
        self.assertNotRegex(code, r"(?m)^\s*[^ \t-][^\n]*?\s\?\s*$")     # 顶层洞
        self.assertNotRegex(code, r"(?m)\bwith\b")                      # 情形分解不用 with
        self.assertRegex(code, r"Σ-rank : ∀ N \{r\} \(a : Fin r → Pos 3 → Trit\) \(pc : Pieces 3 N r a\) → "
                               r"Σℕ \(λ t → rk \(rankF \(matP a t\)\)\) ≤ N")
        self.assertRegex(code, r"laderman-Σrk : Σℕ \(λ t → rk \(rankF \(matP \(ra ρL\) t\)\)\) ≡ 31")
        self.assertRegex(code, r"laderman-30→⊥ : Pieces 3 30 23 \(ra ρL\) → ⊥")
        # 两轨的数字一致: M28 的 31 片 = 内核里的 Σ 秩
        _, per, _ = self.mod.C.laderman_pieces()
        self.assertEqual(sum(per), 31)

    def test_agda_piecesof_file_and_signatures(self):
        """M35（5c 余下一步）: pieces-cons / piecesOf / ★★★ Σ-rank-budget（真实分解 Σ 秩 ≥ n³）"""
        text = read(AGDA_POF)
        for name in ("fsuc-inj′", "oneIf-fsuc", "Pieces-cong", "consA", "pieces-cons", "piecesOf",
                     "Σ-rank-budget", "Σ-between", "laderman-Σrk-between"):
            self.assertTrue(sig_in(text, name), name)
        code = strip_comments(text)
        self.assertNotRegex(code, r"(?m)^\s*postulate\b")
        self.assertNotIn("{-# REWRITE", text)
        self.assertNotRegex(code, r"(?m)^\s*[^ \t-][^\n]*?\s\?\s*$")     # 顶层洞
        self.assertNotRegex(code, r"(?m)\bwith\b")                      # 情形分解不用 with
        self.assertRegex(code, r"piecesOf : ∀ \{r\} \(k : Fin r → ℕ\) \(a : Fin r → Pos 3 → Trit\) → \(∀ t → SumOf \(k t\) \(matP a t\)\) → Pieces 3 \(Σℕ k\) r a")
        self.assertRegex(code, r"Σ-rank-budget : ∀ \{r\} \(ρ : RankLE \(Pos 3\) \(Pos 3\) \(Out 3\) \(mm 3\) r\) →\s*\n\s*27 ≤ Σℕ \(λ t → rk \(rankF \(matP \(ra ρ\) t\)\)\)")
        # 用到的都是已入库的件
        for used in ("rank-budget", "sumFin-↑", "oneIf-yes", "oneIf-no", "sumFin-zero'", "splitAt-↑ˡ", "splitAt-↑ʳ"):
            self.assertIn(used, code)


if __name__ == "__main__":
    unittest.main()
