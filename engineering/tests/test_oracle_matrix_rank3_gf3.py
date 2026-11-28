#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""M29 oracle 的回归测试（unittest, 零外部依赖）

对应:
  · oracle : engineering/oracle_matrix_rank3_gf3.py
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/Matrix3DetGF3.agda (M29, 立项书 F-T5 第一步)
             ★ det₃-sum₂（两个秩一矩阵之和的行列式为零, 12 个变量, 整条交给 TritSolver）
             ★ det₃≠0→¬sum₂ / minor₂≠0→¬rank₁（「拼不出」的形式）

本测试不重证任何定理（裁决在 Agda 内核）; 它守住四件事:
  1. oracle 全部通过, 且**非空转**（枚举总数、负对照的反例数 > 0）;
  2. oracle 有区分力: 行列式少一项、子式写错号、把「两片」换成「三片」都必须被抓到;
  3. Agda 件在盘上、主签名原样在、零 postulate、零 REWRITE 规则、零洞;
     求解器块与 oracle 生成的一致（改一个字符就不一致）;
  4. 两轨的数字一致: 分布 (1, 338, 8112, 11232); 像的大小 8451 / 339; Laderman 的 17 / 4 / 2 = 31。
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


if __name__ == "__main__":
    unittest.main()
