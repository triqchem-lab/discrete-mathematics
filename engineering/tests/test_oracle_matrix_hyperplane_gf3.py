#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""M36 oracle 的回归测试（unittest, 零外部依赖）

对应:
  · oracle : engineering/oracle_matrix_hyperplane_gf3.py
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/Matrix3HyperplaneGF3.agda (M36, 立项书 F-T6)
             ★ SL-eval / ★ SL-not-2 / prj-kernel / prj-inj / prj-lin / prj-ne
             ★ rank-slice / ★ hyp-decomp / ★ Φₕ-inj / ★★ hyp-le10 / ★★ line-capacity
             prop→inSpan / inSpan→prop（与 M25 的词汇对接）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankLower11GF3.agda (M37, 立项书 F-T6b)
             ★★ rank-lower-11₃ : ∀ r → RankLE₃ 3 r → 11 ≤ r（全空间下界; 库内此前是展平的 9）、★ Ψ-inj、★★ full-le11
  · 检查件 : engineering/kernel_checks/CheckMatrix3Hyperplane.agda（不在仓库里; 内核在库内真实的 Laderman 分解上
             算出成比例的项数 N = 1, 离线矩阵上 N = 0, 并验证 9 项分解 ⟹ ⊥）

本测试不重证任何定理（裁决在 Agda 内核）; 它守住四件事:
  1. oracle 全部通过, 且非空转（枚举总数、负对照的反例数 > 0）;
  2. oracle 有区分力: 求值公式写错下标、投影少乘主元, 都必须被抓到;
  3. Agda 件在盘上、主签名原样在、零 postulate、零 REWRITE 规则、零洞;
  4. 两轨的数字一致: 切片秩 = 3·rank(A) 全枚举; Laderman 的 23 个首因子两两不成比例
     （23 条直线, 每条 1 项）, 9 个标准基矩阵都是它的首因子, 离线矩阵 E(0,1)+E(1,0) 上 N = 0;
     检查件里的具体读数（切片、投影）在这里用 Python 复算一遍。
  5. M37（全空间下界 11）: 没有新的数值内容（它的最小秩事实就是上面的切片秩 ≥ 3）, 只守文件在盘上、
     主签名在、零 postulate / REWRITE / 洞。负对照「展平下界排除不了 9 项、新界排除得了」在检查件
     engineering/kernel_checks/CheckTensorRankLower11.agda 里（chk-flatten-accepts-9 / chk-no-9）。
"""

import importlib.util
import io
import os
import re
import sys
import unittest
from contextlib import redirect_stdout

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
ORACLE = os.path.join(ROOT, "engineering", "oracle_matrix_hyperplane_gf3.py")
LIN = os.path.join(ROOT, "src", "Sovereign", "Algebra", "LinearAlgebra")
AGDA = os.path.join(LIN, "Matrix3HyperplaneGF3.agda")
AGDA_L11 = os.path.join(LIN, "TensorRankLower11GF3.agda")


def load_oracle():
    spec = importlib.util.spec_from_file_location("oracle_matrix_hyperplane_gf3", ORACLE)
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


class Matrix3HyperplaneOracle(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.mod = load_oracle()

    # ---- 1. 全部通过 + 非空转 ------------------------------------------------

    def test_main_all_pass(self):
        buf = io.StringIO()
        argv = sys.argv
        sys.argv = ["oracle_matrix_hyperplane_gf3.py"]
        try:
            with redirect_stdout(buf):
                rc = self.mod.main()
        finally:
            sys.argv = argv
        out = buf.getvalue()
        self.assertEqual(rc, 0)
        self.assertIn("Matrix3 hyperplane oracle: ALL_PASS", out)
        self.assertRegex(out, r"全部 1594323 个 \(A, y, z\) 里失配 0 个; SL E_x = mm 3 x（9 个位置 × 81 组）的失配 0 个")
        self.assertRegex(out, r"2×2: 全部 81 个 A 上 rank\(切片\) = 2·rank\(A\) 失配 0 个")
        self.assertRegex(out, r"3×3: 全部 19683 个 A 上 rank\(切片\) = 3·rank\(A\) 失配 0 个")
        self.assertRegex(out, r"a₀ 全枚举 × 非零主元 (\d+) 组 × 标准基 10 个 ν 上 ① 落在核里失配 0, "
                              r"② 主元复原失配 0, ④ 非零见证失配 0; 负对照（去掉主元条件后 ② 的反例）(\d+) 个")
        # 负对照的反例数必须 > 0, 而且恰好等于前提数（每组恰有 E(i₀ j₀) 这个反例）
        m = re.search(r"a₀ 全枚举 × 非零主元 (\d+) 组 × 标准基 10 个 ν 上 ① 落在核里失配 0, "
                      r"② 主元复原失配 0, ④ 非零见证失配 0; 负对照（去掉主元条件后 ② 的反例）(\d+) 个", out)
        self.assertGreater(int(m.group(1)), 0)
        self.assertEqual(m.group(1), m.group(2))
        self.assertRegex(out, r"投影的线性: \d+ 组 .* 上失配 0 个")
        lad = re.search(r"首因子落在 (\d+) 条直线上, 各直线的项数 \[([0-9, ]+)\]（最大 (\d+), (\d+) \+ 10 = (\d+) ≤ 23）; "
                        r"(\d+) 组 .*的失配 (\d+) 个; 转置负对照失配 (\d+) 个; "
                        r"9 个标准基矩阵里是 Laderman 首因子的 (\d+) 个; 离线矩阵 E\(0,1\)\+E\(1,0\) 上的 N = (\d+)", out)
        self.assertIsNotNone(lad)
        self.assertEqual((lad.group(1), lad.group(3), lad.group(5), lad.group(7), lad.group(8), lad.group(9), lad.group(10)),
                         ("23", "1", "11", "0", "96", "9", "0"))
        self.assertGreater(int(lad.group(6)), 0)          # 前提数
        self.assertGreater(int(lad.group(8)), 0)          # 转置负对照

    def test_slice_formula_values(self):
        self.assertEqual(self.mod.check_slice_formula(), (3 ** 9 * 3 ** 4, 0, 0))

    def test_slice_rank_values(self):
        self.assertEqual(self.mod.check_slice_rank(2), (81, 0, 80, 0))
        self.assertEqual(self.mod.check_slice_rank(3), (19683, 0, 19682, 0))

    def test_projection_values(self):
        basis = [self.mod.ZERO9] + [self.mod.eye(i, j) for i in range(3) for j in range(3)]
        n, (b1, b2, b4), neg = self.mod.check_projection(self.mod.MATS3, basis)
        self.assertEqual((n, b1, b2, b4), (118098, 0, 0, 0))
        self.assertEqual(neg, n)

    def test_laderman_lines_values(self):
        self.assertEqual(self.mod.check_laderman_lines(), (23, [1] * 23, 1, 0, 102, 96, 9, 0))

    # ---- 2. 区分力 ----------------------------------------------------------

    def test_oracle_catches_wrong_slice(self):
        # 把求值公式写成 [a=k']·A_{k'a} 之类的错法, 在抽样上必须出现失配
        M = self.mod
        bad = 0
        for A in M.MATS3[::200]:
            for y in M.POS3:
                for z in M.POS3:
                    wrong1 = M.ent(A, z[0], y[0]) if y[0] == z[0] else 0        # 判别条件下标写错
                    wrong2 = M.ent(A, y[0], z[0]) if y[1] == z[1] else 0        # A 没有转置
                    if M.SL(A, y, z) != wrong1:
                        bad += 1
        self.assertGreater(bad, 0)
        bad2 = sum(1 for A in M.MATS3[::200] for y in M.POS3 for z in M.POS3
                   if M.SL(A, y, z) != (M.ent(A, y[0], z[0]) if y[1] == z[1] else 0))
        self.assertGreater(bad2, 0)

    def test_oracle_catches_broken_projection(self):
        # 少乘主元 a₀(i₀ j₀) 的「投影」不落在核里
        M = self.mod
        bad = 0
        basis = [M.ZERO9] + [M.eye(i, j) for i in range(3) for j in range(3)]
        for a0 in M.MATS3[1::500]:
            for (i0, j0) in M.pivots(a0):
                for nu in basis:
                    d = M.dot3(a0, nu)
                    broken = tuple(((M.ent(nu, i, j) - d * M.delta(i0, i) * M.delta(j0, j)) % 3)
                                   for i in range(3) for j in range(3))
                    if M.dot3(a0, broken) != 0:
                        bad += 1
        self.assertGreater(bad, 0)

    # ---- 3. Agda 件 ---------------------------------------------------------

    def test_agda_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA), AGDA)
        text = read(AGDA)
        code = strip_comments(text)
        for name in ("SL-eval", "SL-lin", "SL-zero", "SL-not-2", "dot₃", "prj", "prj-kernel", "prj-inj", "prj-lin",
                     "prj-ne", "basis-pick", "rank-slice", "hyp-decomp", "HT", "Φₕ", "Φₕ-inj", "hyp-le10",
                     "dec-∀", "LineProp", "LineProp?", "prop-coef", "prop-vanish", "line-capacity",
                     "prop→inSpan", "inSpan→prop"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        self.assertNotIn("postulate", code)
        self.assertNotIn("{-# REWRITE", text)
        self.assertIsNone(re.search(r"(^|[\s(=])\?($|[\s)])", code, re.M), "发现洞")
        # 头部自述的三件事
        self.assertIn("0 postulate / 0 REWRITE 规则 / 0 洞", text)
        self.assertIn("原先立项书写的「N ≤ r − 3·rank(a₀)」是错的", text)

    def test_agda_lower11_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_L11), AGDA_L11)
        text = read(AGDA_L11)
        code = strip_comments(text)
        for name in ("FT", "full-zero", "full-one", "Ψ", "Ψ-inj", "full-ge9", "full-le11", "rank-lower-11", "rank-lower-11₃",
                     "check-lower-laderman-11", "bläser₃→11"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        self.assertNotIn("postulate", code)
        self.assertNotIn("{-# REWRITE", text)
        self.assertIsNone(re.search(r"(^|[\s(=])\?($|[\s)])", code, re.M), "发现洞")
        self.assertIn("0 postulate / 0 REWRITE 规则 / 0 洞", text)
        # 复用的都是 M36 的件; 不重新定义 T₀≢T₁（库内已有）
        self.assertIn("using (SL; SL-not-2; SL-diff; rank-slice; SL-sumX; at₃; basis-mat; ⊕T₂; neg≡T₂⊗)", text)
        self.assertNotIn("T₀≢T₁ :", text)

    # ---- 4. 两轨对账: 检查件里的读数用 Python 复算 ---------------------------

    def test_check_file_readings(self):
        # 检查件 engineering/kernel_checks/CheckMatrix3Hyperplane.agda 用 Laderman 第 0、1 个首因子与 E(0,1)+E(1,0)
        import sys as _s
        _s.path.insert(0, os.path.join(ROOT, "engineering"))
        import oracle_tensor_rank_capacity_gf3 as C
        M = self.mod
        A, _, _, _ = C.laderman()
        aL = M.as_mat9(A[0])
        aL1 = M.as_mat9(A[1])
        self.assertEqual(M.ent(aL, 1, 1), 1)
        self.assertEqual(M.ent(aL, 1, 2), 2)
        self.assertEqual(M.ent(aL, 0, 0), 0)
        # 切片: SL aL (a,b) (k',k) = [b=k]·aL[k'][a]
        self.assertEqual(M.SL(aL, (1, 2), (2, 2)), 0)
        self.assertEqual(M.SL(aL, (1, 2), (1, 2)), 1)
        self.assertEqual(M.SL(aL, (2, 1), (1, 1)), 2)
        self.assertEqual(M.SL(aL, (2, 1), (1, 2)), 0)
        self.assertEqual(M.SL(M.eye(1, 2), (2, 2), (1, 2)), M.mm3((1, 2), (2, 2), (1, 2)))
        # 投影
        p = M.prj(aL, 1, 1, M.eye(0, 1))
        self.assertEqual((M.ent(p, 0, 1), M.ent(p, 1, 1)), (1, 0))
        p = M.prj(aL, 1, 1, M.eye(1, 2))
        self.assertEqual((M.ent(p, 1, 2), M.ent(p, 1, 1)), (1, 1))
        self.assertEqual(M.dot3(aL, p), 0)
        # 直线计数（与检查件里内核算出的 N 逐个相同）
        first = [M.as_mat9(m) for m in A]
        self.assertEqual(sum(1 for a in first if M.prop(aL, 1, 1, a)), 1)
        aL2 = tuple((2 * v) % 3 for v in aL)
        self.assertEqual(sum(1 for a in first if M.prop(aL2, 1, 1, a)), 1)
        self.assertEqual(sum(1 for a in first if M.prop(aL1, 1, 1, a)), 1)
        aX = tuple((M.ent(M.eye(0, 1), i, j) + M.ent(M.eye(1, 0), i, j)) % 3 for i in range(3) for j in range(3))
        self.assertEqual(sum(1 for a in first if M.prop(aX, 0, 1, a)), 0)
        # 9 个标准基矩阵都在直线里: 检查件第一版在这里写了反话
        self.assertEqual(sum(1 for i in range(3) for j in range(3)
                             if any(M.proportional(M.eye(i, j), a) for a in first)), 9)


if __name__ == "__main__":
    unittest.main()
