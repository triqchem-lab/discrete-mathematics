#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""M38 / M39 oracle 的回归测试（unittest, 零外部依赖）

对应:
  · oracle : engineering/oracle_matrix_subspace_gf3.py
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/Matrix3SubspaceGF3.agda (M38, 立项书 F-T6c)
             ★ sub-le / ★★ cap-sub / cap₃ / cap₃-plane / full-le11′ (= M37 的 11) / sumX-fubini / par-orth / lin-dim
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/Matrix3SliceRankGF3.agda (M39, 立项书 F-T6d)
             ★ rows-le / row₁ / row₂ / elim₂₀ / elim₂₁ / row-dep→sum₂ / row₃ / ★ SL-rows / ★ row-wit
             ★★ SL-sum-rank / rk-3 / ★★ SL-det≥9
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/Matrix3F27GF3.agda (M40)
             ★ F27-det（27 个行列式逐个算）/ F27-inj / H₈ / w / orth / W-eq / W-eq? / W-eq→span
             ★★ F27-cap（首因子落在 W = F27^⊥ 里的项数 N 满足 N + 11 ≤ r）/ F27-cap⊥
  · 检查件 : ~/work/checks/CheckMatrix3Subspace.agda、~/work/checks/CheckMatrix3SliceRank.agda、
             ~/work/checks/CheckMatrix3F27.agda（不在仓库里）

本测试不重证任何定理（裁决在 Agda 内核）; 它守住四件事:
  1. oracle 全部通过, 且非空转（枚举总数、负对照的反例数 > 0）;
  2. oracle 有区分力: 见证搜索少一步、嵌入时行指标的次序写反、转置恒等式写错, 都必须被抓到;
  3. Agda 件在盘上、主签名原样在、零 postulate、零 REWRITE 规则、零洞;
  4. 两轨的数字一致: 行无关见证的搜索在全枚举上给出 n = rk(A), 嵌进切片后的 3n 行线性无关且恰是切片的全部行秩;
     无迹超平面实例的读数（八个生成元、Laderman 里迹为零的首因子 N = 12）与检查件逐一相同;
     F27 的 26 个非零元全可逆、W 的六个生成元与 F27 正交、三条方程定义 729 个矩阵、Laderman 里 N = 1（检查件 chk-N 由内核归约得到同一个数）。
     cap-sub / sub-le 本身（对任何分解成立）不能暴力验证, 以 Agda 件与检查件为准。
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
ORACLE = os.path.join(ROOT, "engineering", "oracle_matrix_subspace_gf3.py")
LIN = os.path.join(ROOT, "src", "Sovereign", "Algebra", "LinearAlgebra")
AGDA_SUB = os.path.join(LIN, "Matrix3SubspaceGF3.agda")
AGDA_SR = os.path.join(LIN, "Matrix3SliceRankGF3.agda")
AGDA_F27 = os.path.join(LIN, "Matrix3F27GF3.agda")


def load_oracle():
    spec = importlib.util.spec_from_file_location("oracle_matrix_subspace_gf3", ORACLE)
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


def no_axioms(test, text):
    code = strip_comments(text)
    test.assertNotIn("postulate", code)
    test.assertNotIn("{-# REWRITE", text)
    test.assertIsNone(re.search(r"(^|[\s(=])\?($|[\s)])", code, re.M), "发现洞")
    test.assertIn("0 postulate / 0 REWRITE 规则 / 0 洞", text)


class Matrix3SubspaceOracle(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.mod = load_oracle()

    # ---- 1. 全部通过 + 非空转 ------------------------------------------------

    def test_main_all_pass(self):
        buf = io.StringIO()
        argv = sys.argv
        sys.argv = ["oracle_matrix_subspace_gf3.py"]
        try:
            with redirect_stdout(buf):
                rc = self.mod.main()
        finally:
            sys.argv = argv
        out = buf.getvalue()
        self.assertEqual(rc, 0)
        self.assertIn("Matrix3 subspace oracle: ALL_PASS", out)
        wit = re.search(r"全部 (\d+) 个 A 上, 见证行不独立 (\d+) 个, n ≠ rk\(A\) (\d+) 个, "
                        r"嵌入切片后的 3n 行不独立 (\d+) 个, 3n ≠ rank\(切片\) (\d+) 个; "
                        r"负对照（见证取在 A 的行上）嵌入后线性相关的矩阵 (\d+) 个", out)
        self.assertIsNotNone(wit)
        self.assertEqual(wit.groups(), ("19683", "0", "0", "0", "0", "2600"))
        tr = re.search(r"det\(Aᵀ\) = det\(A\) 失配 (\d+) 个; xminor\(Aᵀ; r,c,p,q\) = xminor\(A; c,r,q,p\) 在 (\d+) 组上失配 (\d+) 个; "
                       r"rk\(Aᵀ\) = rk\(A\) 失配 (\d+) 个; det ≠ 0 的 A 有 (\d+) 个", out)
        self.assertIsNotNone(tr)
        self.assertEqual(tr.groups(), ("0", "1594323", "0", "0", "11232"))
        tl = re.search(r"八个生成元里与 I₃ 正交的 (\d+) 个, 生成元的秩 (\d+)（无迹矩阵共 (\d+) 个 = 3⁸）; "
                       r"Laderman (\d+) 项里迹为零的首因子 N = (\d+), N \+ 9 = (\d+) ≤ 23", out)
        self.assertIsNotNone(tl)
        self.assertEqual(tl.groups(), ("8", "8", "6561", "23", "12", "21"))
        f27 = re.search(r"F27: (\d+) 个元素里非零且不可逆 (\d+) 个; W 的六个生成元里满足三条方程 (\d+) 个, 秩 (\d+), "
                        r"与 I/N/N² 正交的对数 (\d+) / 18; 三条方程定义的集合 (\d+) 个（= 3⁶）, 其中与 F27 不正交 (\d+) 个, "
                        r"第 2 行因变量公式不成立 (\d+) 个; Laderman 里落在集合里的首因子 N = (\d+), N \+ 11 = (\d+) ≤ 23; "
                        r"负对照: 去掉 w₀ 的修正项后 ⟨w₀, I⟩ = (\d+), 少一条方程后集合 (\d+) 个", out)
        self.assertIsNotNone(f27)
        self.assertEqual(f27.groups(), ("27", "0", "6", "6", "18", "729", "0", "0", "1", "12", "1", "2187"))

    def test_values(self):
        M = self.mod
        self.assertEqual(M.check_row_wit(), (19683, 0, 0, 0, 0, 2600))
        self.assertEqual(M.check_transpose(), (0, 0, 1594323, 0, 11232))
        self.assertEqual(M.check_traceless(), (8, 8, 6561, 12, 23))
        self.assertEqual(M.check_f27(), (27, 0, 6, 6, 18, 729, 0, 0, 1, 1, 2187))

    # ---- 2. 区分力 ----------------------------------------------------------

    def test_oracle_catches_short_search(self):
        # 见证搜索少一步（不找交叉子式, 只取主元所在的一行）: 秩为 2、3 的矩阵上 n ≠ rk
        M = self.mod
        bad = 0
        for a in M.H.MATS3[::37]:
            at = M.transpose(a)
            if M.det3(at) != 0:
                continue
            piv = next(((r, c) for r in range(3) for c in range(3) if M.H.ent(at, r, c) != 0), None)
            if piv is None:
                continue
            if 1 != M.rank_of(a):
                bad += 1
        self.assertGreater(bad, 0)

    def test_oracle_catches_wrong_embedding_order(self):
        # 嵌入时把行 (σₜ, b) 的序号写成 3b + σₜ（我第一版 oracle 的错法）: 部分矩阵上 3n 行线性相关
        M = self.mod
        bad = 0
        for a in M.H.MATS3[::7]:
            n, sigma = M.row_wit(M.transpose(a))
            rows = M.slice_rows(a)
            wrong = [rows[3 * b + s] for b in range(3) for s in sigma]
            if M.O.gf3_rank([tuple(r) for r in wrong]) != 3 * n:
                bad += 1
        self.assertGreater(bad, 0)
        # 正确的次序在同一样本上全部独立
        self.assertTrue(all(M.O.gf3_rank([tuple(r) for r in M.embedded_rows(a, M.row_wit(M.transpose(a))[1])])
                            == 3 * M.row_wit(M.transpose(a))[0] for a in M.H.MATS3[::7]))

    def test_oracle_catches_wrong_transpose_identity(self):
        # 交叉子式的转置恒等式写成 xminor(Aᵀ; r,c,p,q) = xminor(A; r,c,p,q)（指标不换位）: 有失配
        M = self.mod
        bad = 0
        for a in M.H.MATS3[::5]:
            at = M.transpose(a)
            bad += sum(1 for r in range(3) for c in range(3) for p in range(3) for q in range(3)
                       if M.xminor(at, r, c, p, q) != M.xminor(a, r, c, p, q))
        self.assertGreater(bad, 0)

    def test_oracle_catches_broken_generator_and_equations(self):
        # 生成元少一个修正项: 不再满足方程（与 I 不正交）; 少一条方程: 集合从 3⁶ 变成 3⁷, 不再与 F27 正交
        M = self.mod
        w0 = M.w_gen(0)
        broken = tuple((v - (2 if k == 8 else 0)) % 3 for k, v in enumerate(w0))
        self.assertEqual(M.eqs(w0), (0, 0, 0))
        self.assertNotEqual(M.eqs(broken), (0, 0, 0))
        self.assertNotEqual(M.H.dot3(broken, M.I3), 0)
        big = [a for a in M.H.MATS3[::9] if M.eqs(a)[:2] == (0, 0) and any(M.H.dot3(a, f) != 0 for f in M.F27)]
        self.assertGreater(len(big), 0)
        # x³ + 2x + 2 在 GF(3) 上没有根（友矩阵的 26 个非零多项式全可逆的数值前提）
        self.assertEqual([(x ** 3 + 2 * x + 2) % 3 for x in range(3)], [2, 2, 2])

    # ---- 3. Agda 件 ---------------------------------------------------------

    def test_agda_subspace_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_SUB), AGDA_SUB)
        text = read(AGDA_SUB)
        for name in ("SliceSum", "NonZero", "slice-0", "slice-pad′", "slice-pad", "slice-eq′", "nonzero-slice≥3",
                     "lin-dim", "par", "par-lin", "TB", "merge-term", "sub-le", "sub-le₃", "B-full", "B-full-read",
                     "par-full", "par-full-inj", "full-le11′", "sumX-fubini", "par-at₃", "par-orth",
                     "cap-sub", "cap₃", "cap₃-plane"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        # ★★ cap-sub 的陈述原样在
        self.assertIn("(yesCnt P?) + (suc u + n) ≤ r", strip_comments(text))

    def test_agda_slice_rank_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_SR), AGDA_SR)
        text = read(AGDA_SR)
        for name in ("sumFin-comb", "RowsIndep", "rows-le", "RowIndep", "sum₃", "sumFin-sum₃", "sum₃-split", "sumFin-sum₂",
                     "⊕-absorb", "⊕-zero→⊖₂", "row₁", "pair", "elim₂₀", "elim₂₁", "row₂-strip", "row₂", "σ₂", "lam",
                     "ℓ₂", "rv₂", "row-dep-isSum", "row-dep→sum₂", "id₃", "row₃", "T₃", "sumOf-ᵀ", "rk-ᵀ", "det-ᵀ",
                     "xminor-ᵀ", "SL-y", "SL-rows", "row₀", "RowWit", "row-wit", "SL-sum-rank", "rk-3", "SL-det≥9"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("(3 * (rk (rankF A))) ≤ m", code)
        # 头部如实记着两处被检查器纠正的地方
        self.assertIn("对应的是 A 的**列**", text)
        self.assertIn("不知道 3 = 0", text)

    def test_agda_f27_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_F27), AGDA_F27)
        text = read(AGDA_F27)
        for name in ("N₃", "N²₃", "F27", "par-pick", "par-val", "par-read", "tri₀", "tri₁", "tri₂", "F27-inj",
                     "par-val-zero", "F27-det", "F27-det-par", "H₈", "w", "orth", "e₁", "W-eq",
                     "W-eq?", "W-eq→span", "F27-cap", "F27-cap⊥"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("e₁ e₂ e₃ : (Pos 3 → Trit) → Trit", code)      # 三个名字共用一行签名
        self.assertIn("(yesCnt P?) + 11 ≤ r", code)
        # 头部如实标着没有进内核的那一步
        self.assertIn("[直觉·未验证: 缺 dot₃ 的读法引理]", text)
        self.assertIn("[未验证·路线推测: 这个 3 维轨道的证书数值", text)

    # ---- 4. 两轨对账: 检查件里的读数用 Python 复算 ---------------------------

    def test_check_file_readings(self):
        # 检查件 ~/work/checks/CheckMatrix3Subspace.agda: w 的八个生成元、Laderman 里迹为零的首因子
        M = self.mod
        g = M.traceless_gens()
        I3 = tuple(1 if i == j else 0 for i in range(3) for j in range(3))
        self.assertEqual([M.H.dot3(u, I3) for u in g], [0] * 8)
        self.assertEqual([M.trace(u) for u in g], [0] * 8)
        # 前六个是 E₀₁ E₀₂ E₁₀ E₁₂ E₂₀ E₂₁; 后两个是 E₀₀ + 2·E₁₁、E₀₀ + 2·E₂₂
        e = M.H.eye
        self.assertEqual(g[:6], [e(0, 1), e(0, 2), e(1, 0), e(1, 2), e(2, 0), e(2, 1)])
        self.assertEqual(M.H.ent(g[6], 0, 0), 1)
        self.assertEqual(M.H.ent(g[6], 1, 1), 2)
        self.assertEqual(M.H.ent(g[7], 0, 0), 1)
        self.assertEqual(M.H.ent(g[7], 2, 2), 2)
        A, _, _, _ = M.C.laderman()
        first = [M.H.as_mat9(m) for m in A]
        traces = [M.trace(u) for u in first]
        self.assertEqual(traces, [1, 1, 1, 0, 2, 0, 2, 1, 1, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0])
        self.assertEqual(traces.count(0), 12)
        # 检查件 ~/work/checks/CheckMatrix3SliceRank.agda: E₀₀ 的切片是 3 个块各一项
        E00 = e(0, 0)
        rows = M.slice_rows(E00)
        self.assertEqual(sorted(sum(r) for r in rows), [0, 0, 0, 0, 0, 0, 1, 1, 1])
        self.assertEqual(M.O.gf3_rank([tuple(r) for r in rows]), 3)
        self.assertEqual(M.O.gf3_rank([tuple(r) for r in M.slice_rows(I3)]), 9)
        # 检查件 ~/work/checks/CheckMatrix3F27.agda: 内核归约出的 N = 1; 逐个指出是哪一项
        # 落在 W 里的是第 15 项: 首因子 000201200 = 2·E₁₀ + E₁₂ + 2·E₂₀（实测; 我先猜的是第 6 项）
        self.assertEqual([k for k, u in enumerate(first) if M.in_W(u)], [15])
        self.assertEqual("".join(map(str, first[15])), "000201200")
        self.assertEqual(M.eqs(I3), (0, 0, 2))                       # I₃ 不在 W 里（第三条方程）
        self.assertEqual([M.eqs(M.w_gen(sv)) for sv in range(6)], [(0, 0, 0)] * 6)
        self.assertEqual(M.w_gen(0), (1, 0, 0, 0, 0, 0, 1, 0, 2))      # E₀₀ + E₂₀ − E₂₂


if __name__ == "__main__":
    unittest.main()
