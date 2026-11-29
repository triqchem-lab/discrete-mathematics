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
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankForced3GF3.agda (M41, 立项书 F-T7s)
             证书轨道 5（余维 7）上的 forced product: ★ slice₅ / slice₅′ / ★ normalize₅ / ★ S₅-eval /
             ★★ res-bound₅（余项至少 6 项）/ ★★ V₅-bound（轨道 5 上的张量至少 9 项）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankForcedGenGF3.agda (M42, 通用骨架)
             r+3 / arith₃ / ★ span-bound / G¹ G² R¹ R² Res / G¹-val G²-val / ★ module Normalize3（normalize）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankForced3bGF3.agda (M43, 立项书 F-T7s 续)
             证书轨道 20（余维 6）上的 forced product, 建在 M42 上: ★ slice₂₀ / g₂₀-w / ★ normalize₂₀ / ★ S₂₀-eval / ★ Wemb /
             ★★ res-bound₂₀（余项至少 9 项）/ ★★ V₂₀-bound（轨道 20 上的张量至少 12 项）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankForcedExactGF3.agda (M44, 两片叶子的精确秩)
             ★ module DiagBlock（dec）/ ★ pieces₂₀ / dec₂₀（12 项分解）/ ★★ T₂₀-min（T₂₀ 的秩恰为 12）
             ★ pieces₅ / dec₅（9 项分解）/ ★★ T₅-min（T₅ 的秩恰为 9）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/Matrix3F27GF3.agda (M40)
             ★ F27-det（27 个行列式逐个算）/ F27-inj / H₈ / w / orth / W-eq / W-eq? / W-eq→span
             ★★ F27-cap（首因子落在 W = F27^⊥ 里的项数 N 满足 N + 11 ≤ r）/ F27-cap⊥
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankTransportGF3.agda（M54, 立项书 F-T8b）
             pos₉ / unpos₉ / αR / βT / ★ SL-·ʳ / ★ SL-·ˡ / ★ SL-ᵀ / ★ push₂ / push₃ / ★★ transport /
             ★★ transport-mat / ★★ transport-matᵀ（闭项矩阵等式 B′_k = Li·C_k·Ri ⟹ 分解的搬运）/ ★ leaf-coef /
             ★ restrict-basis（V 上的分解限制到 A 给出的子空间; leaf-coef 的反向）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3DegenerateGF3.agda（M56; 实例, 生成器）
             证书 d = 3 的 39 条 degenerate 条目（另 2 条轨道 19 / 22 在 M46）: 目标轨道 13 / 16 / 17, 界 11 / 11 / 12: ★★ V-bound
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3Heavy<轨道>{Data,Part<k>,}GF3.agda（M55 的重条目分册; 生成器）
             证书 d = 3 的 18 条回溯重条目（轨道 32 / 35 / 36 / 39 / 40 / 41 / 43 / 44 / 45 / 49 / 50 / 55 / 58 / 60 / 65 / 69 / 70 / 88）:
             叶子数 ≤ 1000 的 13 条单独一个模块（写法同轻条目）; 其余 5 条 = 共享数据 + 3 个树模块（每个 ≤ 1000 片叶子, 带自己叶子的定义）
             + 主模块（★★ V-bound）; 拆开是为了编译的峰值内存（全库门禁默认 8 路并行）
  · 检查件 : engineering/kernel_checks/CheckTensorRankLeaves3Heavy.agda（重条目分册）
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3FlatGF3.agda（M57; 实例, 生成器）
             证书 d = 3 的 4 条 flatten 条目（轨道 18 / 21 / 26 / 42 ≥ 9, SubMatrix e = 3）: ★★ V-bound
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3TreeGF3.agda（M55; 实例, 生成器）
             证书 d = 3 的 15 条轻 backtracking 条目（轨道 23 / 24 / 25 / 27 / 29 / 30 / 33 / 37 / 38 / 51 / 71 / 73 / 79 / 100 / 101,
             界 10 / 10 / 10 / 10 / 10 / 10 / 12 / 11 / 11 / 12 / 12 / 12 / 13 / 13 / 13）: ★★ V₂₃-bound … V₁₀₁-bound;
             M49 的增补（tab₁ / tab₂ / tab₃ 与单射引理、kids / kids-tab / upto）
  · 生成器 : engineering/gen_tensor_rank_leaves/（gen_m53 / gen_m55 + m55_emit / gen_m56 / gen_m57 / build_heavy.sh）
  · 检查件 : engineering/kernel_checks/CheckTensorRankTransport.agda（M49 增补 / M54 / M55）、
             engineering/kernel_checks/CheckTensorRankLeaves3Rest.agda（M56 / M57）、engineering/kernel_checks/CheckTensorRankLeaves3Heavy.agda（重条目分册）、
             engineering/kernel_checks/CheckMatrix3Subspace.agda、engineering/kernel_checks/CheckMatrix3SliceRank.agda、
             engineering/kernel_checks/CheckMatrix3F27.agda、engineering/kernel_checks/CheckTensorRankForced3.agda、
             engineering/kernel_checks/CheckTensorRankForced3b.agda、engineering/kernel_checks/CheckTensorRankForcedExact.agda（在 `engineering/kernel_checks/`，不属于库）

本测试不重证任何定理（裁决在 Agda 内核）; 它守住四件事:
  1. oracle 全部通过, 且非空转（枚举总数、负对照的反例数 > 0）;
  2. oracle 有区分力: 见证搜索少一步、嵌入时行指标的次序写反、转置恒等式写错, 都必须被抓到;
  3. Agda 件在盘上、主签名原样在、零 postulate、零 REWRITE 规则、零洞;
  4. 两轨的数字一致: 行无关见证的搜索在全枚举上给出 n = rk(A), 嵌进切片后的 3n 行线性无关且恰是切片的全部行秩;
     无迹超平面实例的读数（八个生成元、Laderman 里迹为零的首因子 N = 12）与检查件逐一相同;
     F27 的 26 个非零元全可逆、W 的六个生成元与 F27 正交、三条方程定义 729 个矩阵、Laderman 里 N = 1（检查件 chk-N 由内核归约得到同一个数）;
     轨道 5 的 forced product: 余项的闭式与直接按定义算出的余项逐点相同, 框架式枚举给 9 = 证书的 claim;
     轨道 20 的 forced product: 同上, 框架式枚举（3⁹ 组全部）给 12 = 证书的 claim;
     两片叶子的精确秩: 显式分解（12 项 / 9 项）在全部点上逐点正确、无冗余项, 与内核的下界相合。
     d = 3 的回溯轻条目: 每块的两条矩阵等式与修正后公式的逐点等式在数值上成立; 第一版公式在 104 个块上不成立
     （检查件 chk-pt-L / chk-pt-new / chk-pt-old / chk-old-no 由内核归约给出同一点的三个读数 0 / 0 / 1）;
     d = 3 的 39 条 degenerate: 加的约束独立、搬来的基张成超平面、两条矩阵等式成立; d = 3 的 4 条 flatten: 沿 y 的展平秩 = 9 = 界, 子矩阵可逆;
     d = 3 的 18 条回溯重条目: 同样的逐块核对, 树模块里叶子的分配合起来恰是全部叶子。**证书里 d = 3 的 84 条全部是内核定理**。
     cap-sub / sub-le 本身（对任何分解成立）不能暴力验证, 以 Agda 件与检查件为准。
     cap-sub / sub-le 本身（对任何分解成立）不能暴力验证, 以 Agda 件与检查件为准。
"""

import importlib.util
import io
import os
import re
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
ORACLE = os.path.join(ROOT, "engineering", "oracle_matrix_subspace_gf3.py")
LIN = os.path.join(ROOT, "src", "Sovereign", "Algebra", "LinearAlgebra")
AGDA_SUB = os.path.join(LIN, "Matrix3SubspaceGF3.agda")
AGDA_SR = os.path.join(LIN, "Matrix3SliceRankGF3.agda")
AGDA_F27 = os.path.join(LIN, "Matrix3F27GF3.agda")
AGDA_FP = os.path.join(LIN, "TensorRankForced3GF3.agda")
AGDA_GEN = os.path.join(LIN, "TensorRankForcedGenGF3.agda")
AGDA_FP2 = os.path.join(LIN, "TensorRankForced3bGF3.agda")
AGDA_EX = os.path.join(LIN, "TensorRankForcedExactGF3.agda")
AGDA_LEAF = os.path.join(LIN, "TensorRankLeafGF3.agda")
AGDA_LV3 = os.path.join(LIN, "TensorRankLeaves3GF3.agda")
AGDA_BT = os.path.join(LIN, "TensorRankBacktrackGF3.agda")
AGDA_LINE = os.path.join(LIN, "TensorRankLineGF3.agda")
AGDA_LP = os.path.join(LIN, "TensorRankLeavesPlaneGF3.agda")
AGDA_SM = os.path.join(LIN, "TensorRankSubmatrixGF3.agda")
AGDA_PF = os.path.join(LIN, "TensorRankPlaneFlatGF3.agda")
AGDA_TP = os.path.join(LIN, "TensorRankTransportGF3.agda")
AGDA_L3T = os.path.join(LIN, "TensorRankLeaves3TreeGF3.agda")
AGDA_L3D = os.path.join(LIN, "TensorRankLeaves3DegenerateGF3.agda")
AGDA_L3F = os.path.join(LIN, "TensorRankLeaves3FlatGF3.agda")
GEN = os.path.join(ROOT, "engineering", "gen_tensor_rank_leaves")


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
        fp = re.search(r"forced product: 非零元的秩分布 (\[[0-9, ]+\]); 沿 y 的 9 个切片的秩 (\[[0-9, ]+\]); "
                       r"有效未知量 3⁹ 种取值里 z-展平秩低于 6 的个数 (\d+); 闭式与直接计算在 30 组随机未知量上失配 (\d+) 处, "
                       r"负对照（错误模型）失配 (\d+) 处; 框架式枚举 (\d+) 组的最小界 (\d+)（证书 9）; "
                       r"不加强制切片时的最优展平秩 (\d+); 初等机制在 V₅ 上直接给出 (\d+), E 表值 (\d+)", out)
        self.assertIsNotNone(fp)
        self.assertEqual(fp.groups(), ("[1, 1, 2, 2, 2, 2, 2, 2]", "[0, 0, 0, 1, 1, 1, 2, 2, 2]", "0", "0", "112", "27", "9", "6", "4", "6"))
        fp2 = re.search(r"轨道 20 的 forced product: 非零元的秩分布 (\[[0-9, ]+\]); 沿 z 的 9 个切片的秩 (\[[0-9, ]+\]); "
                        r"有效未知量 3⁹ 种取值里 y-展平秩低于 9 的个数 (\d+); 闭式与直接计算在 40 组随机未知量上失配 (\d+) 处, "
                        r"负对照（E 变号）失配 (\d+) 处, 负对照（去掉 \[a = 2\]）失配 (\d+) 处; "
                        r"框架式枚举 (\d+) 组的最小界 (\d+)（证书 12）, 其中最优展平秩低于 9 的组数 (\d+); "
                        r"不加强制切片时的最优展平秩 (\d+); 初等机制在 V₂₀ 上直接给出 (\d+), E 表值 (\d+)", out)
        self.assertIsNotNone(fp2)
        self.assertEqual(fp2.groups(), ("[1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]",
                                        "[0, 0, 0, 1, 1, 1, 3, 3, 3]", "0", "0", "225", "450", "19683", "12", "0", "9", "5", "6"))
        ex = re.search(r"T₂₀ 的显式分解 (\d+) 项, 逐点失配 (\d+), 抽掉某一项仍能拼出的项数 (\d+), 秩 1 块张成 V₂₀ 的基矩阵 (\w+); "
                       r"T₅ 的显式分解 (\d+) 项, 逐点失配 (\d+), 抽掉某一项仍能拼出的项数 (\d+), 秩 1 块张成 V₅ 的基矩阵 (\w+)", out)
        self.assertIsNotNone(ex)
        self.assertEqual(ex.groups(), ("12", "0", "0", "True", "9", "0", "0", "True"))

    def test_values(self):
        M = self.mod
        self.assertEqual(M.check_row_wit(), (19683, 0, 0, 0, 0, 2600))
        self.assertEqual(M.check_transpose(), (0, 0, 1594323, 0, 11232))
        self.assertEqual(M.check_traceless(), (8, 8, 6561, 12, 23))
        self.assertEqual(M.check_f27(), (27, 0, 6, 6, 18, 729, 0, 0, 1, 1, 2187))
        self.assertEqual(M.check_forced_v5(), ([1, 1, 2, 2, 2, 2, 2, 2], [0, 0, 0, 1, 1, 1, 2, 2, 2], 0, 0, 112, 9, 27, 6, 4, 6))
        self.assertEqual(M.check_forced_v20(), ([1] * 8 + [2] * 18, [0, 0, 0, 1, 1, 1, 3, 3, 3], 0, 0, 225, 450, 12, 19683, 0, 9, 5, 6))
        self.assertEqual(M.check_exact(M.t20, M.V20, M.PIECES20), (12, 0, 0, True))
        self.assertEqual(M.check_exact(M.t5, M.V5, M.PIECES5), (9, 0, 0, True))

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

    def test_oracle_catches_wrong_residual_model(self):
        # 余项的闭式不是「怎么写都对」: 把 E 换成只在 k = b 处非零的版本（我最初的错法）, 或把强制项的符号写反, 都会失配
        M = self.mod
        n_bad_diag = n_bad_sign = 0
        for u, v, w in zip(M.H.sample_mats(12, 3), M.H.sample_mats(12, 5), M.H.sample_mats(12, 9)):
            E = M.E_of(u, v, w)
            diag = [[E[b][k] if b == k else 0 for k in range(3)] for b in range(3)]
            neg = [[(-x) % 3 for x in row] for row in E]
            for x in range(2):
                for kp in range(3):
                    for k in range(3):
                        for b in range(3):
                            d = M.residual_direct(u, v, w, x, kp, k, b)
                            n_bad_diag += d != M.residual_closed(x, kp, k, b, diag)
                            n_bad_sign += d != M.residual_closed(x, kp, k, b, neg)
        self.assertGreater(n_bad_diag, 0)
        self.assertGreater(n_bad_sign, 0)
        # 单积切片的形状: y = (1, b) 处是 [x = 0]·2·[z = (2, b)]; 换一个子空间（span{I, E₁₂}）就不是这个形状
        for b in range(3):
            for x in range(2):
                for z in range(9):
                    self.assertEqual(M.t5(x, (1, b), M.H.POS3[z]), (2 if x == 0 and M.H.POS3[z] == (2, b) else 0))

    def test_oracle_catches_wrong_residual_model_v20(self):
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
        # 「干净」切片只有 2 个（x = 1、2 处余项 = T₂₀ 自己, 不含未知量）: T₂₀ (δ₁) (1, b) 与 T₂₀ (δ₂) (2, b)
        # 作为 z 的函数都是 [k′ = 2][b = k] —— 同一个函数, 所以靠干净切片只能得到 1, 凑不满 9
        # （我第一版把 x = 1 的切片写在 a = 2 上, 程序读出全 0: E₂₁ 的 1 在第 1 列）
        for b in range(3):
            f1 = [M.t20(1, (1, b), M.H.POS3[z]) for z in range(9)]
            f2 = [M.t20(2, (2, b), M.H.POS3[z]) for z in range(9)]
            self.assertEqual(f1, f2)
            self.assertEqual([M.t20(1, (2, b), M.H.POS3[z]) for z in range(9)], [0] * 9)
        for x in (1, 2):
            self.assertEqual([sum(M.t20(x, M.H.POS3[y], M.H.POS3[z]) for y in range(9)) for z in range(9)], [0] * 6 + [1, 1, 1])

    def test_oracle_catches_wrong_pieces(self):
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

    def test_agda_forced_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_FP), AGDA_FP)
        text = read(AGDA_FP)
        for name in ("B₅", "T₅", "T₅-eval", "T₅′", "f₅", "g₅", "par-B₅₁", "par-B₅₂", "slice₅", "slice₅′", "y₅", "z₅",
                     "g₅¹", "g₅²", "R₁", "R₂", "Res₅", "normalize₅", "r₅", "E₅", "S₅-eval", "neg-sum", "S₅",
                     "res-bound₅", "arith₉", "V₅-bound′", "V₅-bound"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("V₅-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ r → 9 ≤ r", code)
        self.assertIn("V₅-bound′ : ∀ r → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) T₅′ r → 9 ≤ r", code)
        self.assertIn("res-bound₅ : ∀ r₃ u v w → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) (Res₅ u v w) r₃ → 6 ≤ r₃", code)
        # 头部如实写着边界
        self.assertIn("[未验证·路线推测: 没有逐个核对切片的位置]", text)
        self.assertIn("9 恰是 T₅ 的真实秩", text)                 # 2026-11-29: 真实秩已算出并进内核（M44）

    def test_agda_forced_gen_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_GEN), AGDA_GEN)
        text = read(AGDA_GEN)
        for name in ("r+3", "arith₃", "span-bound", "G¹", "G²", "R¹", "R²", "Res", "G¹-val", "G²-val"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("arith₃ : ∀ d r → suc d ≤ pred (pred (pred r)) → suc d + 3 ≤ r", code)
        self.assertIn("module Normalize3", code)                      # 通用模块在
        self.assertIn("d ≤ r", code)
        # 余项的通用定义与 slice-normalize 的余项逐字同形
        self.assertIn("R¹ T f g u c y z = ((T c y z) ⊕ (negate ((f c) ⊗ ((g fzero y) ⊗ (u z)))))", code)
        # 头部如实标着没有检验过的范围
        self.assertIn("[未验证·路线推测]", text)

    def test_agda_forced3b_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_FP2), AGDA_FP2)
        text = read(AGDA_FP2)
        for name in ("B₂₀", "T₂₀", "T₂₀-eval", "f₂₀", "row₂₀", "par-B₂₀₁", "par-B₂₀₂", "ζ₂₀", "ω₂₀", "g₂₀", "slice₂₀",
                     "g₂₀-w", "Res₂₀", "normalize₂₀", "χ₂₀", "E₂₀", "S₂₀-eval", "S₂₀", "res-bound₂₀", "V₂₀-bound"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("V₂₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ r → 12 ≤ r", code)
        self.assertIn("res-bound₂₀ : ∀ r₃ u v w → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (Res₂₀ u v w) r₃ → 9 ≤ r₃", code)
        # 规范化、计数下界、算术都取自 M42（不是又抄了一份）
        self.assertIn("normalize₂₀ r ρ = N₃.normalize r ρ", code)
        self.assertIn("module N₃ = Normalize3", code)
        self.assertIn("(λ h → T₀≢T₁ (sym h))", code)            # t ≠ 0 复用 DiscreteFibonacci, 不另写 T₁≢T₀
        self.assertIn("arith₃ 8 r (res-bound₂₀", code)
        self.assertNotIn("lin-dim", code)                              # lin-dim 只经 span-bound 进入
        # 头部如实写着边界
        self.assertIn("12 恰是 T₂₀ 的真实秩", text)              # 2026-11-29: 真实秩已算出并进内核（M44）
        self.assertIn("[未验证·路线推测]", text)

    def test_agda_exact_file_and_signatures(self):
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

    # ---- 3b. degenerate 与 backtracking 两类叶子（M45–M48, oracle 辛）-------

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
        self.assertIn("T ω A b orth hyp cov k₀ y₀ z₀ nz (suc r) ρ = s≤s (hyp i ρ′)", code)
        self.assertIn("degen B B′ s eq ρ = rank-coef B′ (rank-cong h (rank-restrict (ix B) s (rank-ix B ρ)))", code)
        # vec₃ 是 import 来的, 不是重复定义
        self.assertNotIn("\nvec₃ : ", code)
        self.assertIn("open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)", code)
        # 头部如实写着: 一般深度的回溯树在 M49, 实例在 M51
        self.assertIn("一般深度的回溯树在 M49", text)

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
            self.assertIn("hyp%s i = FR%s.bound i" % (n, n), code)
        # 非零点各取自己基矩阵的第一个非零元: 轨道 28 是 (0; (0,0), (1,0)), 轨道 63 是 (0; (1,0), (0,0))
        self.assertIn("bt₁ T₂₈ ω₂₈ A₂₈ 9 orth₂₈ hyp₂₈ cov₂₈ fzero (fzero , fzero) ((fsuc fzero) , fzero) (λ ()) r (rank-ix B₂₈ ρ)", code)
        self.assertIn("bt₁ T₆₃ ω₆₃ A₆₃ 9 orth₆₃ hyp₆₃ cov₆₃ fzero ((fsuc fzero) , fzero) (fzero , fzero) (λ ()) r (rank-ix B₆₃ ρ)", code)
        # V₅ 在 V₁₉ / V₂₂ 的基上的坐标: 与 oracle 辛(2) 的读数相同（逐字）
        self.assertIn("s₁₉ fzero = vec₃ T₁ T₂ T₀", code)
        self.assertIn("s₁₉ (fsuc fzero) = vec₃ T₀ T₀ T₁", code)
        self.assertIn("s₂₂ fzero = vec₃ T₀ T₂ T₀", code)
        self.assertIn("s₂₂ (fsuc fzero) = vec₃ T₀ T₀ T₁", code)
        # 每个超平面一张 3×3 证书: 13 × 27 条 refl 子句
        for n in ("₂₈", "₆₃"):
            self.assertEqual(len(re.findall(r"^cert%s [^=]*= refl$" % n, code, re.M)), 13 * 27, n)
            self.assertEqual(len(re.findall(r"^orth%s [^=]*= refl$" % n, code, re.M)), 13 * 2, n)
        self.assertIn("不是证书的内核化", text)

    def test_agda_backtrack_file_and_signatures(self):
        # M47 / M48 已退役（M47 只做 mask = 整条路径的树, 是 M49 的特例）; 这里逐字核对 M49
        self.assertFalse(os.path.exists(os.path.join(LIN, "TensorRankTreeGF3.agda")))
        self.assertFalse(os.path.exists(os.path.join(LIN, "TensorRankLeaves2GF3.agda")))
        self.assertTrue(os.path.exists(AGDA_BT), AGDA_BT)
        text = read(AGDA_BT)
        for name in ("sumFin-cut", "pad-inject+", "pad-raise", "rank-pad′", "no-suc≡0", "fin0-elim", "unskip", "unskip-skip",
                     "skip≢", "skip-inj", "inj-≤", "drops", "path-nth", "argmax-ℕ", "suc≤-absurd", "idx-absurd",
                     "nz-or-zero", "bt-refute-body", "bt-refute", "bt-sound",
                     "tab₁", "tab₁-inj", "tab₂", "tab₂-inj", "tab₃", "tab₃-inj", "emb", "emb-≡", "kids", "kids-tab", "upto", "leaf′"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("kids : ∀ n (P : Fin (suc n) → Set) → Set", code)
        self.assertIn("kids (suc n) P = P (fromℕ (suc n)) × kids n (λ q → P (inject₁ q))", code)
        self.assertIn("kids-tab : ∀ n (P : Fin (suc n) → Set) → kids n P → ∀ q → P q", code)
        self.assertIn("tab₂-inj : ∀ {n} (p q : Fin n) → p ≢ q → ∀ a b → (tab₂ p q a) ≡ (tab₂ p q b) → a ≡ b", code)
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
        # 头部如实写着: 把叶子子空间搬到轨道代表上的搬运定理在 M54
        self.assertIn("搬运定理在 M54（transport-mat / transport-matᵀ）", text)

    def test_agda_line_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_LINE), AGDA_LINE)
        text = read(AGDA_LINE)
        for name in ("line-bound", "line-bound≡"):
            self.assertTrue(sig_in(text, name), "签名缺失: " + name)
        no_axioms(self, text)
        code = strip_comments(text)
        self.assertIn("line-bound {d} B A {r} ρ = SL-sum-rank {A = par B (A fzero)} {m = r} (record", code)
        self.assertIn("(3 * (rk (rankF (par B (A fzero))))) ≤ r", code)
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
            # M-inj 的子句: 对角上是 refl, 其余是空模式（都各占一行）
            self.assertEqual(len(re.findall(r"^M%sₗ[0-9]+-inj [^:]" % n, code, re.M)), sum(x * x for x in pops))
            tot_pop += sum(pops)
        self.assertEqual(len(re.findall(r"^hyp[₀-₉]+ₗ[0-9]+ = line-bound≡ B", code, re.M)), 96)
        self.assertEqual(tot_pop, 290)
        # 头部如实写着: 只是 6 条条目, 界是下界
        self.assertIn("其中 5 条的树有叶子只选路径的一部分", text)

    def test_agda_submatrix_file_and_signatures(self):
        self.assertTrue(os.path.exists(AGDA_SM), AGDA_SM)
        text = read(AGDA_SM)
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
            n = str(idx).translate(sub)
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
        self.assertEqual(len(re.findall(r"^V[₀-₉]+-bound r ρ =\n", code)), 0)      # 无子句的等式都写成多行
        self.assertIn("证书里 1 ≤ d ≤ 2 的 17 条全部有了内核下界", text)

    def test_agda_transport_file_and_signatures(self):
        # M54: 三条恒等式、两条搬运定理、leaf-coef; 头部记着第一版的教训
        self.assertTrue(os.path.exists(AGDA_TP), AGDA_TP)
        text = read(AGDA_TP)
        for name in ("pos₉", "unpos₉", "unpos₉-combine", "αR", "βT", "rank-coef-gen", "to-basis", "pull₂", "pull₃", "push₂", "push₃",
                     "swap-yz", "transport", "mm₃", "tr₃", "pin-⊗ʳ", "pin-⊗ˡ", "G-eqʳ", "G-eqˡ", "SL-·ʳ", "SL-·ˡ", "SL-ᵀ", "·-ᵀ",
                     "transport-mat", "transport-matᵀ", "leaf-coef", "restrict-basis"):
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
        want = {23: 10, 24: 10, 25: 10, 27: 10, 29: 10, 30: 10, 31: 11, 33: 12, 37: 11, 38: 11, 51: 12, 64: 12, 67: 12,
                71: 12, 73: 12, 79: 13, 100: 13, 101: 13}
        self.assertEqual(dict(zip(M.D3_LIGHT_TREES, [want[i] for i in M.D3_LIGHT_TREES])), want)
        self.assertEqual(len(M.D3_LIGHT_TREES), 18)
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
        # 节点只写真实的孩子（不再有走不通的空分支）; mask 用通用引理
        self.assertNotIn("⊥-elim (idx-absurd", code)
        self.assertEqual(code.count("upto (s≤s"), 349 - 18)                 # 内部节点数（oracle: 349）减去 18 个根
        self.assertEqual(len(re.findall(r"^tree[₀-₉]+ = node ", code, re.M)), 18)
        # 叶子节点数: 逐片写正交性的叶子（leaf）+ 用块的共用表的叶子（lf）= 380; 两种写法每片叶子恰居其一
        perleaf = len(re.findall(r"leaf [12] [0-9]+ A", code))
        shared = len(re.findall(r"\(lf[₀-₉]+ₚ[0-9]+ \(", code))
        self.assertEqual(perleaf + shared, 419)
        self.assertGreater(shared, 0)
        nleaves = {23: 13, 24: 13, 25: 13, 27: 17, 29: 13, 30: 13, 31: 13, 64: 13, 67: 13, 100: 13, 101: 13,
                   33: 24, 37: 39, 38: 39, 51: 24, 71: 61, 73: 61, 79: 24}
        for n in [str(i).translate(sub) for i in want]:
            # 用共用表的块: Sel、o（2·s 条）、lf 齐全; 不用的块没有这三件
            for bn in re.findall(r"^(lf%sₚ([0-9]+) : )" % n, code, re.M):
                k = bn[1]
                ms = re.search(r"^Sel%sₚ%s : Fin (\d+) → Fin 13$" % (n, k), code, re.M)     # 表里 s 个候选编号
                self.assertIsNotNone(ms, (n, k))
                self.assertEqual(len(re.findall(r"^Sel%sₚ%s [^:]" % (n, k), code, re.M)), int(ms.group(1)))
                self.assertEqual(len(re.findall(r"^o%sₚ%s [^:]" % (n, k), code, re.M)), 2 * int(ms.group(1)))   # 每个 (c, 编号) 一条
            self.assertEqual(len(re.findall(r"^orth%sₗ[0-9]+ :" % n, code, re.M)) + len(re.findall(r"^s%sₗ[0-9]+ :" % n, code, re.M)),
                             nleaves[int(n.translate(str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789")))])
        self.assertGreater(code.count("(tab₃ "), 40)
        self.assertGreater(code.count("(tab₂ "), 80)
        # 轨道 5: 规范基 Bc₅ 经 X₅、Y₅ 得到 M41 的 B₅
        self.assertIn("eqBc₅ : ∀ k i j → (mm₃ (mm₃ X₅ (Bc₅ k)) Y₅) i j ≡ (B₅ k i j)", code)
        self.assertEqual(code.count("(transport-mat Bc₅ X₅ Y₅ B₅ eqBc₅ (to-basis Bc₅ "), 8)
        self.assertIn("轨道 28、63 已在 M46", text)
        self.assertIn("其余 18 条（叶子数 133–2663）做法完全相同", text)

    def test_d3_light_trees(self):
        # oracle 子: 15 条轻条目的重放、分块、搬运数据; 与 Agda 件的块数一致
        M = self.mod
        orbits, archive, base, F = M.load_certificate()
        want = {23: (10, 13, 4), 24: (10, 13, 1), 25: (10, 13, 4), 27: (10, 17, 2), 29: (10, 13, 1), 30: (10, 13, 4),
                31: (11, 13, 5), 33: (12, 24, 24), 37: (11, 39, 80), 38: (11, 39, 80), 51: (12, 24, 24),
                64: (12, 13, 3), 67: (12, 13, 3), 71: (12, 61, 48), 73: (12, 61, 48), 79: (13, 24, 16), 100: (13, 13, 1), 101: (13, 13, 1)}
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
        self.assertEqual(tot, [419, 349, 0, 419, 234, 5, 8])
        self.assertEqual(old, [137, 5566])

    def test_d3_heavy_trees(self):
        # oracle 子 续: 18 条重条目的重放、分块、搬运数据; 分册的模块结构（数据 / 树 / 主模块）与叶子的分配
        M = self.mod
        orbits, archive, base, F = M.load_certificate()
        want = {32: (11, 275, 340), 35: (12, 2663, 3789), 36: (12, 2663, 3789), 39: (12, 2236, 2844), 40: (11, 668, 512), 41: (11, 668, 512),
                43: (11, 570, 544), 44: (11, 305, 200), 45: (12, 2317, 2844), 49: (11, 346, 200), 50: (11, 243, 128), 55: (12, 847, 1035),
                58: (12, 631, 576), 60: (12, 201, 243), 65: (12, 1978, 2385), 69: (11, 243, 128), 70: (12, 636, 576), 88: (13, 133, 192)}
        sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
        tot = [0] * 7
        old = [0, 0]
        for idx in M.D3_HEAVY_TREES:
            r = M.d3_tree_transport(orbits, archive, base, F, idx)
            self.assertEqual(r[:3], want[idx], idx)
            self.assertEqual(r[3] + r[4], r[1])
            self.assertEqual(r[5], 13)
            self.assertEqual(r[8:11], (0, 0, 0), idx)
            tot = [a + b for a, b in zip(tot, (r[1], r[2], r[3], r[4], r[5], r[6], r[7]))]
            old = [a + b for a, b in zip(old, r[11:13])]
            n = str(idx).translate(sub)
            base_name = "TensorRankLeaves3Heavy%d" % idx
            bound_, nleaves_ = want[idx][0], want[idx][1]
            main = read(os.path.join(LIN, base_name + "GF3.agda"))
            no_axioms(self, main)
            cmain = strip_comments(main)
            self.assertIn("V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r" % (n, n, bound_), cmain)
            self.assertIn("tree%s : BT 13 %d 3 ω%s (Pos 3) (Out 3) T%s zero ε 13" % (n, bound_, n, n), cmain)
            self.assertIn("bt-sound ω%s (Pos 3) (Out 3) T%s fzero cov%s tree%s r (rank-ix B%s ρ)" % ((n,) * 5), cmain)
            split = nleaves_ > 1000                                        # 叶子数超过 1000 的才拆
            self.assertEqual(os.path.exists(os.path.join(LIN, base_name + "DataGF3.agda")), split, idx)
            parts = sorted(f for f in os.listdir(LIN) if f.startswith(base_name + "Part") and f.endswith(".agda"))
            self.assertEqual(bool(parts), split, idx)
            if not split:
                # 单模块: 写法与轻条目相同, 基、13 个块的 eqA / eqB、每片叶子的定义、树都在这里
                self.assertIn("B%s : Fin 3 → Mat₃" % n, cmain)
                self.assertEqual(len(re.findall(r"^eqB%sₚ[0-9]+ fzero fzero fzero = refl" % n, cmain, re.M)), 13)
                self.assertEqual(len(re.findall(r"^eqA%sₚ[0-9]+ fzero fzero fzero = refl" % n, cmain, re.M)), 13)
                self.assertEqual(len(re.findall(r"^orth%sₗ[0-9]+ :" % n, cmain, re.M)) + len(re.findall(r"^s%sₗ[0-9]+ :" % n, cmain, re.M)), nleaves_)
                self.assertNotIn("sub%s" % n, cmain)
                continue
            # 拆开: 共享数据模块只有基、候选、块; 每片叶子的定义跟着它的子树进了某个树模块; 主模块只有拼接与 V-bound
            data = read(os.path.join(LIN, base_name + "DataGF3.agda"))
            no_axioms(self, data)
            cdata = strip_comments(data)
            self.assertIn("B%s : Fin 3 → Mat₃" % n, cdata)
            self.assertEqual(len(re.findall(r"^eqB%sₚ[0-9]+ fzero fzero fzero = refl" % n, cdata, re.M)), 13)
            self.assertEqual(len(re.findall(r"^eqA%sₚ[0-9]+ fzero fzero fzero = refl" % n, cdata, re.M)), 13)
            self.assertNotIn("orth%s" % n, cdata)
            self.assertNotIn("tree%s" % n, cdata)
            self.assertNotIn("B%s :" % n, cmain)                          # 主模块不重复定义任何数据
            self.assertNotIn("eqA", cmain)
            self.assertNotIn("leaf", cmain.replace("leaf′", ""))
            leaves_in_parts = 0
            defs_in_parts = 0
            for f in parts:
                ptext = read(os.path.join(LIN, f))
                no_axioms(self, ptext)
                cpt = strip_comments(ptext)
                sizes = [int(x) for x in re.findall(r"^-- 子树 [0-9]+: 路径 .*?, ([0-9]+) 片叶子$", ptext, re.M)]
                self.assertTrue(sizes, f)
                self.assertLessEqual(sum(sizes), 1000, f)
                leaves_in_parts += sum(sizes)
                self.assertEqual(len(re.findall(r"^sub%sk[₀-₉]+t[₀-₉]+ : BT 13" % n, cpt, re.M)), len(sizes))
                defs_in_parts += len(re.findall(r"^orth%sₗ[0-9]+ :" % n, cpt, re.M)) + len(re.findall(r"^s%sₗ[0-9]+ :" % n, cpt, re.M))
                self.assertIn("open import Sovereign.Algebra.LinearAlgebra.%sDataGF3" % base_name, cpt)
            self.assertEqual(leaves_in_parts, nleaves_, idx)             # 每片叶子恰属于一个树模块
            self.assertEqual(defs_in_parts, nleaves_, idx)               # 它的定义也恰在那里
            for f in parts:
                self.assertIn("open import Sovereign.Algebra.LinearAlgebra.%s\n" % f[:-5], strip_comments(main))
        self.assertEqual(tot, [17623, 20837, 3262, 14361, 234, 10, 3])
        self.assertEqual(old, [188, 6434])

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

    def test_agda_leaves3degenerate_file_and_signatures(self):
        # M56: d = 3 的 39 条 degenerate 条目; 轨道 19 / 22 已在 M46, 这里不得重做
        self.assertTrue(os.path.exists(AGDA_L3D), AGDA_L3D)
        text = read(AGDA_L3D)
        M = self.mod
        sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
        no_axioms(self, text)
        code = strip_comments(text)
        orbits, archive, base, F = M.load_certificate()
        self.assertEqual(len(M.D3_DEGENERATE), 39)
        self.assertNotIn(19, M.D3_DEGENERATE)
        self.assertNotIn(22, M.D3_DEGENERATE)
        for idx in M.D3_DEGENERATE:
            n = str(idx).translate(sub)
            r = M.d3_degenerate(orbits, F, idx)
            t = str(r[1]).translate(sub)
            self.assertEqual(r[0], r[2])
            self.assertTrue(sig_in(text, "V" + n + "-bound"), "签名缺失: V%s-bound" % n)
            self.assertTrue(sig_in(text, "B" + n), "签名缺失: B%s" % n)
            self.assertIn("V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r" % (n, n, r[0]), code)
            self.assertIn("V%s-bound r ρ = V%s-bound r (transport-mat C%s L̂%s R̂%s B%s eqB%s (restrict-basis B%s A%s C%s eqA%s ρ))"
                          % (n, t, n, n, n, t, n, n, n, n, n), code)
            self.assertEqual(len(re.findall(r"^eqB%s [^:]" % n, code, re.M)), 18)
            self.assertEqual(len(re.findall(r"^eqA%s [^:]" % n, code, re.M)), 18)
            self.assertIn("C%s k = (mm₃ L%s (mm₃ (B%s k) R%s))" % (n, n, t, n), code)
        for n in ("₁₉", "₂₂"):
            self.assertFalse(sig_in(text, "V" + n + "-bound"), "轨道 %s 已在 M46, 不得重做" % n)
        self.assertIn("轨道 19、22 已在 M46", text)

    def test_agda_leaves3flat_file_and_signatures(self):
        # M57: d = 3 的 4 条 flatten 条目, SubMatrix e = 3; 行、列、右逆与 oracle 的贪心选法逐字相同
        self.assertTrue(os.path.exists(AGDA_L3F), AGDA_L3F)
        text = read(AGDA_L3F)
        M = self.mod
        sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")

        def fin(k):
            return "fzero" if k == 0 else "(fsuc " * k + "fzero" + ")" * k

        trit = ("T₀", "T₁", "T₂")
        no_axioms(self, text)
        code = strip_comments(text)
        orbits, archive, base, F = M.load_certificate()
        self.assertEqual(M.D3_FLAT, (18, 21, 26, 42))
        for idx in M.D3_FLAT:
            n = str(idx).translate(sub)
            fe = M.check_flat_entry(orbits, F, idx)
            self.assertEqual((fe[1], fe[3], fe[2]), (3, fe[3], [1, 1, 1]))
            self.assertEqual(fe[3][1], 9)
            self.assertTrue(fe[7])
            self.assertTrue(sig_in(text, "V" + n + "-bound"), "签名缺失: V%s-bound" % n)
            self.assertIn("V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → 9 ≤ r" % (n, n), code)
            self.assertIn("module SM%s = SubMatrix 3 9 (ix B%s) Hm%s read%s row%s col%s C%s cert%s" % ((n,) * 8), code)
            self.assertIn("V%s-bound r ρ = SM%s.bound (rank-ix B%s ρ)" % (n, n, n), code)
            for j, y in enumerate(fe[4]):
                self.assertIn("row%s %s = (%s , %s)" % (n, fin(j), fin(y // 3), fin(y % 3)), code)
            for q, (x, kp, k) in enumerate(fe[5]):
                self.assertIn("col%s %s = (%s , %s , %s)" % (n, fin(q), fin(x), fin(kp), fin(k)), code)
            for q in range(9):
                for jp in range(9):
                    self.assertIn("C%s %s %s = %s" % (n, fin(q), fin(jp), trit[fe[6][q][jp]]), code)
            self.assertEqual(len(re.findall(r"^cert%s [^:]" % n, code, re.M)), 81)

    def test_d3_degenerate_and_flat(self):
        # oracle 丑: 39 条 degenerate 的搬运数据与 4 条 flatten 的子矩阵证书
        M = self.mod
        orbits, archive, base, F = M.load_certificate()
        tgt = {}
        for idx in M.D3_DEGENERATE:
            r = M.d3_degenerate(orbits, F, idx)
            self.assertEqual(r[0], r[2])
            self.assertTrue(r[4] and r[5])
            self.assertEqual(r[6:], (0, 0))
            tgt[(r[1], r[2])] = tgt.get((r[1], r[2]), 0) + 1
        self.assertEqual(sorted(tgt.items()), [((13, 11), 6), ((16, 11), 13), ((17, 12), 20)])
        # 两条已在 M46 的: 目标是轨道 5, 界 9
        for idx in (19, 22):
            r = M.d3_degenerate(orbits, F, idx)
            self.assertEqual(r[:5], (9, 5, 9, False, True))
            self.assertTrue(r[5])
            self.assertEqual(r[6:], (0, 0))
        want_cyc = {18: (3, 9, 3), 21: (3, 9, 6), 26: (3, 9, 6), 42: (3, 9, 9)}
        for idx in M.D3_FLAT:
            fe = M.check_flat_entry(orbits, F, idx)
            self.assertEqual((fe[1], fe[2], fe[3]), (3, [1, 1, 1], want_cyc[idx]))
            self.assertTrue(fe[7])
            self.assertEqual(fe[4], list(range(9)))
            self.assertEqual(len(fe[5]), 9)
            # 负对照: 列改取字典序前 9 列（全在 x = 0 里）时子矩阵降秩
            Fm = M.flat_y([b for b in M.nullspace3(M.rows9_of(F, [q for q in orbits if q["index"] == idx][0]["rows"]), 9)])
            cols_all = [(x, kp, k) for x in range(3) for kp in range(3) for k in range(3)]
            self.assertLess(M.rank3(M.submatrix(Fm, list(range(9)), cols_all[:9]), 9), 9)

    def test_d3_coverage(self):
        # 汇总: 证书里 d = 3 的 84 条的界全部是内核定理（名字在 M46 / M55 / M56 / M57 / M43 与 18 个重条目分册里, 数值与证书逐条相同）
        M = self.mod
        sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
        orbits, archive, base, F = M.load_certificate()
        files = {os.path.basename(p): read(p) for p in (AGDA_LV3, AGDA_L3T, AGDA_L3D, AGDA_L3F, AGDA_FP2)}
        for idx in M.D3_HEAVY_TREES:
            pth = os.path.join(LIN, "TensorRankLeaves3Heavy%dGF3.agda" % idx)
            self.assertTrue(os.path.exists(pth), pth)
            files[os.path.basename(pth)] = read(pth)
        d3 = [o for o in orbits if 9 - len(o["rows"]) == 3]
        self.assertEqual(len(d3), 84)
        kinds = {}
        done = 0
        heavy = []
        for o in d3:
            idx, bound, kind = o["index"], o["rank_lower_bound"], o["kind"]
            kinds[kind] = kinds.get(kind, 0) + 1
            n = str(idx).translate(sub)
            name = {19: ("V₁₉-bound′", "TensorRankLeaves3GF3.agda"), 22: ("V₂₂-bound′", "TensorRankLeaves3GF3.agda"),
                    20: ("V₂₀-bound", "TensorRankForced3bGF3.agda")}.get(idx, ("V%s-bound" % n, None))
            where = [f for f, text in files.items() if sig_in(text, name[0])]
            self.assertTrue(where, (idx, name))                        # 84 条全部有了
            self.assertEqual(len(where), 1, (idx, name, where))
            if name[1] is not None:
                self.assertEqual(where, [name[1]])
            # 轨道 20 的张量写作 T₂₀（= TB B₂₀）; 其余都是 TB B
            tensor = "T₂₀" if idx == 20 else "(TB B%s)" % n
            stmt = "%s : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) %s r → %d ≤ r" % (name[0], tensor, bound)
            code = strip_comments(files[where[0]])
            self.assertTrue(re.search(r"^" + re.escape(stmt) + r"\s*$", code, re.M), (idx, stmt))
            done += 1
        self.assertEqual(kinds, {"backtracking": 38, "degenerate": 41, "flatten": 4, "forced": 1})
        self.assertEqual(done, 84)
        self.assertEqual(heavy, [])

    def test_generated_files_reproducible(self):
        # 生成的 Agda 件与仓库里的生成器逐字节相同（M53 / M55 / M56 / M57; 重条目分册要两分钟, 设 GEN_HEAVY=1 才一并比较）
        M = self.mod
        sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
        tmp = tempfile.mkdtemp()
        light = [str(i) for i in M.D3_LIGHT_TREES]
        jobs = [("gen_m53.py", ["TensorRankPlaneFlatGF3.agda"]),
                ("gen_m55.py", ["TensorRankLeaves3TreeGF3.agda", "TensorRankLeaves3TreeGF3"] + light),
                ("gen_m56.py", ["TensorRankLeaves3DegenerateGF3.agda", "TensorRankLeaves3DegenerateGF3"]),
                ("gen_m57.py", ["TensorRankLeaves3FlatGF3.agda"])]
        if os.environ.get("GEN_HEAVY") == "1":
            jobs += [("gen_m55.py", ["TensorRankLeaves3Heavy%dGF3.agda" % i, "TensorRankLeaves3Heavy%dGF3" % i, str(i)])
                     for i in M.D3_HEAVY_TREES]
        compared = 0
        for script, args in jobs:
            out = os.path.join(tmp, args[0])
            r = subprocess.run([sys.executable, "-I", os.path.join(GEN, script), ROOT, out] + args[1:],
                               capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, (script, r.stderr[-1200:]))
            stem = args[0][:-5]
            names = [f for f in os.listdir(tmp) if f == args[0] or (f.startswith(stem + "Data") or f.startswith(stem + "Part"))
                     and f.endswith(".agda")]
            self.assertIn(args[0], names)
            for f in names:
                with open(os.path.join(tmp, f), "rb") as fh:
                    a = fh.read()
                with open(os.path.join(LIN, f), "rb") as fh:
                    b = fh.read()
                self.assertEqual(a, b, f)
                self.assertGreater(len(b), 0)
                compared += 1
        self.assertGreaterEqual(compared, 4)

    def test_d6_inventory_blocked(self):
        # oracle 寅: d ≥ 6 的 102 条的目标全部落在 d = 4、5（还没进内核）——F-T8c 不能在 d = 4、5 之前做。
        # 2026-11-29: 我先向用户报了「d ≥ 6 约 80 MB、47 分钟」, 只估了体量没查目标在不在内核里; 这个测试把那一步钉住
        M = self.mod
        orbits, archive, base, F = M.load_certificate()
        agg, dtgt, blocked, nent, ncand = M.d6_inventory(orbits, archive, base, F)
        self.assertEqual((nent, blocked), (102, 102))
        # 候选数 = (3^d − 1) / 2; d = 7、8、9 基本是深度 1 的树: 每个候选一片叶子
        self.assertEqual(ncand, {6: 364, 7: 1093, 8: 3280, 9: 9841})
        self.assertEqual({d: (a[0], a[1], a[3], a[6], a[7]) for d, a in agg.items()}, {
            6: (10, 66281, 3720, 3648, 10), 7: (10, 10930, 10930, 10930, 10),
            8: (3, 9840, 9840, 9840, 3), 9: (1, 9841, 9841, 9841, 1)})
        # d = 6 的块里只有 72 个指向已在内核的 d = 2 轨道, 但它们所在的条目另有指向 d = 4、5 的块
        self.assertEqual(agg[6][3] - agg[6][6], 72)
        self.assertEqual(dtgt, (((6, 5, "backtracking", 14), 74), ((7, 6, "backtracking", 15), 4)))
        # 目标的维度严格小于本条的维度: 依赖关系无环, 闭合 d ≥ 6 必须先有 d = 4、5 的界
        tg9, leaves9 = M.entry_targets(orbits, archive, base, F, M.D6_TOP_ENTRY)
        self.assertEqual(leaves9, 9841)
        self.assertEqual(sorted(tg9.values()), [169, 4056, 5616])         # 三片 d = 8 的超平面各挂多少片叶子
        self.assertTrue(all(9 - len(q["rows"]) == 8 for q in orbits if q["index"] in tg9))
        self.assertEqual(tuple(sorted(tg9)), M.D8_ENTRIES)                   # 目标就是 d = 8 的那三条

    def test_d6_dependency_closure(self):
        # oracle 寅: 要闭合 d ≥ 6, 传递地需要 d = 4、5 的哪些条目、多少片回溯叶子（约 35 秒: 重放 141 棵树、636 万片叶子）
        M = self.mod
        orbits, archive, base, F = M.load_certificate()
        need = M.dependency_closure(orbits, archive, base, F)
        blocked45 = {i: v for i, v in need.items() if v[0] in (4, 5)}
        summ = M.closure_summary(blocked45)
        #              条目  叶子       不同叶子子空间  内部节点
        self.assertEqual(summ[(5, "backtracking")], (45, 3876703, 7329, 639110))
        self.assertEqual(summ[(5, "degenerate")], (32, 0, 32, 0))
        self.assertEqual(summ[(4, "backtracking")], (96, 2486497, 4921, 864082))
        self.assertEqual(summ[(4, "degenerate")], (127, 0, 127, 0))
        self.assertEqual(len(summ), 4)
        leaves = sum(v[3] for v in blocked45.values())
        self.assertEqual(leaves, 6363200)
        # 需要的 d = 4、5 的条目的每个目标也在这个集合里（或者维度 ≤ 3）: 闭包是闭的
        dim = {o["index"]: 9 - len(o["rows"]) for o in orbits}
        for i in blocked45:
            tg, nl = M.entry_targets(orbits, archive, base, F, i)
            self.assertEqual(nl, blocked45[i][3])
            self.assertTrue(all(t in blocked45 or dim[t] <= 3 for t in tg), i)
        # 只闭合全空间那一条（d = 9, 界 17）就几乎需要全部: 差 652 片叶子
        need9 = M.dependency_closure(orbits, archive, base, F, 9)
        self.assertEqual(sum(v[3] for v in need9.values() if v[0] in (4, 5)), 6362548)
        big = sorted((v[3] for i, v in blocked45.items() if v[1] == "backtracking"), reverse=True)
        self.assertEqual((big[0], sum(1 for x in big if x >= 100000), sum(1 for x in big if x < 1000)), (724556, 13, 79))
        # 按 PROVEN §三十九 的读数线性外推: 源码约 5.3 GB、编译约 51 小时——按片存数据的做法到 d = 3 为止
        self.assertGreater(leaves * 0.84 / 1e6, 5.0)
        self.assertGreater(leaves * 0.029 / 3600, 50)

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
        self.assertEqual([(p, sum(1 << q for q in pos), t, hb) for (p, pos, _, _, _, t, hb) in tr11[7]],
                         [(p, m, t, hb) for (p, m, t, _, hb) in r11[6]])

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
        # oracle 辛(5): 五个子空间上限制张量的展平秩都低于内核的界; 非零表值 > 0（非空转）
        kernel_bound = {19: 9, 22: 9, 28: 10, 63: 10, 11: 10}
        for idx, want in ((19, (6, 3, (3, 6, 6), 162, 20)), (22, (6, 3, (3, 6, 6), 216, 20)), (28, (6, 3, (3, 9, 6), 324, 23)),
                          (63, (6, 3, (3, 9, 9), 324, 23)), (11, (7, 2, (2, 9, 9), 72, 22))):
            st = M.restricted_tensor_stats(orbits, F, idx)
            self.assertEqual(st, want)
            self.assertGreater(st[3], 0)
            self.assertLess(max(st[2]), kernel_bound[idx])

    # ---- 4. 两轨对账: 检查件里的读数用 Python 复算 ---------------------------

    def test_check_file_readings(self):
        # 检查件 engineering/kernel_checks/CheckMatrix3Subspace.agda: w 的八个生成元、Laderman 里迹为零的首因子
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
        # 检查件 engineering/kernel_checks/CheckMatrix3SliceRank.agda: E₀₀ 的切片是 3 个块各一项
        E00 = e(0, 0)
        rows = M.slice_rows(E00)
        self.assertEqual(sorted(sum(r) for r in rows), [0, 0, 0, 0, 0, 0, 1, 1, 1])
        self.assertEqual(M.O.gf3_rank([tuple(r) for r in rows]), 3)
        self.assertEqual(M.O.gf3_rank([tuple(r) for r in M.slice_rows(I3)]), 9)
        # 检查件 engineering/kernel_checks/CheckMatrix3F27.agda: 内核归约出的 N = 1; 逐个指出是哪一项
        # 落在 W 里的是第 15 项: 首因子 000201200 = 2·E₁₀ + E₁₂ + 2·E₂₀（实测; 我先猜的是第 6 项）
        self.assertEqual([k for k, u in enumerate(first) if M.in_W(u)], [15])
        self.assertEqual("".join(map(str, first[15])), "000201200")
        self.assertEqual(M.eqs(I3), (0, 0, 2))                       # I₃ 不在 W 里（第三条方程）
        self.assertEqual([M.eqs(M.w_gen(sv)) for sv in range(6)], [(0, 0, 0)] * 6)
        self.assertEqual(M.w_gen(0), (1, 0, 0, 0, 0, 0, 1, 0, 2))      # E₀₀ + E₂₀ − E₂₂
        # 检查件 engineering/kernel_checks/CheckTensorRankForced3.agda 的读数: T₅ (δ₀) (2,0) (1,0) = 1; 初等机制给 4, 强制积给 9
        self.assertEqual(M.t5(0, (2, 0), (1, 0)), 1)
        self.assertEqual(M.t5(0, (2, 0), (2, 0)), 0)                      # [b = k] 把它挡掉
        self.assertEqual(M.V5[0], (0, 0, 0, 0, 0, 1, 0, 2, 0))             # E₁₂ + 2·E₂₁
        self.assertEqual(M.V5[1], (0, 0, 0, 0, 0, 0, 0, 0, 1))             # E₂₂
        self.assertEqual(M.residual_closed(0, 2, 0, 0, [[0] * 3 for _ in range(3)]), 0)   # E = 0: (2,0) 处 T₅ 为 0
        self.assertEqual(M.residual_closed(0, 2, 0, 0, [[1] * 3 for _ in range(3)]), 2)   # −E = 2
        self.assertEqual(M.residual_closed(1, 2, 0, 0, [[1] * 3 for _ in range(3)]), 1)   # x = 1 处不受未知量影响
        # 检查件 engineering/kernel_checks/CheckTensorRankForced3b.agda 的读数: T₂₀ (δ₀) (0,0) (2,0) = 2; 初等机制给 5, 强制积给 12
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
        # 检查件 engineering/kernel_checks/CheckTensorRankForcedExact.agda 的读数: 第 0 项 (块 0, 列 0) 的三个因子
        terms = M.terms_from_pieces(M.PIECES20, 3)
        self.assertEqual(terms[0], ((1, 0, 0), M.H.eye(2, 0), M.H.eye(1, 0)))      # c₀ ⊗ [a = 2][b = 0] ⊗ [k′ = 1][k = 0]
        self.assertEqual(terms[3], ((2, 0, 0), M.H.eye(0, 0), M.H.eye(2, 0)))      # 2c₀ ⊗ [a = 0][b = 0] ⊗ [k′ = 2][k = 0]
        self.assertEqual(M.terms_from_pieces(M.PIECES5, 2)[0], ((1, 0), M.H.eye(2, 0), M.H.eye(1, 0)))
        # 项的次序: 块为外层循环、列为内层（我先把期望写成按列为外层, 程序读数否掉）
        self.assertEqual([sum(a) for a, _, _ in terms], [1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1])
        self.assertEqual([a for a, _, _ in terms[3:6]], [(2, 0, 0)] * 3)


if __name__ == "__main__":
    unittest.main()
