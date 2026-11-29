#!/usr/bin/env python3
# 测试文件: 轻条目 18 条（补 31 / 64 / 67）, 覆盖测试改成 84 / 84, 加重条目分册的测试。
p = '/Users/zesheng/work/discrete-mathematics/engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()


def rep(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a[:80])
    s = s.replace(a, b)


rep("""        want = {23: 10, 24: 10, 25: 10, 27: 10, 29: 10, 30: 10, 33: 12, 37: 11, 38: 11, 51: 12, 71: 12, 73: 12, 79: 13, 100: 13, 101: 13}
        self.assertEqual(dict(zip(M.D3_LIGHT_TREES, [want[i] for i in M.D3_LIGHT_TREES])), want)
""", """        want = {23: 10, 24: 10, 25: 10, 27: 10, 29: 10, 30: 10, 31: 11, 33: 12, 37: 11, 38: 11, 51: 12, 64: 12, 67: 12,
                71: 12, 73: 12, 79: 13, 100: 13, 101: 13}
        self.assertEqual(dict(zip(M.D3_LIGHT_TREES, [want[i] for i in M.D3_LIGHT_TREES])), want)
        self.assertEqual(len(M.D3_LIGHT_TREES), 18)
""")
rep("""        self.assertEqual(len(re.findall(r"leaf [12] [0-9]+ A", code)) + len(re.findall(r"\\(lf[₀-₉]+ₚ[0-9]+ \\(", code)) if False else perleaf + shared, 380)
""", """        self.assertEqual(perleaf + shared, 419)
""") if False else None
rep("""        self.assertEqual(perleaf + shared, 380)
        self.assertGreater(shared, 0)
        nleaves = {23: 13, 24: 13, 25: 13, 27: 17, 29: 13, 30: 13, 100: 13, 101: 13, 33: 24, 37: 39, 38: 39, 51: 24, 71: 61, 73: 61, 79: 24}
""", """        self.assertEqual(perleaf + shared, 419)
        self.assertGreater(shared, 0)
        nleaves = {23: 13, 24: 13, 25: 13, 27: 17, 29: 13, 30: 13, 31: 13, 64: 13, 67: 13, 100: 13, 101: 13,
                   33: 24, 37: 39, 38: 39, 51: 24, 71: 61, 73: 61, 79: 24}
""")
rep("""        self.assertIn("轨道 28、63 已在 M46", text)
        self.assertIn("其余 21 条未做", text)
""", """        self.assertIn("轨道 28、63 已在 M46", text)
        self.assertIn("其余 18 条（叶子数 133–2663）做法完全相同", text)
""")
rep("""        want = {23: (10, 13, 4), 24: (10, 13, 1), 25: (10, 13, 4), 27: (10, 17, 2), 29: (10, 13, 1), 30: (10, 13, 4),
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
""", """        want = {23: (10, 13, 4), 24: (10, 13, 1), 25: (10, 13, 4), 27: (10, 17, 2), 29: (10, 13, 1), 30: (10, 13, 4),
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
            # 分册: 主模块给出 V-bound 与 tree; 数据模块给基、候选、13 个块的 eqA / eqB; 树模块每个 ≤ 1200 片叶子, 合起来恰是全部叶子
            main = read(os.path.join(LIN, base_name + "GF3.agda"))
            data = read(os.path.join(LIN, base_name + "DataGF3.agda"))
            no_axioms(self, main)
            no_axioms(self, data)
            cmain, cdata = strip_comments(main), strip_comments(data)
            self.assertIn("V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r" % (n, n, want[idx][0]), cmain)
            self.assertIn("tree%s : BT 13 %d 3 ω%s (Pos 3) (Out 3) T%s zero ε 13" % (n, want[idx][0], n, n), cmain)
            self.assertIn("bt-sound ω%s (Pos 3) (Out 3) T%s fzero cov%s tree%s r (rank-ix B%s ρ)" % ((n,) * 5), cmain)
            self.assertNotIn("leaf", cmain.split("tree%s =" % n)[0].replace("leaf′", ""))      # 主模块里没有叶子, 只有拼接
            self.assertEqual(len(re.findall(r"^eqB%sₚ[0-9]+ fzero fzero fzero = refl" % n, cdata, re.M)), 13)
            self.assertEqual(len(re.findall(r"^eqA%sₚ[0-9]+ fzero fzero fzero = refl" % n, cdata, re.M)), 13)
            self.assertIn("B%s : Fin 3 → Mat₃" % n, cdata)
            parts = sorted(f for f in os.listdir(LIN) if f.startswith(base_name + "Part") and f.endswith(".agda"))
            self.assertTrue(parts, idx)
            leaves_in_parts = 0
            for f in parts:
                ptext = read(os.path.join(LIN, f))
                no_axioms(self, ptext)
                sizes = [int(x) for x in re.findall(r"^-- 子树 [0-9]+: 路径 .*?, ([0-9]+) 片叶子$", ptext, re.M)]
                self.assertTrue(sizes, f)
                self.assertLessEqual(sum(sizes), 1200, f)
                leaves_in_parts += sum(sizes)
                self.assertEqual(len(re.findall(r"^sub%sk[₀-₉]+t[₀-₉]+ : BT 13" % n, strip_comments(ptext), re.M)), len(sizes))
            self.assertEqual(leaves_in_parts, want[idx][1], idx)
        self.assertEqual(tot, [17623, 20837, 3262, 14361, 234, 10, 3])
        self.assertEqual(old, [188, 6434])
""")
rep("""            if kind == "backtracking" and not where:
                heavy.append((idx, bound))
                continue
""", """            self.assertTrue(where, (idx, name))                        # 84 条全部有了
""")
rep("""        self.assertEqual(kinds, {"backtracking": 38, "degenerate": 41, "flatten": 4, "forced": 1})
        self.assertEqual(done, 63)
        self.assertEqual(sorted(heavy), [(31, 11), (32, 11), (35, 12), (36, 12), (39, 12), (40, 11), (41, 11), (43, 11), (44, 11), (45, 12),
                                         (49, 11), (50, 11), (55, 12), (58, 12), (60, 12), (64, 12), (65, 12), (67, 12), (69, 11), (70, 12), (88, 13)])
""", """        self.assertEqual(kinds, {"backtracking": 38, "degenerate": 41, "flatten": 4, "forced": 1})
        self.assertEqual(done, 84)
        self.assertEqual(heavy, [])
""")
rep("""        # 汇总: 证书里 d = 3 的 84 条里 63 条的界是内核定理（名字在下面五个模块里, 数值与证书逐条相同）, 21 条回溯重条目没有做
        M = self.mod
        sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
        orbits, archive, base, F = M.load_certificate()
        files = {os.path.basename(p): read(p) for p in (AGDA_LV3, AGDA_L3T, AGDA_L3D, AGDA_L3F, AGDA_FP2)}
""", """        # 汇总: 证书里 d = 3 的 84 条的界全部是内核定理（名字在 M46 / M55 / M56 / M57 / M43 与 18 个重条目分册里, 数值与证书逐条相同）
        M = self.mod
        sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
        orbits, archive, base, F = M.load_certificate()
        files = {os.path.basename(p): read(p) for p in (AGDA_LV3, AGDA_L3T, AGDA_L3D, AGDA_L3F, AGDA_FP2)}
        for idx in M.D3_HEAVY_TREES:
            pth = os.path.join(LIN, "TensorRankLeaves3Heavy%dGF3.agda" % idx)
            self.assertTrue(os.path.exists(pth), pth)
            files[os.path.basename(pth)] = read(pth)
""")
rep("""             证书 d = 3 的 39 条 degenerate 条目（另 2 条轨道 19 / 22 在 M46）: 目标轨道 13 / 16 / 17, 界 11 / 11 / 12: ★★ V-bound
""", """             证书 d = 3 的 39 条 degenerate 条目（另 2 条轨道 19 / 22 在 M46）: 目标轨道 13 / 16 / 17, 界 11 / 11 / 12: ★★ V-bound
  · Agda   : src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3Heavy<轨道>{Data,Part<k>,}GF3.agda（M55 的重条目分册; 生成器）
             证书 d = 3 的 18 条回溯重条目（轨道 32 / 35 / 36 / 39 / 40 / 41 / 43 / 44 / 45 / 49 / 50 / 55 / 58 / 60 / 65 / 69 / 70 / 88）:
             每条 = 数据模块 + 若干树模块（每个 ≤ 1200 片叶子）+ 主模块（★★ V-bound）; 拆开是为了编译的峰值内存
""")
rep("""     d = 3 的 39 条 degenerate: 加的约束独立、搬来的基张成超平面、两条矩阵等式成立; d = 3 的 4 条 flatten: 沿 y 的展平秩 = 9 = 界, 子矩阵可逆。""",
    """     d = 3 的 39 条 degenerate: 加的约束独立、搬来的基张成超平面、两条矩阵等式成立; d = 3 的 4 条 flatten: 沿 y 的展平秩 = 9 = 界, 子矩阵可逆;
     d = 3 的 18 条回溯重条目: 同样的逐块核对, 树模块里叶子的分配合起来恰是全部叶子。**证书里 d = 3 的 84 条全部是内核定理**。""")
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert s2 == s
print('测试文件已改, %d 字符' % len(s))
