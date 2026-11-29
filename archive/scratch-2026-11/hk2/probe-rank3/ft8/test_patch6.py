#!/usr/bin/env python3
# 测试文件: 重条目分册的结构（单模块 / 拆成 共享数据 + 树模块 + 主模块）。
p = '/Users/zesheng/work/discrete-mathematics/engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()


def rep(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a[:80])
    s = s.replace(a, b)


a = s.index("            n = str(idx).translate(sub)\n            base_name = \"TensorRankLeaves3Heavy%d\" % idx\n")
b = s.index("        self.assertEqual(tot, [17623, 20837, 3262, 14361, 234, 10, 3])")
new = r'''            n = str(idx).translate(sub)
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
'''
s = s[:a] + new + s[b:]
rep("""             每条 = 数据模块 + 若干树模块（每个 ≤ 1200 片叶子）+ 主模块（★★ V-bound）; 拆开是为了编译的峰值内存
""", """             叶子数 ≤ 1000 的 10 条单独一个模块（写法同轻条目）; 其余 8 条 = 共享数据 + 若干树模块（每个 ≤ 1000 片叶子, 带自己叶子的定义）
             + 主模块（★★ V-bound）; 拆开是为了编译的峰值内存（全库门禁默认 8 路并行）
""")
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert s2 == s
print('测试文件已改, %d 字符' % len(s))
