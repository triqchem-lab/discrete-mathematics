#!/usr/bin/env python3
# 测试文件: 加可复现性测试（用仓库里的生成器重新生成, 逐字节比较）。
p = '/Users/zesheng/work/discrete-mathematics/engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()


def rep(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a[:80])
    s = s.replace(a, b)


rep("import importlib.util\nimport io\nimport os\nimport re\nimport sys\nimport unittest\n",
    "import importlib.util\nimport io\nimport os\nimport re\nimport subprocess\nimport sys\nimport tempfile\nimport unittest\n")
rep("AGDA_L3F = os.path.join(LIN, \"TensorRankLeaves3FlatGF3.agda\")\n",
    "AGDA_L3F = os.path.join(LIN, \"TensorRankLeaves3FlatGF3.agda\")\nGEN = os.path.join(ROOT, \"engineering\", \"gen_tensor_rank_leaves\")\n")
rep("""    def test_flat_entries(self):
        # oracle 癸: 十条 flatten 条目的数值与负对照
""", r'''    def test_generated_files_reproducible(self):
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

    def test_flat_entries(self):
        # oracle 癸: 十条 flatten 条目的数值与负对照
''')
rep("""  · 检查件 : ~/work/checks/CheckTensorRankTransport.agda（M49 增补 / M54 / M55）、
             ~/work/checks/CheckTensorRankLeaves3Rest.agda（M56 / M57）、""",
    """  · 生成器 : engineering/gen_tensor_rank_leaves/（gen_m53 / gen_m55 + m55_emit / gen_m56 / gen_m57 / build_heavy.sh）
  · 检查件 : ~/work/checks/CheckTensorRankTransport.agda（M49 增补 / M54 / M55）、
             ~/work/checks/CheckTensorRankLeaves3Rest.agda（M56 / M57）、~/work/checks/CheckTensorRankLeaves3Heavy.agda（重条目分册）、""")
rep("""             叶子数 ≤ 1000 的 13 条单独一个模块（写法同轻条目）; 其余 5 条 = 共享数据 + 若干树模块（每个 ≤ 1000 片叶子, 带自己叶子的定义）
             + 主模块（★★ V-bound）; 拆开是为了编译的峰值内存（全库门禁默认 8 路并行）
""", """             叶子数 ≤ 1000 的 13 条单独一个模块（写法同轻条目）; 其余 5 条 = 共享数据 + 3 个树模块（每个 ≤ 1000 片叶子, 带自己叶子的定义）
             + 主模块（★★ V-bound）; 拆开是为了编译的峰值内存（全库门禁默认 8 路并行）
  · 检查件 : ~/work/checks/CheckTensorRankLeaves3Heavy.agda（重条目分册）
""")
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert s2 == s
print('测试文件已改, %d 字符' % len(s))
