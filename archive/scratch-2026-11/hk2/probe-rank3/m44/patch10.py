import os
ROOT = '/Users/zesheng/work/discrete-mathematics'


def rw(path, pairs):
    s = open(path, encoding='utf-8').read()
    n0 = len(s.encode('utf-8'))
    for a, b in pairs:
        assert s.count(a) == 1, (os.path.basename(path), a[:50], s.count(a))
        s = s.replace(a, b)
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(s)
    print('%s: %d → %d 字节' % (os.path.basename(path), n0, len(s.encode('utf-8'))))


# M43 的生成器（文件头的诚实边界）
rw('/tmp/hk2/probe-rank3/m43/gen_m43.py', [(
    "--   · 12 不是这个张量的真实秩的断言 [直觉·未验证]: 证书的界是下界, 我没有算过 T₂₀ 的真实秩。\n",
    "--   · 12 恰是 T₂₀ 的真实秩: 本件只给下界; 12 项分解与精确性见 M44 的 ★★ T₂₀-min（TensorRankForcedExactGF3, 2026-11-29 补）。\n")])
# M41 的文件头（已提交文件, 只改这一行注释）
rw(os.path.join(ROOT, 'src/Sovereign/Algebra/LinearAlgebra/TensorRankForced3GF3.agda'), [(
    "--   · 9 不是这个张量的真实秩的断言 [直觉·未验证]: 证书的界是下界, 我没有算过 T₅ 的真实秩。\n",
    "--   · 9 恰是 T₅ 的真实秩: 本件只给下界; 9 项分解与精确性见 M44 的 ★★ T₅-min（TensorRankForcedExactGF3, 2026-11-29 补）。\n")])
# 测试里对这两句的断言
rw(os.path.join(ROOT, 'engineering/tests/test_oracle_matrix_subspace_gf3.py'), [
    ('        self.assertIn("12 不是这个张量的真实秩的断言 [直觉·未验证]", text)\n',
     '        self.assertIn("12 恰是 T₂₀ 的真实秩", text)              # 2026-11-29: 真实秩已算出并进内核（M44）\n'),
    ('        self.assertIn("9 不是这个张量的真实秩的断言 [直觉·未验证]", text)\n',
     '        self.assertIn("9 恰是 T₅ 的真实秩", text)                 # 2026-11-29: 真实秩已算出并进内核（M44）\n'),
])
