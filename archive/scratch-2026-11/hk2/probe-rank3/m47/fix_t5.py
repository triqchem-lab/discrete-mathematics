p = '/Users/zesheng/work/discrete-mathematics/engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ('''        # 每个超平面一张 3×3 证书: 13 × 27 条 refl
        for n in ("₂₈", "₆₃"):
            self.assertEqual(code.count("cert%s " % n), 13 * 27 + 1, n)
''',
  '''        # 每个超平面一张 3×3 证书: 13 × 27 条 refl 子句
        for n in ("₂₈", "₆₃"):
            self.assertEqual(len(re.findall(r"^cert%s [^=]*= refl$" % n, code, re.M)), 13 * 27, n)
            self.assertEqual(len(re.findall(r"^orth%s [^=]*= refl$" % n, code, re.M)), 13 * 2, n)
'''),
 ('''        self.assertEqual(code.count(" = refl"), 3 * (81 + 27) + 9 + 6 + 6 + 7 + 7 + 3 + 2)   # read 81×3, cert 27×3, tl-eq 9, 其余逐条数出
''',
  '''        # 闭项子句: read 81×3, cert 27×3, tl-eq 9（都是逐点的读数）
        for n in ("₁", "₂", "₃"):
            self.assertEqual(len(re.findall(r"^read%s fzero [^=]*= refl$" % n, code, re.M)), 81, n)
            self.assertEqual(len(re.findall(r"^cert%s [^=]*= refl$" % n, code, re.M)), 27, n)
        self.assertEqual(len(re.findall(r"^tl-eq [^=]*= refl$", code, re.M)), 9)
'''),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
