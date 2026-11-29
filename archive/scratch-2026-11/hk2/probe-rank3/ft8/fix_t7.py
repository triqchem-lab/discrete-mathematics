p = '/Users/zesheng/work/discrete-mathematics/engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ('        self.assertIn("line-bound≡ {d} B A {r} ρ = …", code) if False else None\n', ''),
 ('        self.assertIn("line-bound B A ρ = SL-sum-rank {A = par B (A fzero)} {m = r} (record", code)\n',
  '        self.assertIn("line-bound {d} B A {r} ρ = SL-sum-rank {A = par B (A fzero)} {m = r} (record", code)\n'),
 ('            self.assertEqual(len(re.findall(r"^M%sₗ[0-9]+-inj [^=]*=" % n, code, re.M)), sum(x * x for x in pops))\n',
  '            # M-inj 的子句: 对角上是 refl, 其余是空模式（都各占一行）\n            self.assertEqual(len(re.findall(r"^M%sₗ[0-9]+-inj (?!∀)" % n, code, re.M)), sum(x * x for x in pops))\n'),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
i = s.index("        self.assertEqual([(p, m, t, hb) for (p, m, _, _, hb, t, _) in tr11[7]] if False else")
k = s.index("\n\n", i)
s = s[:i] + ("        self.assertEqual([(p, sum(1 << q for q in pos), t, hb) for (p, pos, _, _, _, t, hb) in tr11[7]],\n"
             "                         [(p, m, t, hb) for (p, m, t, _, hb) in r11[6]])") + s[k:]
open(p, 'w', encoding='utf-8').write(s)
compile(s, 'x', 'exec')
print('ok')
