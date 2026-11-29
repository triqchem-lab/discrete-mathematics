p = 'engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
n0 = len(s)
a = """            where = [f for f, text in files.items() if sig_in(text, name[0])]
            if kind == "backtracking" and not where:
                heavy.append((idx, bound))
                continue
            self.assertEqual(len(where), 1, (idx, name, where))
            self.assertEqual(name[1], where[0] if name[1] is None else name[1])
            stmt = "%s : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r" % (name[0], n, bound) \\
                if idx not in (19, 22) else "%s : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r" % (name[0], n, bound)
            code = strip_comments(files[where[0]])
"""
assert s.count(a) == 1
s = s.replace(a, """            where = [f for f, text in files.items() if sig_in(text, name[0])]
            if kind == "backtracking" and not where:
                heavy.append((idx, bound))
                continue
            self.assertEqual(len(where), 1, (idx, name, where))
            if name[1] is not None:
                self.assertEqual(where, [name[1]])
            # 轨道 20 的张量写作 T₂₀（= TB B₂₀）; 其余都是 TB B
            tensor = "T₂₀" if idx == 20 else "(TB B%s)" % n
            stmt = "%s : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) %s r → %d ≤ r" % (name[0], tensor, bound)
            code = strip_comments(files[where[0]])
""")
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert s2 == s
print('测试文件: %d → %d 字符' % (n0, len(s2)))
