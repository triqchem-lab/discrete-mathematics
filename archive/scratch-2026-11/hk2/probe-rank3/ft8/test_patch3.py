p = 'engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
n0 = len(s)
a = """    def test_flat_entries(self):
        # oracle 癸: 十条 flatten 条目的数值与负对照
"""
assert s.count(a) == 1
new = r'''    def test_d3_coverage(self):
        # 汇总: 证书里 d = 3 的 84 条里 63 条的界是内核定理（名字在下面五个模块里, 数值与证书逐条相同）, 21 条回溯重条目没有做
        M = self.mod
        sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
        orbits, archive, base, F = M.load_certificate()
        files = {os.path.basename(p): read(p) for p in (AGDA_LV3, AGDA_L3T, AGDA_L3D, AGDA_L3F, AGDA_FP2)}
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
            if kind == "backtracking" and not where:
                heavy.append((idx, bound))
                continue
            self.assertEqual(len(where), 1, (idx, name, where))
            self.assertEqual(name[1], where[0] if name[1] is None else name[1])
            stmt = "%s : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r" % (name[0], n, bound) \
                if idx not in (19, 22) else "%s : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r" % (name[0], n, bound)
            code = strip_comments(files[where[0]])
            self.assertTrue(re.search(r"^" + re.escape(stmt) + r"\s*$", code, re.M), (idx, stmt))
            done += 1
        self.assertEqual(kinds, {"backtracking": 38, "degenerate": 41, "flatten": 4, "forced": 1})
        self.assertEqual(done, 63)
        self.assertEqual(sorted(heavy), [(31, 11), (32, 11), (35, 12), (36, 12), (39, 12), (40, 11), (41, 11), (43, 11), (44, 11), (45, 12),
                                         (49, 11), (50, 11), (55, 12), (58, 12), (60, 12), (64, 12), (65, 12), (67, 12), (69, 11), (70, 12), (88, 13)])

'''
s = s.replace(a, new + a)
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert s2 == s
print('测试文件: %d → %d 字符' % (n0, len(s2)))
