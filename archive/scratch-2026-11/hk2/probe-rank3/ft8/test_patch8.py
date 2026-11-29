#!/usr/bin/env python3
# 测试文件: 加 F-T8c 的依赖盘点测试（d ≥ 6 的 102 条全部被 d = 4、5 挡住）。
p = '/Users/zesheng/work/discrete-mathematics/engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()


def rep(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a[:80])
    s = s.replace(a, b)


rep("""    def test_flat_entries(self):
        # oracle 癸: 十条 flatten 条目的数值与负对照
""", r'''    def test_d6_inventory_blocked(self):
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
        self.assertEqual(sorted(tg9.values()), [3280, 3280, 3281])
        self.assertTrue(all(9 - len(q["rows"]) == 8 for q in orbits if q["index"] in tg9))
        self.assertEqual(sorted(tg9), M.D8_ENTRIES)

    def test_flat_entries(self):
        # oracle 癸: 十条 flatten 条目的数值与负对照
''')
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert s2 == s
print('测试文件已改, %d 字符' % len(s))
