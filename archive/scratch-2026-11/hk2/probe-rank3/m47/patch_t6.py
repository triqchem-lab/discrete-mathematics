p = '/Users/zesheng/work/discrete-mathematics/engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
a = '''        self.assertEqual(r11[10], 9)                                 # 负对照: 链截到深度 6, 6 + 3 = 9 < 10
'''
assert s.count(a) == 1
b = a + '''        # oracle 辛(5): 五个子空间上限制张量的展平秩都低于内核的界; 非零表值 > 0（非空转）
        kernel_bound = {19: 9, 22: 9, 28: 10, 63: 10, 11: 10}
        for idx, want in ((19, (6, 3, (3, 6, 6), 162, 20)), (22, (6, 3, (3, 6, 6), 216, 20)), (28, (6, 3, (3, 9, 6), 324, 23)),
                          (63, (6, 3, (3, 9, 9), 324, 23)), (11, (7, 2, (2, 9, 9), 72, 22))):
            st = M.restricted_tensor_stats(orbits, F, idx)
            self.assertEqual(st, want)
            self.assertGreater(st[3], 0)
            self.assertLess(max(st[2]), kernel_bound[idx])
'''
s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
