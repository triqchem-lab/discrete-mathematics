TAIL = r'''rep("""        self.assertEqual(M.residual_closed(1, 2, 0, 0, [[1] * 3 for _ in range(3)]), 1)   # x = 1 处不受未知量影响
""", """        self.assertEqual(M.residual_closed(1, 2, 0, 0, [[1] * 3 for _ in range(3)]), 1)   # x = 1 处不受未知量影响
        # 检查件 ~/work/checks/CheckTensorRankForced3b.agda 的读数: T₂₀ (δ₀) (0,0) (2,0) = 2; 初等机制给 5, 强制积给 12
        # （y = (a, b) 的 a 是 A 的列、z = (k′, k) 的 k′ 是 A 的行 —— 我第一次把取 2 的位置写成了 y = (2,0), 程序算出是 0）
        self.assertEqual(M.t20(0, (0, 0), (2, 0)), 2)
        self.assertEqual(M.t20(0, (2, 0), (2, 0)), 0)                     # (行 2, 列 2) 上 B₂₀ 0 为 0
        self.assertEqual(M.t20(0, (2, 0), (1, 0)), 1)                     # E₁₂: 行 1, 列 2
        self.assertEqual(M.t20(0, (2, 1), (1, 0)), 0)                     # [b = k] 把它挡掉
        self.assertEqual(M.V20[0], (0, 0, 0, 0, 0, 1, 2, 0, 0))             # E₁₂ + 2·E₂₀
        # 闭式的逐点读数（程序算出后回填）: E = 0 时 (x, a, b) = (0, 2, 1) 处是 [b = k]·m(2, 0) = 0;
        # E 全 1 时强制项带因子 [a = 2][x = 0] 而**不带** [b = k]: (0, 2, 1) 处三个 k 都是 2; x = 1、2 处不受 E 影响
        Z = [[0] * 3 for _ in range(3)]
        O = [[1] * 3 for _ in range(3)]
        self.assertEqual(M.residual_closed20(0, 2, 1, Z), [0, 0, 0])
        self.assertEqual(M.residual_closed20(0, 2, 1, O), [2, 2, 2])
        self.assertEqual(M.residual_closed20(2, 2, 1, O), [0, 1, 0])
        self.assertEqual(M.residual_closed20(1, 1, 1, O), [0, 1, 0])
""")
with open(P, 'w', encoding='utf-8') as fh:
    fh.write(s)
print('tests: %d → %d 字节' % (n0, len(s.encode('utf-8'))))
'''
p = '/tmp/hk2/probe-rank3/m43/test_edit.py'
L = open(p, encoding='utf-8').read().split('\n')
i = next(k for k, l in enumerate(L) if l.startswith('rep("""        self.assertEqual(M.residual_closed(1, 2, 0, 0'))
head = '\n'.join(L[:i])
s = head + '\n' + TAIL
compile(s, 't', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('test_edit.py rebuilt; lines', s.count('\n') + 1)
