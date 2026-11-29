#!/usr/bin/env python3
p = 'engineering/tests/test_oracle_matrix_hyperplane_gf3.py'
s = open(p, encoding='utf-8').read()
pairs = [
 # 正则里的半角括号 → 全角（oracle 的打印用的是全角）
 ('（最大 (\\d+), (\\d+) \\+ 10 = (\\d+) ≤ 23\\); "', '（最大 (\\d+), (\\d+) \\+ 10 = (\\d+) ≤ 23）; "'),
 # 清掉两行无意义的残留
 ("                    if M.SL(A, y, z) != (M.ent(A, z[0], y[0]) if y[1] == z[1] and False else 0) + 0:\n"
  "                        pass\n", ""),
]
for old, new in pairs:
    assert s.count(old) == 1, (old[:50], s.count(old))
    s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
