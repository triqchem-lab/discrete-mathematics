#!/usr/bin/env python3
p = 'engineering/tests/test_oracle_matrix_hyperplane_gf3.py'
s = open(p, encoding='utf-8').read()
old = 'r"(\\d+) 组 .* 的失配 (\\d+) 个; 转置负对照失配 (\\d+) 个; "'
new = 'r"(\\d+) 组 .*的失配 (\\d+) 个; 转置负对照失配 (\\d+) 个; "'
assert s.count(old) == 1, s.count(old)
s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
