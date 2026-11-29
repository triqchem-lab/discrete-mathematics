#!/usr/bin/env python3
# 定点替换: sub1.py 文件 '旧串文件' '新串文件' —— 旧串在目标文件里必须恰好出现一次
import sys
p, fo, fn = sys.argv[1], sys.argv[2], sys.argv[3]
old = open(fo, encoding='utf-8').read()
new = open(fn, encoding='utf-8').read()
if old.endswith('\n') and not new.endswith('\n'):
    new += '\n'
s = open(p, encoding='utf-8').read()
assert s.count(old) == 1, ('count', s.count(old))
s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
