#!/usr/bin/env python3
# M36 步骤 A 修括号: 两个求解器行的结尾 c)) → c)
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
pairs = [
 ("refl (A i j) (δc j a) (δc i k') c))\n", "refl (A i j) (δc j a) (δc i k') c)\n"),
 ("refl (A i a) (δc i k') c))\n", "refl (A i a) (δc i k') c)\n"),
]
for old, new in pairs:
    assert s.count(old) == 1, (old, s.count(old))
    s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
