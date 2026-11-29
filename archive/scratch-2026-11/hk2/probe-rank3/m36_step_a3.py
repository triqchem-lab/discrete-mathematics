#!/usr/bin/env python3
# M36 步骤 A 修括号: SL-outer 末行补一个右括号
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
old = "(sumFin-δ (λ i → (A i a) ⊗ c) k'))\n"
new = "(sumFin-δ (λ i → (A i a) ⊗ c) k')))\n"
assert s.count(old) == 1, s.count(old)
s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
