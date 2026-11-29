#!/usr/bin/env python3
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
old = "sumFin (λ j → (sb s j y) ⊗ (sc s j z))) (sym e) (body y z)))\n"
new = "sumFin (λ j → (sb s j y) ⊗ (sc s j z))) e (body y z)))\n"
assert s.count(old) == 1, s.count(old)
s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('fixed')
