#!/usr/bin/env python3
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
old = "  Db₀ a b c d y z = sym (⊗-distribʳ-⊕ a (T₂ ⊗ b) ((c y) ⊗ (d z)))\n"
new = ("  Db₀ a b c d y z =\n"
       "    sym (trans (⊗-distribʳ-⊕ a (T₂ ⊗ b) ((c y) ⊗ (d z)))\n"
       "              (cong (λ v → (a ⊗ ((c y) ⊗ (d z))) ⊕ v) (⊗-assoc T₂ b ((c y) ⊗ (d z)))))\n")
assert s.count(old) == 1, s.count(old)
s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
