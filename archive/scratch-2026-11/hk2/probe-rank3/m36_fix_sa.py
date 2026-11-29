#!/usr/bin/env python3
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
old = "  Sa y z = trans (cong (λ v → (S ν y z) ⊕ (T₂ ⊗ v)) (S≡ y z)) (⊕T₂ (S ν y z))\n"
new = "  Sa y z = trans (cong (λ v → (S ν y z) ⊕ (T₂ ⊗ v)) (sym (S≡ y z))) (⊕T₂ (S ν y z))\n"
assert s.count(old) == 1, s.count(old)
s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
