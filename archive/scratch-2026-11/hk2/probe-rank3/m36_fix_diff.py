#!/usr/bin/env python3
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
old = "  diff = trans (cong (λ s → (ν p q) ⊕ s) (sym (neg≡T₂⊗ (ν' p q)))) (zν₀ (p , q))\n"
new = "  diff = trans (cong (λ s → (ν p q) ⊕ s) (neg≡T₂⊗ (ν' p q))) (zν₀ (p , q))\n"
assert s.count(old) == 1, s.count(old)
s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
