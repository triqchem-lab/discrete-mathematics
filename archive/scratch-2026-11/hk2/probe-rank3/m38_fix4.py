#!/usr/bin/env python3
import sys
p = sys.argv[1]
L = open(p, encoding='utf-8').read().split('\n')
i = next(k for k, l in enumerate(L) if l.startswith('                      (trans (cong (λ v → v ⊕ sumFin'))
assert L[i].rstrip().endswith('(sc′ (m ↑ʳ w) z)))))'), L[i][-40:]
L[i] = L[i].rstrip()[:-1]
assert L[i + 1].strip() == '(sumFin-cong (low y z)))', L[i + 1]
open(p, 'w', encoding='utf-8').write('\n'.join(L))
print(L[i]); print(L[i + 1])
