#!/usr/bin/env python3
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
old = ("              (trans (sumX-scale₃ ((a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) (at₃ (prj a₀ i₀ j₀ ν)) (at₃ a₀))\n")
new = ("              (trans (sumX-scale₃ ((a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) (at₃ a₀) (at₃ (prj a₀ i₀ j₀ ν)))\n")
assert s.count(old) == 1, s.count(old)
s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
