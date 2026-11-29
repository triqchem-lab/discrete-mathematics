#!/usr/bin/env python3
# 重写 prj-inj 里的 zero-eq 整块
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
a = s.index('    zero-eq : T₀ ≡ negate (dot₃ a₀ ν)\n')
b = s.index('  -- 其余位置: a₀(i₀ j₀)·ν(p q) − ⟨a₀,ν⟩·δδ = 0')
new = (
    "    zero-eq : T₀ ≡ negate (dot₃ a₀ ν)\n"
    "    zero-eq =\n"
    "      trans (trans (sym (h i₀ j₀)) (prj-piv a₀ i₀ j₀ ν))\n"
    "            (trans (cong (λ v → v ⊕ negate (dot₃ a₀ ν))\n"
    "                         (trans (cong (λ v → (a₀ i₀ j₀) ⊗ v) hv) (⊗-zeroʳ (a₀ i₀ j₀))))\n"
    "                  (⊕-identityˡ (negate (dot₃ a₀ ν))))\n")
s = s[:a] + new + s[b:]
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
