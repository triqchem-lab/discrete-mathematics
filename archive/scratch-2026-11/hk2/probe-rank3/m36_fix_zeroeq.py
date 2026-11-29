#!/usr/bin/env python3
# prj-inj.zero-eq 第一步: T₀ ≡ prj ν (i₀ j₀) ≡ a·ν(i₀ j₀) − ⟨a₀,ν⟩（原来把 trans 接反了）
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
old = "      trans (sym (trans (prj-piv a₀ i₀ j₀ ν) (h i₀ j₀)))\n"
new = "      trans (sym (h i₀ j₀)) (prj-piv a₀ i₀ j₀ ν)\n"
assert s.count(old) == 1, s.count(old)
s = s.replace(old, new)
old2 = ("            (trans (cong (λ v → v ⊕ negate (dot₃ a₀ ν))\n"
        "                         (trans (cong (λ v → (a₀ i₀ j₀) ⊗ v) hv) (⊗-zeroʳ (a₀ i₀ j₀))))\n"
        "                  (⊕-identityˡ (negate (dot₃ a₀ ν))))\n")
new2 = ("      (trans (cong (λ v → v ⊕ negate (dot₃ a₀ ν))\n"
        "                  (trans (cong (λ v → (a₀ i₀ j₀) ⊗ v) hv) (⊗-zeroʳ (a₀ i₀ j₀))))\n"
        "            (⊕-identityˡ (negate (dot₃ a₀ ν))))\n")
assert s.count(old2) == 1, s.count(old2)
s = s.replace(old2, new2)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
