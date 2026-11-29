#!/usr/bin/env python3
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
a = s.index("par-lin B c c' i j =\n")
b = s.index("-- 参数化子空间上的切片张量")
new = r'''par-lin B c c' i j =
  trans (sumFin-cong (λ k → trans (⊗-distribʳ-⊕ (c k) (T₂ ⊗ (c' k)) (B k i j)) (⊗-assoc T₂ (c' k) (B k i j))))
        (trans (sumFin-add (λ k → (c k) ⊗ (B k i j)) (λ k → (T₂ ⊗ ((c' k) ⊗ (B k i j)))))
              (cong (λ v → (sumFin (λ k → (c k) ⊗ (B k i j))) ⊕ v) (sumFin-scale T₂ (λ k → (c' k) ⊗ (B k i j)))))

'''
s = s[:a] + new + s[b:]
open(p, 'w', encoding='utf-8').write(s)
print('ok')
