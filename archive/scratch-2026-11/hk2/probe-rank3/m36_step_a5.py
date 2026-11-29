#!/usr/bin/env python3
# M36 步骤 A: det-diag 的未用参数写明显式类型（维度不被任何地方定下来 ⟹ 未解元变量）
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
old = "det-diag : ∀ a b k → det₃ (λ p q → (δc p q) ⊗ a) ≡ ((a ⊗ a) ⊗ a)"
new = "det-diag : ∀ (a : Trit) (b k : Fin 3) → det₃ (λ p q → (δc p q) ⊗ a) ≡ ((a ⊗ a) ⊗ a)"
assert s.count(old) == 1, s.count(old)
s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
