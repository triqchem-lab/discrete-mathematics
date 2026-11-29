#!/usr/bin/env python3
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
old = "dot₃-mix a₀ A B = sumX-ext (λ p q → refl)\n"
new = ("-- 逐点: 对具体位置 (p, q) 两边都归约\n"
       "dot₃-mix-pt : ∀ (a₀ A B : Mat₃) (p q : Fin 3) →\n"
       "  ((at₃ a₀ (p , q)) ⊗ (at₃ (λ i j → ((A i j) ⊕ (T₂ ⊗ (B i j)))) (p , q))) ≡\n"
       "  ((at₃ a₀ (p , q)) ⊗ ((at₃ A (p , q)) ⊕ (T₂ ⊗ (at₃ B (p , q)))))\n"
       "dot₃-mix-pt a₀ A B p q = refl\n"
       "dot₃-mix a₀ A B = sumX-ext (dot₃-mix-pt a₀ A B)\n")
assert s.count(old) == 1, s.count(old)
s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
