#!/usr/bin/env python3
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
pairs = [
 ("sumX-cong h = sumFin-cong (λ p → sumFin-cong (λ q → h (p , q)))\n",
  "sumX-cong h = sumFin-cong (λ p → sumFin-cong (λ q → h (p , q)))\n"
  "\n"
  "-- 分量形式的外延（x 是变元时 at₃ 不归约, 用这条）\n"
  "sumX-ext : ∀ {n} {F G : Pos n → Trit} → (∀ p q → (F (p , q)) ≡ (G (p , q))) → sumX F ≡ sumX G\n"
  "sumX-ext h = sumFin-cong (λ p → sumFin-cong (λ q → h p q))\n"),
 ("dot₃-mix a₀ A B = sumX-cong (λ { (p , q) → refl })\n", "dot₃-mix a₀ A B = sumX-ext (λ p q → refl)\n"),
 ("  inSpan (λ _ → at₃ a₀) a\n", "  inSpan (λ (_ : Fin 1) → at₃ a₀) a\n"),
 ("  (λ _ → (a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) ,\n", "  (λ (_ : Fin 1) → (a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) ,\n"),
 ("→ inSpan (λ _ → at₃ a₀) a → LineProp a₀ i₀ j₀ a\n", "→ inSpan (λ (_ : Fin 1) → at₃ a₀) a → LineProp a₀ i₀ j₀ a\n"),
]
for old, new in pairs:
    assert s.count(old) == 1, (old[:50], s.count(old))
    s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
