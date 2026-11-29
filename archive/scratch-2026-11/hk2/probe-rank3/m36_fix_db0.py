#!/usr/bin/env python3
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
pairs = [
 ("  Db₀ : ∀ (u : Fin 2) (A B : Mat₃) y z →\n"
  "    ((ra ρ u A) ⊗ ((rb ρ u y) ⊗ (rc ρ u z))) ⊕ (T₂ ⊗ ((ra ρ u B) ⊗ ((rb ρ u y) ⊗ (rc ρ u z)))) ≡\n"
  "    (((ra ρ u A) ⊕ (T₂ ⊗ (ra ρ u B))) ⊗ ((rb ρ u y) ⊗ (rc ρ u z)))\n"
  "  Db₀ u A B y z = sym (⊗-distribʳ-⊕ (ra ρ u A) (T₂ ⊗ (ra ρ u B)) ((rb ρ u y) ⊗ (rc ρ u z)))\n",
  "  Db₀ : ∀ (a b : Trit) (c : Pos 3 → Trit) (d : Out 3 → Trit) y z →\n"
  "    ((a ⊗ ((c y) ⊗ (d z))) ⊕ (T₂ ⊗ (b ⊗ ((c y) ⊗ (d z))))) ≡ ((a ⊕ (T₂ ⊗ b)) ⊗ ((c y) ⊗ (d z)))\n"
  "  Db₀ a b c d y z = sym (⊗-distribʳ-⊕ a (T₂ ⊗ b) ((c y) ⊗ (d z)))\n"),
 ("(Db₀ fzero ν ν' y z))\n", "(Db₀ (ra ρ fzero ν) (ra ρ fzero ν') (rb ρ fzero) (rc ρ fzero) y z))\n"),
 ("(Db₀ (fsuc fzero) ν ν' y z))\n",
  "(Db₀ (ra ρ (fsuc fzero) ν) (ra ρ (fsuc fzero) ν') (rb ρ (fsuc fzero)) (rc ρ (fsuc fzero)) y z))\n"),
]
for old, new in pairs:
    assert s.count(old) == 1, (old[:50], s.count(old))
    s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
