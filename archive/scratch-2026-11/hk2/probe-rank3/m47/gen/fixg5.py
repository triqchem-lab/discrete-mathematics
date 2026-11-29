p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("def lt(a, b):\n", "SUB = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')\n\n\ndef sub(n):\n    return str(n).translate(SUB)\n\n\ndef lt(a, b):\n"),
 ("    E('A%d : Fin 1 → Fin 2 → Trit' % q)\n", "    E('A%s : Fin 1 → Fin 2 → Trit' % sub(q))\n"),
 ("        E('A%d c′ k = sumFin (λ c → (S₀ c′ c) ⊗ (δc c k))' % q)\n", "        E('A%s c′ k = sumFin (λ c → (S₀ c′ c) ⊗ (δc c k))' % sub(q))\n"),
 ("        E('A%d c′ k = sumFin (λ c → (I₁ c′ c) ⊗ (A%d c k))' % (q, q - 1))\n", "        E('A%s c′ k = sumFin (λ c → (I₁ c′ c) ⊗ (A%s c k))' % (sub(q), sub(q - 1)))\n"),
 ("    E('nd%d : %s %d 1 A%d 1' % (q, BT, q, q))\n", "    E('nd%s : %s %s 1 A%s 1' % (sub(q), BT, q, sub(q)))\n"),
 ("    E('nd%d = node (%s) (λ { fzero _ → 1 , I₁ , (λ { fzero → refl }) , nd%d ; (fsuc i″) () })' % (q, lt(q + 1, 10), q + 1))\n",
  "    E('nd%s = node (%s) (λ { fzero _ → 1 , I₁ , (λ { fzero → refl }) , nd%s ; (fsuc i″) () })' % (sub(q), lt(q + 1, 10), sub(q + 1)))\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:50]
    s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
