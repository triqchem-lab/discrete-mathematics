p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("""E('tl-eq : ∀ (j j′ : Fin 3) → (TL x₀ (fsuc (fsuc fzero) , j) (fsuc (fsuc fzero) , j′)) ≡ (δc j j′)')\n""",
  """E('tl-eq : ∀ (j j′ : Fin 3) → (TL x₀ (fsuc (fsuc fzero) , j) (fsuc (fsuc fzero) , j′)) ≡ (δc j′ j)')\n"""),
 ("""E('  trans (sumFin-cong (λ j → trans (cong (λ q → (κ j) ⊗ q) (tl-eq j j′)) (⊗-comm (κ j) (δc j j′))))')\n""",
  """E('  trans (sumFin-cong (λ j → trans (cong (λ q → (κ j) ⊗ q) (tl-eq j j′)) (⊗-comm (κ j) (δc j′ j))))')\n"""),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:50]
    s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
