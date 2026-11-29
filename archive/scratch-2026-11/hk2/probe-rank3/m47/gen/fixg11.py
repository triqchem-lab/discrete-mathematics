p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
i = s.index("E('inj₇ κ h j′ = ")
k = s.index("E('')\nE('hyp₇ :")
new = r"""E('-- 取第 0 个点与第 j′ 列: 三个值是 [j = j′], 和就是 κ j′')
E('sum-eq : ∀ (κ : Fin 3 → Trit) (j′ : Fin 3) →')
E('  sumFin (λ j → (κ j) ⊗ (TL x₀ (rows₇ j) (fsuc (fsuc fzero) , j′))) ≡ (κ j′)')
E('sum-eq κ j′ =')
E('  trans (sumFin-cong (λ j → trans (cong (λ q → (κ j) ⊗ q) (tl-eq j j′)) (⊗-comm (κ j) (δc j j′))))')
E('        (sumFin-δ (λ j → κ j) j′)')
E('')
E('inj₇ : ∀ (κ : Fin 3 → Trit) → (∀ (x : Fin 1) (z : Out 3) → sumFin (λ j → (κ j) ⊗ (TL x (rows₇ j) z)) ≡ T₀) →')
E('  ∀ j′ → (κ j′) ≡ T₀')
E('inj₇ κ h j′ = trans (sym (sum-eq κ j′)) (h x₀ (fsuc (fsuc fzero) , j′))')
"""
s = s[:i] + new + s[k:]
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
