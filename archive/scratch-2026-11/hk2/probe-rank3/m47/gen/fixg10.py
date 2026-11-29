p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
i = s.index("E('inj₇ κ h j′ = ")
k = s.index("E('')\nE('hyp₇ :")
new = r"""E('inj₇ κ h j′ = trans (sym (sumFin-cong (λ j → trans (cong (λ q → (κ j) ⊗ q) (tl-eq j j′)) (⊗-comm (κ j) (δc j j′))))')
E('                                (sumFin-δ (λ j → κ j) j′)))')
E('                       (h x₀ (fsuc (fsuc fzero) , j′))')
"""
s = s[:i] + new + s[k:]
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
