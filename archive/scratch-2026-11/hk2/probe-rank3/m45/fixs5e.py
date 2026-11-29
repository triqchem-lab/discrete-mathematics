p = '/tmp/hk2/probe-rank3/m45/gen/s5.py'
s = open(p, encoding='utf-8').read()
a = """s2b = "(sumFin-cong (λ r → sumFin-cong (λ a → (⊗-comm %s %s))))" % (KCA, HMR)   # ≡ Σ_r C_r ⊗ Σ_a (Hm ⊗ κ)"""
assert s.count(a) == 1
s = s.replace(a, """s2b = "(sumFin-cong (λ r → %s))" % CG(L('q₁', "(C k₀ q r) ⊗ q₁"), "(sumFin-cong (λ a → (⊗-comm %s %s)))" % (KCA, HMR))   # ≡ Σ_r C_r ⊗ Σ_a (Hm ⊗ κ)""")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
