p = '/tmp/hk2/probe-rank3/m45/gen/s5.py'
s = open(p, encoding='utf-8').read()
a = """s2b = "(sumFin-cong (λ r → sumFin-cong (λ a → %s)))" % SOLVE('h x', '(x :* h)', '(h :* x)', "%s %s" % (HMR, KCA))   # ≡ Σ_r C_r ⊗ Σ_a (Hm ⊗ κ)"""
assert s.count(a) == 1
s = s.replace(a, """s2b = "(sumFin-cong (λ r → sumFin-cong (λ a → (⊗-comm %s %s))))" % (KCA, HMR)   # ≡ Σ_r C_r ⊗ Σ_a (Hm ⊗ κ)""")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
p2 = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
t = open(p2, encoding='utf-8').read()
a = "open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate; ⊗-zeroˡ; ⊗-zeroʳ; ⊕-identityʳ)\n"
assert t.count(a) == 1
t = t.replace(a, "open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate; ⊗-zeroˡ; ⊗-zeroʳ; ⊕-identityʳ; ⊗-comm)\n")
open(p2, 'w', encoding='utf-8').write(t)
print('ok')
