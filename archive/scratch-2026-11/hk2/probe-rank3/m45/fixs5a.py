p = '/tmp/hk2/probe-rank3/m45/gen/s5.py'
s = open(p, encoding='utf-8').read()
a = """s2 = CG(L('q₁', "(sumFin (λ r → (C k₀ q r) ⊗ q₁))"),
        "(sumFin-cong (λ r → %s))" % CG(L('q₁', "(C k₀ q r) ⊗ q₁"), "(sym (eqs %s %s))" % SEL(1)))"""
b = """s2 = "(sumFin-cong (λ r → %s))" % CG(L('q₁', "(C k₀ q r) ⊗ q₁"), "(sym (eqs %s %s))" % SEL(1))"""
assert s.count(a) == 1
s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
