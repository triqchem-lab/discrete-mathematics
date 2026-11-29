p = '/tmp/hk2/probe-rank3/m45/gen/s5.py'
s = open(p, encoding='utf-8').read()
a = """        "(sumFin-cong (λ r → %s))" % CG(L('q₁', "(C k₀ q r) ⊗ q₁"), "(sym (eqs %s %s))" % SEL(1)))"""
assert s.count(a) == 1
s = s.replace(a, """        "(sumFin-cong (λ r → %s))" % CG(L('q₁', "(C k₀ q r) ⊗ q₁"), "(sym (eqs %s %s))" % SEL('r')))""")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
