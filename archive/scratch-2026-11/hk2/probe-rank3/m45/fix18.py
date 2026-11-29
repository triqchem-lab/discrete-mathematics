p = '/tmp/hk2/probe-rank3/m45/gen/s5.py'
t = open(p, encoding='utf-8').read()
a = """c3 = "(sumFin-cong (λ a → sumFin-cong (λ b → (step a b))))\""""
assert t.count(a) == 1, t.count(a)
t = t.replace(a, """c3 = "(sumFin-cong (λ a → sumFin-cong (λ b → (step κ k₀ x k' a b))))\"""")
compile(t, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(t)
print('ok')
