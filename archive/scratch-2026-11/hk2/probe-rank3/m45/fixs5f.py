p = '/tmp/hk2/probe-rank3/m45/gen/s5.py'
s = open(p, encoding='utf-8').read()
a = "    go (a , b , hij) = trans (cong κ hij) (indep-k κ b (λ x k' → col-eq κ b x k' (hyp x (k' , b))) a)\n"
assert s.count(a) == 1
s = s.replace(a, "    go (a , b , hij) = trans (sym (cong κ hij)) (indep-k κ b (λ x k' → col-eq κ b x k' (hyp x (k' , b))) a)\n")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
