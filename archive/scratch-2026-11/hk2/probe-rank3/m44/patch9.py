p = '/tmp/hk2/probe-rank3/m44/gen_m44.py'
s = open(p, encoding='utf-8').read()
a = "open import Sovereign.Base.Trit using (Trit; T₁; T₂; _⊕_; _⊗_)\n"
assert s.count(a) == 1
s = s.replace(a, "open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)\n")
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
