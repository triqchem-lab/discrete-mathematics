p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
a = "sound {N} {L} {d} ω Y Z T n₁ j e A b (leaf hb hyp hcl) r ρ cl μ inv bnd hr = "
assert s.count(a) == 1
s = s.replace(a, "sound {N} {L} {d} ω Y Z T n₁ j e A b (leaf hb hj hyp hcl) r ρ cl μ inv bnd hr = ")
open(p, 'w', encoding='utf-8').write(s)
