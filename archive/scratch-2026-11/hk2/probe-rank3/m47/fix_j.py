p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
a = "zero-sound {N} {L} {d} ω Y Z T i₀ j e A b hn f (leaf hb hj hyp hcl) ρ = <⇒≱ hj hL\n"
assert s.count(a) == 1
s = s.replace(a, "zero-sound {N} {L} {d} ω Y Z T i₀ j e A b hn f (leaf hb hj hyp hcl) ρ = <⇒≱ hj hL\n".replace("hn f (leaf", "hn f hf (leaf"))
open(p, 'w', encoding='utf-8').write(s)
