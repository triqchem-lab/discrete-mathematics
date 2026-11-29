p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
a = "nz? {zero} a = inj₂ (λ k → a k)\n"
assert s.count(a) == 1
s = s.replace(a, "nz? {zero} a = inj₂ (λ ())\n")
open(p, 'w', encoding='utf-8').write(s)
