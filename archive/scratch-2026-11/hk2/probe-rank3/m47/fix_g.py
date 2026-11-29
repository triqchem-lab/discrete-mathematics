p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
a = "argmax {N} {zero} cl = fzero , (λ t′ → ≤-refl)\n"
assert s.count(a) == 1
s = s.replace(a, "argmax {N} {zero} cl = fzero , (λ { fzero → ≤-refl })\n")
open(p, 'w', encoding='utf-8').write(s)
