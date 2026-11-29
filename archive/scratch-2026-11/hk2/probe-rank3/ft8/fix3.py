p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [("j ↑ʳ m)", "m ↑ʳ j)"), ("j ↑ʳ r)", "r ↑ʳ j)"), ("j ↑ʳ m 是后段的", "m ↑ʳ j 是后段的")]
for a, b in pairs:
    assert s.count(a) >= 1, a
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
