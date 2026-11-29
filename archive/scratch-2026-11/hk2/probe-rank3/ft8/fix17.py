p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("    hf′ = trans (+-suc j f) hf\n    hu′ = trans (+-suc u′ j) hu\n", "    hf′ = trans (sym (+-suc j f)) hf\n    hu′ = trans (sym (+-suc u′ j)) hu\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
