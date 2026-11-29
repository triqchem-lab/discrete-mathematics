p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
assert s.count('nz?') == 6, s.count('nz?')
s = s.replace('nz?', 'nz-or-zero')
open(p, 'w', encoding='utf-8').write(s)
