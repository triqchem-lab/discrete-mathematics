p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
a = "     ', '.join(str(tuple(tuple(r) for r in M)) for M in MAT))\n"
assert s.count(a) == 1
s = s.replace(a, "     ', '.join(str(tuple(tuple(r) for r in M)) for M in MAT)))\n")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
