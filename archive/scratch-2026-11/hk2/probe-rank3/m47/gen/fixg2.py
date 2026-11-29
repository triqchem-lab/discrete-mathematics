p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
a = "限制矩阵是 1×1 的单位矩阵' % tuple(H[0]))\n"
assert s.count(a) == 1
s = s.replace(a, "限制矩阵是 1×1 的单位矩阵' % (tuple(H[0]),))\n")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
