p = '/tmp/hk2/probe-rank3/m44/gen_m44.py'
s = open(p, encoding='utf-8').read()
a = '''TR_RHS = TA(CP, TP(TA(DVA, DBJ), TA(DKU, DKJ)))'''
assert s.count(a) == 1
s = s.replace(a, '''TR_RHS = TA(CP, TA(TA(DVA, DBJ), TA(DKU, DKJ)))''')
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
