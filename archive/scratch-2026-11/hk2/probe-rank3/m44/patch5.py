p = '/tmp/hk2/probe-rank3/m44/gen_m44.py'
s = open(p, encoding='utf-8').read()
a = '''ST3 = CG(L("q", TA(CP, TP(TA(DVA, DBJ), "q"))), "(read-c p j k' k)")'''
assert s.count(a) == 1
s = s.replace(a, '''ST3 = CG(L("q", TA(CP, TA(TA(DVA, DBJ), "q"))), "(read-c p j k' k)")''')
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
