p = '/tmp/hk2/probe-rank3/m45/gen/s5.py'
s = open(p, encoding='utf-8').read()
a = """SOLVE('x h', '(x :* h)', '(h :* x)', "%s %s" % (KCA, HMR))"""
assert s.count(a) == 1
s = s.replace(a, """SOLVE('h x', '(x :* h)', '(h :* x)', "%s %s" % (HMR, KCA))""")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
