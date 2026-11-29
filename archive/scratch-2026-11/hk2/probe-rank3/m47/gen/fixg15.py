p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
a = "    return 's≤s ' * (a + 1) + 'z≤n'\n"
assert s.count(a) == 1
s = s.replace(a, "    t = 'z≤n'\n    for _ in range(a + 1):\n        t = '(s≤s %s)' % t\n    return t\n")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
