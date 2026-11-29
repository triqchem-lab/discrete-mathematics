p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("    n = str(i)\n", "    n = sub(i)\n"),
 ("""                    E("read%s x₀ %s %s %s %s = refl" % (n, fin(a), fin(b), fin(kp), fin(k)))\n""",
  """                    E("read%s fzero %s %s %s %s = refl" % (n, fin(a), fin(b), fin(kp), fin(k)))\n"""),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:50]
    s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
