p = 'gen_m53.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("            if rank(cur + [[Fm[(y, c)] for c in cols_all] for y in cur + [y]], len(cols_all)) > len(cur):\n",
  "            if rank([[Fm[(yy, c)] for c in cols_all] for yy in cur + [y]], len(cols_all)) > len(cur):\n"),
 ("""        for q in range(bound):
            Em('C%s %s = %s' % (n, fin(q), 'vec₃ %s %s %s' % tuple(trit(v) for v in Cc[q][:3]) if False else
                                ('λ j′ → ' + ' '.join(trit(v) for v in Cc[q])) if False else
                                'vec₃ %s %s %s' % tuple(trit(v) for v in Cc[q][:3])))
""",
  """        for q in range(bound):
            for jp in range(bound):
                Em('C%s %s %s = %s' % (n, fin(q), fin(jp), trit(Cc[q][jp])))
"""),
 ("    # C 的子句: b 可能是 6 或 9, 不能用 vec₃; 统一写成按 j′ 的子句\n", ""),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
