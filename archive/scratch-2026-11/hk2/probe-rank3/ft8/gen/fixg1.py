p = 'gen_m51.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("    return dict(o=o, B=B, W=W, cov=cov, leaves=leaves, nodes=nodes, L=o['rank_lower_bound'])\n",
  "    return dict(o=o, B=B, W=W, cov=cov, leaves=leaves, nodes=nodes, L=o['rank_lower_bound'], M9=M9)\n"),
 ("            ext9 = E['o']['r9'] + [tuple(F.digit(F.build_minimal_fq(E['o']['r'])[p[q]], t) for t in range(9))) for q in pos]\n",
  "            ext9 = E['o']['r9'] + [E['M9'][p[q]] for q in pos]\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
# 去掉没用的 emit()
i = s.index("def emit(idx, E):\n")
k = s.index("LEAF_TERMS = []\n")
s = s[:i] + s[k:]
s = s.replace("            global LEAF_TERMS\n", "")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
