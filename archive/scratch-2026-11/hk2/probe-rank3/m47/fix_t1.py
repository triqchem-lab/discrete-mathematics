p = '/tmp/hk2/probe-rank3/m47/tree11.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("for o in orbits:\n    o['rows9'] = [tuple(F.digit(v, k) for k in range(9)) for v in F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9)]\nindex_of = {tuple(o['rows9']): o['index'] for o in orbits}\n",
  "def enc(r):\n    return sum(r[k] * 3 ** k for k in range(9))\nfor o in orbits:\n    o['rows9'] = [tuple(F.digit(v, k) for k in range(9)) for v in F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9)]\nindex_of = {tuple(r): o['index'] for o in orbits for r in [o['rows9']]}\nindex_of = {tuple(o['rows9']): o['index'] for o in orbits}\nbase_rows = [enc(r) for r in o['rows9']]\n"),
 ("minimal = F.build_minimal_fq(o['rows9'])\n", "o = orbits[idx0]\nbase_rows = [enc(r) for r in o['rows9']]\nminimal = F.build_minimal_fq(base_rows)\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a
    s = s.replace(a, b)
# o 的赋值要放到 base_rows 之前
a = "o = orbits[idx0]\npr = base.decode_proof(archive[o['index']])\n"
assert s.count(a) == 1
s = s.replace(a, "pr = base.decode_proof(archive[o['index']])\n")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
