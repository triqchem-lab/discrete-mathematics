p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("--   · 一般深度的回溯树（339 条里的 307 条）的可靠性引理不在本件。\n",
  "--   · 一般深度的回溯树在 M47（TensorRankTreeGF3, 叶子的 mask 取整条路径的情形; 339 条里这样的有 52 条,\n"
  "--     其中深度 ≥ 2 的 20 条）, 实例在 M48（轨道 11, 深度 7）。mask 只取路径一部分的 287 条还没有引理。\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:50]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
