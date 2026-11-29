p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
a = ("--   · 一般深度的回溯树在 M47（TensorRankTreeGF3, 叶子的 mask 取整条路径的情形; 339 条里这样的有 52 条,\n"
     "--     其中深度 ≥ 2 的 20 条）, 实例在 M48（轨道 11, 深度 7）。mask 只取路径一部分的 287 条还没有引理。\n")
assert s.count(a) == 1, s.count(a)
b = ("--   · 一般深度的回溯树在 M49（TensorRankBacktrackGF3: 叶子的 mask 可以只取路径的一部分, 与验证端的树格式一致）,\n"
     "--     d = 2 的 6 条回溯条目的实例在 M51（含轨道 11 深度 7 的树）。\n")
s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
