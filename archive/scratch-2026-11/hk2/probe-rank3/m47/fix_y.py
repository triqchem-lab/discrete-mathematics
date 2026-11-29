p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
a = "--   v1 证书 339 条 backtracking 里 52 条的全部叶子都是这种（32 条深度 1 由 M45 的 bt₁ 覆盖, 深度 ≥ 2 的 20 条由本件覆盖）;\n"
assert s.count(a) == 1
b = "--   v1 证书 339 条 backtracking 里 52 条的全部叶子都是这种（32 条深度 1 由 M45 的 bt₁ 覆盖; 深度 ≥ 2 的 20 条的树形属于本件的情形,\n--   叶子的界要另外给 —— 目前只做了轨道 11, 在 M48）;\n"
s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('ok', s.count('\n'))
