p = '/Users/zesheng/work/discrete-mathematics/docs/plan/matrix-rank-line-plan.md'
s = open(p, encoding='utf-8').read()
add = open('/tmp/hk2/probe-rank3/ft8/plan_ft8.md', encoding='utf-8').read()
a = "## 资源与纪律\n"
assert s.count(a) == 1
n0 = len(s.encode('utf-8'))
s = s.replace(a, add + a)
# F-T8 行: 追加本次进展
a = "余：287 条有部分 mask 叶子的回溯条目 [未验证·路线推测：需要「按单射族同时丢弃多项」的引理]、级联的 degenerate 370 条与顶层 9841 片叶子 |\n"
assert s.count(a) == 1
s = s.replace(a, "**2026-11-29 启动（F-T8a, PROVEN §三十四）**: 一般 mask 的回溯树已补齐（M49 ★★ bt-sound, 含多项同时丢弃 ★ drops; M47 退役）, d = 2 的 6 条回溯条目进内核（M50 / M51）; 盘点与分步见下方「F-T8 执行计划」: 18.8M 叶子的 99.4% 在 d = 4、5 的 271 条里, 逐片表示不可行, 路线待定 |\n")
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert len(s2.encode('utf-8')) == n0 + len(add.encode('utf-8')) + (len(s2.encode('utf-8')) - len(s.encode('utf-8'))) and s2.count('### F-T8 执行计划') == 1
print('立项书更新 →', len(s2.encode('utf-8')), '字节')
