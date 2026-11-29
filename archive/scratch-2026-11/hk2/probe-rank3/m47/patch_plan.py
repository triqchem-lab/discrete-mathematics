p = '/Users/zesheng/work/discrete-mathematics/docs/plan/matrix-rank-line-plan.md'
s = open(p, encoding='utf-8').read()
n0 = len(s.encode('utf-8'))
a = "超平面 16、全空间 17 与平面 15 一样只能靠带重数的代换得到（一次只消一项的递归顶层只到 11 / 10 / 9–15） |\n"
assert s.count(a) == 1
b = ("超平面 16、全空间 17 与平面 15 一样只能靠带重数的代换得到（一次只消一项的递归顶层只到 11 / 10 / 9–15）。"
     "**2026-11-29 进展（M45–M48，PROVEN §三十三）**：degenerate 与 backtracking 两类都有了原型——"
     "退化（M45 ★ degen）、深度 1 的回溯（M45 ★ bt₁，32 条的形状）、任意深度的回溯树（叶子 mask 取整条路径，M47 ★★ bt-sound；"
     "339 条里这样的有 52 条，深度 ≥ 2 的 20 条）；实例 5 片（轨道 19 / 22 ≥ 9，28 / 63 / 11 ≥ 10）。"
     "余：287 条有部分 mask 叶子的回溯条目 [未验证·路线推测：需要「按单射族同时丢弃多项」的引理]、级联的 degenerate 370 条与顶层 9841 片叶子 |\n")
s = s.replace(a, b)
a = "forced 与 flatten 各只占一小部分，大头是回溯与退化两类，它们的 Agda 形状还没有原型。\n"
assert s.count(a) == 1
b = ("forced 与 flatten 各只占一小部分，大头是回溯与退化两类，它们的 Agda 形状还没有原型。"
     "2026-11-29 更新：两类的通用形状已有（M45 ★ degen / ★ bt₁，M47 ★★ bt-sound），实例 5 片（M46 / M48）；"
     "逐条成本 [未验证·路线推测：核对动作 = 对深度 1 的其余 30 条各跑一遍生成器，读出每片的行数与编译时间]。\n")
s = s.replace(a, b)
assert len(s.encode('utf-8')) > n0
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert len(s2.encode('utf-8')) == len(s.encode('utf-8')) and s2.count('2026-11-29 进展（M45–M48') == 1
print('立项书更新', n0, '→', len(s2.encode('utf-8')), '字节')
