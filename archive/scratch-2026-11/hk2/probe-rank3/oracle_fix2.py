#!/usr/bin/env python3
# M36 oracle 修三处: ① 直线数 13 → 实测 23（我原先凭印象写的, 没有来源）; ② 丙 的抽样结构; ③ 对应的打印与断言
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
pairs = [
 # --- 文档串 ---
 ('      所以 ν 取标准基 {0, E_pq} 加确定性抽样 40 个, a₀ 全枚举 19683 个、主元取全部非零位置。\n',
  '      所以分两层: a₀ 全枚举 19683 个 × 全部非零主元 × ν ∈ 标准基 {0, E_pq}; a₀ 确定性抽样 200 个 × 非零主元 × ν 抽样 40 个。\n'),
 ('  丁  Laderman 23 项分解: 首因子落在 13 条直线上。对每条直线的代表 × 标量 {1, 2} × 每个非零主元,\n',
  '  丁  Laderman 23 项分解: 23 个首因子两两不成比例, 落在 23 条直线上（实测; 我原先凭印象写「13 条」, 被抓到）。\n'
  '      对每条直线的代表 × 标量 {1, 2} × 每个非零主元,\n'),
 # --- 丙①②④ 的函数: 加一个「每组的 ν 数」返回 ---
 ('    """丙 ① ② ④: a₀ 全枚举 × 非零主元 × ν ∈ 抽样。返回 (前提数, ①②④ 各自的失配数, 负对照的反例数)"""\n'
  '    n = b1 = b2 = b4 = neg = 0\n'
  '    for a0 in MATS3:\n',
  '    """丙 ① ② ④: a₀ ∈ a0s × 非零主元 × ν ∈ nu_samples。返回 (前提数, ①②④ 各自的失配数, 负对照的反例数)"""\n'
  '    n = b1 = b2 = b4 = neg = 0\n'
  '    for a0 in a0s:\n'),
 ('def check_projection(nu_samples):\n', 'def check_projection(a0s, nu_samples):\n'),
 # --- main 里的调用 ---
 ('    nus = [ZERO9] + [eye(i, j) for i in range(3) for j in range(3)] + sample_mats(40, 20261129)\n'
  '    n, (b1, b2, b4), neg = check_projection(nus)\n'
  '    print("M36 丙①②④ 投影: %d 组 (a₀ 全枚举, 非零主元) × %d 个 ν（标准基 + 抽样）上 ① 落在核里失配 %d, "\n'
  '          "② 主元复原失配 %d, ④ 非零见证失配 %d; 负对照（去掉主元条件后 ② 的反例）%d 个"\n'
  '          % (n, len(nus), b1, b2, b4, neg))\n'
  '    assert n > 0 and b1 == 0 and b2 == 0 and b4 == 0 and neg > 0\n',
  '    basis = [ZERO9] + [eye(i, j) for i in range(3) for j in range(3)]\n'
  '    n, (b1, b2, b4), neg = check_projection(MATS3, basis)\n'
  '    print("M36 丙①②④ 投影: a₀ 全枚举 × 非零主元 %d 组 × 标准基 %d 个 ν 上 ① 落在核里失配 %d, "\n'
  '          "② 主元复原失配 %d, ④ 非零见证失配 %d; 负对照（去掉主元条件后 ② 的反例）%d 个"\n'
  '          % (n, len(basis), b1, b2, b4, neg))\n'
  '    assert n > 0 and b1 == 0 and b2 == 0 and b4 == 0 and neg == n\n'
  '    a_sample = MATS3[1::97] + sample_mats(3, 11)\n'
  '    nus = sample_mats(40, 20261129)\n'
  '    n, (b1, b2, b4), neg = check_projection(a_sample, nus)\n'
  '    print("M36 丙①②④ 投影: a₀ 抽样 %d 个 × 非零主元 %d 组 × 抽样 %d 个 ν 上 ① 失配 %d, ② 失配 %d, ④ 失配 %d; "\n'
  '          "负对照 %d 个" % (len(a_sample), n, len(nus), b1, b2, b4, neg))\n'
  '    assert n > 0 and b1 == 0 and b2 == 0 and b4 == 0 and neg > 0\n'),
 # --- 丁 的断言 ---
 ('    assert nl == 13 and sum(counts) == 23 and bad == 0 and n > 0 and badT > 0 and mx + 10 <= 23\n',
  '    assert nl == 23 and counts == [1] * 23 and bad == 0 and n > 0 and badT > 0 and mx + 10 <= 23\n'),
]
for old, new in pairs:
    assert s.count(old) == 1, (old[:60], s.count(old))
    s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
