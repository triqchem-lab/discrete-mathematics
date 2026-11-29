#!/usr/bin/env python3
# 检查件: 改正「E(0,0) 不在直线上」的错误断言（9 个标准基矩阵都是 Laderman 的首因子）, 换成 E(0,1)+E(1,0)
p = '/Users/zesheng/work/checks/CheckMatrix3Hyperplane.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("--      （它的标量倍上也是 1; 第 1 个首因子所在的直线上也是 1; 不在那 23 条直线上的 a₀ 上是 0）, 于是 1 + 10 = 11 ≤ 23;\n",
  "--      （它的标量倍上也是 1; 第 1 个首因子所在的直线上也是 1; 9 个标准基矩阵自己都是 Laderman 的首因子,\n"
  "--      所以取「不在直线上」的例子要用混合矩阵 E(0,1)+E(1,0), 那里是 0）, 于是 1 + 10 = 11 ≤ 23;\n"),
 ("-- E(0,0) 不在 23 条直线上\n"
  "chk-N-E : yesCnt (λ t → LineProp? (basis-mat k₀ k₀) k₀ k₀ (ra ρL t)) ≡ 0\n"
  "chk-N-E = refl\n"
  "\n"
  "chk-lad-cap : yesCnt (λ t → LineProp? aL k₁ k₁ (ra ρL t)) + 10 ≤ 23\n"
  "chk-lad-cap = line-capacity ρL aL k₁ k₁ aL≢\n",
  "chk-lad-cap : yesCnt (λ t → LineProp? aL k₁ k₁ (ra ρL t)) + 10 ≤ 23\n"
  "chk-lad-cap = line-capacity ρL aL k₁ k₁ aL≢\n"
  "\n"
  "-- E(0,1) + E(1,0): 与 23 个首因子都不成比例\n"
  "--   （我第一版在这里写「E(0,0) 不在直线上」, 被内核否掉: 9 个标准基矩阵都是 Laderman 的首因子）\n"
  "aX : Mat₃\n"
  "aX i j = ((δc k₀ i) ⊗ (δc k₁ j)) ⊕ ((δc k₁ i) ⊗ (δc k₀ j))\n"
  "\n"
  "aX≢ : aX k₀ k₁ ≢ T₀\n"
  "aX≢ ()\n"
  "\n"
  "chk-N-X : yesCnt (λ t → LineProp? aX k₀ k₁ (ra ρL t)) ≡ 0\n"
  "chk-N-X = refl\n"
  "\n"
  "chk-lad-cap-X : yesCnt (λ t → LineProp? aX k₀ k₁ (ra ρL t)) + 10 ≤ 23\n"
  "chk-lad-cap-X = line-capacity ρL aX k₀ k₁ aX≢\n"),
]
for old, new in pairs:
    assert s.count(old) == 1, (old[:40], s.count(old))
    s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('检查件 → %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))

# oracle: 丁里补「标准基矩阵在直线上的个数」与「离线矩阵的计数」
p = 'engineering/oracle_matrix_hyperplane_gf3.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ('    """丁: 返回 (直线数, 各直线的项数降序, 最大 N, 失配数, 前提数, 转置负对照的失配数)"""\n',
  '    """丁: 返回 (直线数, 各直线的项数降序, 最大 N, 失配数, 前提数, 转置负对照的失配数, 是 Laderman 首因子的标准基矩阵数, 离线矩阵上的计数)\n'
  '\n'
  '    注意: 9 个标准基矩阵自己都是 Laderman 的首因子（我曾在检查件里写「E(0,0) 不在直线上」, 被内核否掉）;\n'
  '    「不在直线上」的例子要用混合矩阵 E(0,1) + E(1,0)。\n'
  '    """\n'),
 ('            for a in first:\n'
  '                if prop(a0, i0, j0, a) != proportional(a, a0):\n'
  '                    bad += 1\n'
  '    return len(lines), counts, max(counts), bad, n, badT\n',
  '            for a in first:\n'
  '                if prop(a0, i0, j0, a) != proportional(a, a0):\n'
  '                    bad += 1\n'
  '    basis_on = sum(1 for i in range(3) for j in range(3) if canonical(eye(i, j)) in lines)\n'
  '    off = tuple((ent(eye(0, 1), i, j) + ent(eye(1, 0), i, j)) % 3 for i in range(3) for j in range(3))\n'
  '    off_cnt = sum(1 for a in first if prop(off, 0, 1, a))\n'
  '    return len(lines), counts, max(counts), bad, n, badT, basis_on, off_cnt\n'),
 ('    nl, counts, mx, bad, n, badT = check_laderman_lines()\n',
  '    nl, counts, mx, bad, n, badT, basis_on, off_cnt = check_laderman_lines()\n'),
 ('          "%d 组 (直线代表 × 标量, 非零主元) 上「Prop ≠ 成比例」或「N + 10 > 23」的失配 %d 个; 转置负对照失配 %d 个"\n'
  '          % (nl, counts, mx, mx, mx + 10, n, bad, badT))\n'
  '    assert nl == 23 and counts == [1] * 23 and bad == 0 and n > 0 and badT > 0 and mx + 10 <= 23\n',
  '          "%d 组 (直线代表 × 标量, 非零主元) 上「Prop ≠ 成比例」或「N + 10 > 23」的失配 %d 个; 转置负对照失配 %d 个; "\n'
  '          "9 个标准基矩阵里是 Laderman 首因子的 %d 个; 离线矩阵 E(0,1)+E(1,0) 上的 N = %d"\n'
  '          % (nl, counts, mx, mx, mx + 10, n, bad, badT, basis_on, off_cnt))\n'
  '    assert nl == 23 and counts == [1] * 23 and bad == 0 and n > 0 and badT > 0 and mx + 10 <= 23\n'
  '    assert basis_on == 9 and off_cnt == 0\n'),
]
for old, new in pairs:
    assert s.count(old) == 1, (old[:40], s.count(old))
    s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('oracle → %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
