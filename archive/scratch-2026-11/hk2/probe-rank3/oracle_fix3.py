#!/usr/bin/env python3
# M36 oracle: 第二层（随机 ν）不断言负对照数 —— 那个反例需要 ν ∈ span{E_{i₀ j₀}}, 随机抽样给不出; 第一层（标准基）已覆盖
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
pairs = [
 ('    print("M36 丙①②④ 投影: a₀ 抽样 %d 个 × 非零主元 %d 组 × 抽样 %d 个 ν 上 ① 失配 %d, ② 失配 %d, ④ 失配 %d; "\n'
  '          "负对照 %d 个" % (len(a_sample), n, len(nus), b1, b2, b4, neg))\n'
  '    assert n > 0 and b1 == 0 and b2 == 0 and b4 == 0 and neg > 0\n',
  '    print("M36 丙①②④ 投影: a₀ 抽样 %d 个 × 非零主元 %d 组 × 抽样 %d 个 ν 上 ① 失配 %d, ② 失配 %d, ④ 失配 %d "\n'
  '          "（负对照数 %d 在这一层不断言: 反例需要 ν ∈ span{E_{i₀ j₀}}, 随机抽样给不出; 第一层已覆盖）"\n'
  '          % (len(a_sample), n, len(nus), b1, b2, b4, neg))\n'
  '    assert n > 0 and b1 == 0 and b2 == 0 and b4 == 0\n'),
]
for old, new in pairs:
    assert s.count(old) == 1, (old[:60], s.count(old))
    s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
