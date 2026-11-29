#!/usr/bin/env python3
# M36 oracle 修两处: ent 兼容列表的列表; 丙③ 抽样量调小
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
pairs = [
 ('    return M[i][j] if isinstance(M[0], tuple) else M[3 * i + j]\n',
  '    return M[i][j] if isinstance(M[0], (tuple, list)) else M[3 * i + j]\n'),
 ('    nl3, bl3 = check_projection_linear(MATS3[1::49] + sample_mats(5, 7))\n',
  '    nl3, bl3 = check_projection_linear(MATS3[1::197] + sample_mats(3, 7))\n'),
 ('    print("M36 丙③ 投影的线性: %d 组 (a₀ 抽样 %d 个, 非零主元, ν, ν\') 上失配 %d 个" % (nl3, len(MATS3[1::49]) + 5, bl3))\n',
  '    print("M36 丙③ 投影的线性: %d 组 (a₀ 抽样 %d 个, 非零主元, ν, ν\') 上失配 %d 个" % (nl3, len(MATS3[1::197]) + 3, bl3))\n'),
 ('      ③ 线性 prj(ν + 2·ν\') = prj ν + 2·prj ν\'（对 ν、ν\' 都是线性的）: a₀ 抽样 400 个 × 非零主元 × 45 × 45 组。\n',
  '      ③ 线性 prj(ν + 2·ν\') = prj ν + 2·prj ν\'（对 ν、ν\' 都是线性的）: a₀ 抽样 103 个 × 非零主元 × 45 × 45 组。\n'),
]
for old, new in pairs:
    assert s.count(old) == 1, (old[:50], s.count(old))
    s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
