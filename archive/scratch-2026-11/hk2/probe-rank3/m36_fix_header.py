#!/usr/bin/env python3
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
pairs = [
 ("--     ② HT 的任何分解至少 10 项（★★ hyp-le10）: k = j + 2 项分解给出 Φₕ : F₃⁹ → F₃^{k−1}\n"
  "--        （主元坐标 + 前 j 项的系数）。若 Φₕ(ν) = Φₕ(ν'), 差分 HT ν − HT ν' 只剩最后两项, 是两个秩一项之和,\n",
  "--     ② HT 的任何分解至少 10 项（★★ hyp-le10）: k = j + 2 项分解给出 Φₕ : F₃⁹ → F₃^{k−1}\n"
  "--        （主元坐标 + 第 2 项起的系数）。若 Φₕ(ν) = Φₕ(ν'), 差分 HT ν − HT ν' 只剩前两项, 是两个秩一项之和,\n"),
]
for old, new in pairs:
    assert s.count(old) == 1, (old[:40], s.count(old))
    s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
