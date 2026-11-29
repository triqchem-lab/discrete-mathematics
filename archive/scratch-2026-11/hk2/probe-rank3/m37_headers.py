#!/usr/bin/env python3
# 三个模块头里的「n = 3 的下界仍是 r ≥ 9」加追记（只动注释）
import sys
ROOT = sys.argv[1] + '/'
NOTE = '（2026-11-28 追记: 已由 M37 `TensorRankLower11GF3` 提到 ≥ 11）'
pairs = [
 ('src/Sovereign/Algebra/LinearAlgebra/TensorRankIndexGF3.agda',
  "--   · 本件**不改进任何下界数字**: 库内 n = 3 的下界仍是展平界 r ≥ 9; Bläser 的 19 只是陈述。\n",
  "--   · 本件**不改进任何下界数字**: 库内 n = 3 的下界仍是展平界 r ≥ 9" + NOTE + "; Bläser 的 19 只是陈述。\n"),
 ('src/Sovereign/Algebra/LinearAlgebra/TensorRankHK2GF3.agda',
  "--   · 本件只处理 GF(3) 与 2×2; n = 3 的下界仍是 r ≥ 9（展平）。\n",
  "--   · 本件只处理 GF(3) 与 2×2; n = 3 的下界仍是 r ≥ 9（展平）" + NOTE + "。\n"),
 ('src/Sovereign/Algebra/LinearAlgebra/TensorRankLadermanGF3.agda',
  "--   · 这是**上界见证**（秩 ≤ 23）, 不是「秩恰为 23」。n = 3 的库内下界只有展平 r ≥ 9;",
  "--   · 这是**上界见证**（秩 ≤ 23）, 不是「秩恰为 23」。n = 3 的库内下界只有展平 r ≥ 9" + NOTE + ";"),
]
for rel, old, new in pairs:
    s = open(ROOT + rel, encoding='utf-8').read()
    assert s.count(old) == 1, (rel, s.count(old))
    s = s.replace(old, new)
    with open(ROOT + rel, 'w', encoding='utf-8') as fh:
        fh.write(s)
    print('%s: ok' % rel.split('/')[-1])
