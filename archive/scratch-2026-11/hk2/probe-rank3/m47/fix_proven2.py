p = '/Users/zesheng/work/discrete-mathematics/PROVEN.md'
s = open(p, encoding='utf-8').read()
pairs = [
 ("- M45 `TensorRankLeafGF3.agda`（307 行，通用形状）：", "- M45 `TensorRankLeafGF3.agda`（308 行，通用形状）："),
 ("- M48 `TensorRankLeaves2GF3.agda`（669 行，生成器 `gen_m48.py`）：", "- M48 `TensorRankLeaves2GF3.agda`（670 行，生成器 `gen_m48.py`）："),
]
for a, b in pairs:
    assert s.count(a) == 1, a
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('ok')
