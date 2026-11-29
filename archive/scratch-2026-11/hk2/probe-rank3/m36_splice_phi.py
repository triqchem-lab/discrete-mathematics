#!/usr/bin/env python3
# 用新的 Φ / Φ-inj 块替换旧的（丢前两项的拆法）, 并补 import
import sys
p, blk_path = sys.argv[1], sys.argv[2]
blk = open(blk_path, encoding='utf-8').read()
# 补上漏掉的差分矩阵 ν₀
anchor = "  h₀ = hyp fzero\n"
assert blk.count(anchor) == 1
blk = blk.replace(anchor, anchor +
    "  -- 差分矩阵 ν − ν'\n"
    "  ν₀ : Mat₃\n"
    "  ν₀ i j' = (ν i j') ⊕ (T₂ ⊗ (ν' i j'))\n")
s = open(p, encoding='utf-8').read()
a = s.index('-- Φ: 主元坐标 + 前 j 项的系数')
b = s.index('-- 鸽笼: Φ 单射')
assert a < b
s = s[:a] + blk + s[b:]
pairs = [
 ("open import Data.Fin using (Fin; combine; _↑ˡ_; _↑ʳ_) renaming (zero to fzero; suc to fsuc)\n",
  "open import Data.Fin using (Fin; combine) renaming (zero to fzero; suc to fsuc)\n"),
 ("open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-↑)\n", ""),
 ("open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3 using (yesCnt; yesCnt≤; rank-drops; LowerBound; inSpan)\n",
  "open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3\n"
  "  using (yesCnt; yesCnt≤; rank-drops; rank-tail; firstTerm; restTerms; head-tail; LowerBound; inSpan)\n"),
 ("sumFin-scale·rank-cong(TensorRankAlgebraGF3) / sumFin-↑(TensorRankPowGF3) /\n",
  "sumFin-scale·rank-cong(TensorRankAlgebraGF3) /\n"),
 ("   RankLE(TensorRankIndexGF3) / yesCnt·yesCnt≤·rank-drops·LowerBound·inSpan(TensorRankCapacityGF3, M25) /\n",
  "   RankLE(TensorRankIndexGF3) / yesCnt·yesCnt≤·rank-drops·rank-tail·head-tail·LowerBound·inSpan(TensorRankCapacityGF3, M25) /\n"),
]
for old, new in pairs:
    assert s.count(old) == 1, (old[:60], s.count(old))
    s = s.replace(old, new)
assert '↑ˡ' not in s and 'sumFin-↑' not in s
open(p, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
