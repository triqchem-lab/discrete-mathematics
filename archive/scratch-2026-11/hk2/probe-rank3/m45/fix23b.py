p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("--   · §7 vec₃、vec-ext、all-zero、tab-eq（查表小引理）。",
  "--   · §7 pick₃、vec-ext、all-zero、tab-eq（查表小引理; vec₃ 取自 TensorRankLadermanPiecesGF3）。"),
 ("open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rank-pull; rank-restrict; rank-swap)\n",
  "open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rank-pull; rank-restrict; rank-swap)\nopen import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a
    s = s.replace(a, b)
i = s.index('-- 复用（先查后写）')
print(s[i:i + 700])
open(p, 'w', encoding='utf-8').write(s)
