p = '/tmp/hk2/probe-rank3/m45/gen/gen_m46.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3\n\n--------------------------------------------------------------------------------\n-- §1 degenerate: 轨道 19\n",
  "open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3\nopen import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)\n\n--------------------------------------------------------------------------------\n-- §1 degenerate: 轨道 19\n"),
 ("-- 复用（先查后写）: bt₁·kill-drop·rows-bound·FlattenRows·degen·ix·TB-ix·rank-ix·vec₃·vec-ext·all-zero·tab-eq(TensorRankLeafGF3, M45) /\n",
  "-- 复用（先查后写）: bt₁·FlattenRows·degen·ix·TB-ix·rank-ix·pick₃·vec-ext·all-zero·tab-eq(TensorRankLeafGF3, M45) /\n--   vec₃(TensorRankLadermanPiecesGF3) /\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a
    s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
