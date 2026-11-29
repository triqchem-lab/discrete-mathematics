p = '/tmp/hk2/probe-rank3/m45/gen/s6.agda'
s = open(p, encoding='utf-8').read()
a = "vec₃ : Trit → Trit → Trit → Fin 3 → Trit\nvec₃ x₀ x₁ x₂ fzero = x₀\nvec₃ x₀ x₁ x₂ (fsuc fzero) = x₁\nvec₃ x₀ x₁ x₂ (fsuc (fsuc fzero)) = x₂\n\n"
assert s.count(a) == 1
s = s.replace(a, "-- vec₃（Trit 上的三点查表）库内已有: TensorRankLadermanPiecesGF3, 本件 import 复用。\n\n")
open(p, 'w', encoding='utf-8').write(s)
p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("--   · §7 vec₃、pick₃、vec-ext、all-zero、tab-eq（查表小引理）。",
  "--   · §7 pick₃、vec-ext、all-zero、tab-eq（查表小引理; vec₃ 取自 TensorRankLadermanPiecesGF3）。"),
]
for a, b in pairs:
    assert s.count(a) == 1, a
    s = s.replace(a, b)
# import 行: 放在最后一个 open import 之前的位置按字母序（LinearAlgebra 块）
import re
anchor = "open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)\n"
assert s.count(anchor) == 1
s = s.replace(anchor, "open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)\n" + anchor)
open(p, 'w', encoding='utf-8').write(s)
print('ok', s.count('\n') + 1)
