p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)\n",
  "open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)\nopen import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)\n"),
 ("--   ⊗-comm(Base.Trit) / Mat₃(Matrix3DetGF3) / Pos·Out(TensorRankGF3)。\n",
  "--   ⊗-comm(Base.Trit) / Mat₃(Matrix3DetGF3) / Pos·Out(TensorRankGF3) / vec₃(TensorRankLadermanPiecesGF3)。\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:50]
    s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
