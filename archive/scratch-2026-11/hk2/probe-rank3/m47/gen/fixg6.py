p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("open import Data.Nat using (ℕ; _≤_; z≤n; s≤s)\n", "open import Data.Nat using (ℕ; _≤_; z≤n; s≤s)\nopen import Data.Nat.Properties using (≤-refl)\n"),
 ("--   ⊗-comm(Base.Trit) / Mat₃(Matrix3DetGF3) / Pos·Out(TensorRankGF3) / vec₃(TensorRankLadermanPiecesGF3)。\n",
  "--   ⊗-comm(Base.Trit) / Mat₃(Matrix3DetGF3) / Pos·Out(TensorRankGF3) / vec₃(TensorRankLadermanPiecesGF3) / ≤-refl(stdlib Data.Nat.Properties)。\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:50]
    s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
