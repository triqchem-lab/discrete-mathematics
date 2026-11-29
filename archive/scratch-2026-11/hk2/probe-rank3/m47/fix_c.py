import sys
p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [("open import Data.Nat using (ℕ; zero; suc; _≤_; _+_; z≤n; s≤s)\n", "open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _+_; z≤n; s≤s)\n")]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
