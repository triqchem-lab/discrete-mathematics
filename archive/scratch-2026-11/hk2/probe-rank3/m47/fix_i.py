p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
a = "open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _+_; z≤n; s≤s)\n"
assert s.count(a) == 1
s = s.replace(a, "open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _+_; _∸_; z≤n; s≤s)\n")
open(p, 'w', encoding='utf-8').write(s)
