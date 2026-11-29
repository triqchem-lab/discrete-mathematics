p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
a = "open import Data.Nat using (ℕ; _≤_; z≤n; s≤s)\n"
assert s.count(a) == 1
s = s.replace(a, "open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s)\n")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
