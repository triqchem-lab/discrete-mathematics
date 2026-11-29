p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("open import Data.Nat using (suc) renaming (suc to nsuc)\n", "open import Data.Nat.Base\n"),
 ("E('no-s≤0 : ∀ m → nsuc m ≤ zero → ⊥')\n", "E('no-s≤0 : ∀ m → Data.Nat.Base.suc m ≤ zero → ⊥')\n"),
 ("--   toℕ(Data.Fin) / suc(Data.Nat, 改名 nsuc) / ⊗-comm(Base.Trit)", "--   toℕ(Data.Fin) / Data.Nat.Base.suc / ⊗-comm(Base.Trit)"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:50]
    s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
