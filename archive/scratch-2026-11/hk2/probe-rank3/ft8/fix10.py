p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
a = "    suc≤-absurd (≤-trans (s≤s (≤-pred (<⇒≤ hl))) (≤-trans (subst (λ q → L ≤ q) (sym hf) ≤-refl) (≤-reflexive (+-identityʳ j))))\n"
assert s.count(a) == 1
b = ("    <⇒≱ {x = suc j} {y = j} (≤-trans (<⇒≤ hl) (≤-trans (subst (λ q → L ≤ q) (sym hf) ≤-refl) (≤-reflexive (+-identityʳ j))))\n"
     "      (m≤n⇒m≤1+n ≤-refl)\n")
s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
