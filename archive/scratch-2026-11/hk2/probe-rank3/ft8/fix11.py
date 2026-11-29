p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
a = "    <⇒≱ {x = suc j} {y = j} (≤-trans (<⇒≤ hl) (≤-trans (subst (λ q → L ≤ q) (sym hf) ≤-refl) (≤-reflexive (+-identityʳ j))))\n"
assert s.count(a) == 1
s = s.replace(a, "    <⇒≱ {x = suc j} {y = j} (≤-trans hl (≤-trans (subst (λ q → L ≤ q) (sym hf) ≤-refl) (≤-reflexive (+-identityʳ j))))\n")
open(p, 'w', encoding='utf-8').write(s)
