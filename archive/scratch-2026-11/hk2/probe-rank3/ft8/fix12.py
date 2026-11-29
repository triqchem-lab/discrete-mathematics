p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
a = "  no-unp j hu hl = suc≤-absurd (≤-trans (s≤s (≤-pred (<⇒≤ hl))) (subst (λ q → L′ ≤ q) (sym hu) ≤-refl))\n"
assert s.count(a) == 1
s = s.replace(a, "  no-unp j hu hl = suc≤-absurd (≤-trans (≤-pred hl) (subst (λ q → L′ ≤ q) (sym hu) ≤-refl))\n")
open(p, 'w', encoding='utf-8').write(s)
