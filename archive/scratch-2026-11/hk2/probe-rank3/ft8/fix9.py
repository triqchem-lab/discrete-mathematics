p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("suc≤-absurd {n} h = <⇒≱ {x = n} {y = n} h (m≤n⇒m≤1+n ≤-refl)\n", "suc≤-absurd {n} h = <⇒≱ {x = n} {y = n} h ≤-refl\n"),
 ("    suc≤-absurd (≤-trans (<⇒≤ hl) (≤-trans (subst (λ q → L ≤ q) (sym hf) ≤-refl) (≤-reflexive (+-identityʳ j))))\n",
  "    suc≤-absurd (≤-trans (s≤s (≤-pred (<⇒≤ hl))) (≤-trans (subst (λ q → L ≤ q) (sym hf) ≤-refl) (≤-reflexive (+-identityʳ j))))\n"),
 ("  no-unp j hu hl = suc≤-absurd (≤-trans (<⇒≤ hl) (subst (λ q → L′ ≤ q) (sym hu) ≤-refl))\n",
  "  no-unp j hu hl = suc≤-absurd (≤-trans (s≤s (≤-pred (<⇒≤ hl))) (subst (λ q → L′ ≤ q) (sym hu) ≤-refl))\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
