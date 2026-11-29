p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("(node hl ch) ρ = <-irrefl refl (subst (λ q → suc j < q) hLj hl)\n", "(node hl ch) ρ = <⇒≱ (subst (λ q → suc j < q) hLj hl) (≤-step ≤-refl)\n"),
 ("open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; <⇒≱; <⇒≤; <-irrefl; +-monoʳ-≤;",
  "open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; ≤-step; <⇒≱; <⇒≤; +-monoʳ-≤;"),
 ("--   ≤-refl·≤-trans·≤-reflexive·<⇒≱·<⇒≤·<-irrefl·+-monoʳ-≤·", "--   ≤-refl·≤-trans·≤-reflexive·≤-step·<⇒≱·<⇒≤·+-monoʳ-≤·"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:70]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
