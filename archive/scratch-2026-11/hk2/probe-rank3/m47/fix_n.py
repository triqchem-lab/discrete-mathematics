p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("  zero-sound ω Y Z T i₀ (suc j) e′ A′ (suc (toℕ i₀)) (s≤s ≤-refl) f′ hf′ hl sub (res T A S ρ)\n",
  "  zero-sound ω Y Z T i₀ (suc j) e′ A′ (suc (toℕ i₀)) (s≤s ≤-refl) f′ hf′ sub (res T A S ρ)\n"),
 ("(subst (λ q → suc j < q) hLj hl) (≤-step ≤-refl)\n", "(subst (λ q → suc j < q) hLj hl) (m≤n⇒m≤1+n ≤-refl)\n"),
 ("open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; ≤-step; <⇒≱;", "open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; m≤n⇒m≤1+n; <⇒≱;"),
 ("--   ≤-refl·≤-trans·≤-reflexive·≤-step·<⇒≱·", "--   ≤-refl·≤-trans·≤-reflexive·m≤n⇒m≤1+n·<⇒≱·"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:70]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
