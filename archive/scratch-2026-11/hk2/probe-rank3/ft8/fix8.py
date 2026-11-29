p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
a = "fin0-elim : Fin zero → ⊥\nfin0-elim ()\n"
assert s.count(a) == 1
s = s.replace(a, a + "\n-- 自然数的小事实: suc n ≤ n 不可能\nsuc≤-absurd : ∀ {n : ℕ} → suc n ≤ n → ⊥\nsuc≤-absurd {n} h = <⇒≱ {x = n} {y = n} h (m≤n⇒m≤1+n ≤-refl)\n")
i = s.index("  -- 内部节点不可能没有燃料: 深度 + 0 = L 而深度 < L−1\n")
k = s.index("  walk : ∀ (j : ℕ) (p : BPath N j) (b : ℕ) (f : ℕ) → (j + f) ≡ L →\n")
s = s[:i] + """  -- 内部节点不可能没有燃料: 深度 + 0 = L 而深度 < L−1
  no-fuel : ∀ j → (j + zero) ≡ L → suc j < L → ⊥
  no-fuel j hf hl =
    suc≤-absurd (≤-trans (<⇒≤ hl) (≤-trans (subst (λ q → L ≤ q) (sym hf) ≤-refl) (≤-reflexive (+-identityʳ j))))

  -- 内部节点不可能把项挑完: 0 + 深度 = L−1 而深度 < L−1
  no-unp : ∀ j → (zero + j) ≡ L′ → suc j < suc L′ → ⊥
  no-unp j hu hl = suc≤-absurd (≤-trans (<⇒≤ hl) (subst (λ q → L′ ≤ q) (sym hu) ≤-refl))

""" + s[k:]
a = "    <⇒≱ {x = L′} {y = suc L′} (s≤s ≤-refl) chain\n"
assert s.count(a) == 1
s = s.replace(a, "    suc≤-absurd chain\n")
open(p, 'w', encoding='utf-8').write(s)
