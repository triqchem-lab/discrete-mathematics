p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
i = s.index("  -- 燃料: 深度 + 燃料 = L; 内部节点深度 < L−1, 所以燃料 ≥ 1\n")
k = s.index("  walk : ∀ (j : ℕ) (p : BPath N j) (b : ℕ) (f : ℕ) → (j + f) ≡ L →\n")
s = s[:i] + """  -- 内部节点不可能没有燃料: 深度 + 0 = L 而深度 < L−1
  no-fuel : ∀ j → (j + zero) ≡ L → suc j < L → ⊥
  no-fuel j hf hl =
    <⇒≱ {x = j} {y = suc j} (s≤s ≤-refl)
      (≤-trans (<⇒≤ hl) (≤-trans (subst (λ q → L ≤ q) (sym hf) ≤-refl) (≤-reflexive (+-identityʳ j))))

  -- 内部节点不可能把项挑完: 0 + 深度 = L−1 而深度 < L−1
  no-unp : ∀ j → (zero + j) ≡ L′ → suc j < suc L′ → ⊥
  no-unp j hu hl =
    <⇒≱ {x = j} {y = suc j} (s≤s ≤-refl) (≤-trans (<⇒≤ hl) (subst (λ q → L′ ≤ q) (sym hu) ≤-refl))

""" + s[k:]
pairs = [
 ("    <⇒≱ (s≤s z≤n) chain\n", "    <⇒≱ {x = L′} {y = suc L′} (s≤s ≤-refl) chain\n"),
 ("  walk j p b zero hf (node hl ch) u pk unp hu pk-inj unp-inj disj pk-cl unp-bnd = fuel≥1 j zero hf hl\n",
  "  walk j p b zero hf (node hl ch) u pk unp hu pk-inj unp-inj disj pk-cl unp-bnd = no-fuel j hf hl\n"),
 ("  walk j p b (suc f) hf (node hl ch) zero pk unp hu pk-inj unp-inj disj pk-cl unp-bnd = unp≥1 zero j hu hl\n",
  "  walk j p b (suc f) hf (node hl ch) zero pk unp hu pk-inj unp-inj disj pk-cl unp-bnd = no-unp j hu hl\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:50]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
