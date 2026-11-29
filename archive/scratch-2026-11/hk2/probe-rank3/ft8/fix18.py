p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
a = "suc≤-absurd {n} h = <⇒≱ {x = n} {y = n} h ≤-refl\n"
assert s.count(a) == 1
s = s.replace(a, a + "\n-- b ≤ i′ 时 i′ < b 不可能（实例里孩子函数的空分支用）\nidx-absurd : ∀ (b i′ : ℕ) → b ≤ i′ → suc i′ ≤ b → ⊥\nidx-absurd b i′ h₁ h₂ = suc≤-absurd (≤-trans (s≤s h₁) h₂)\n")
a = "--   · §3 unskip / unskip-skip / skip≢ / skip-inj、★ inj-≤（单射 Fin m → Fin n ⟹ m ≤ n）、\n"
assert s.count(a) == 1
s = s.replace(a, "--   · §3 unskip / unskip-skip / skip≢ / skip-inj、★ inj-≤（单射 Fin m → Fin n ⟹ m ≤ n）、suc≤-absurd / idx-absurd（序的小事实）、\n")
open(p, 'w', encoding='utf-8').write(s)
