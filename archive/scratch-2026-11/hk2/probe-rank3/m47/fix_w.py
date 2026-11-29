p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
i = s.index("  -- 每一项的类与倍数: 非零的用 cov, 恒零的指到 n₁、倍数取 0\n")
k = s.index("  hroot : suc L′ ≤ zero + suc r′\n")
new = '''  -- 非零的第一因子: cov 给出类与倍数
  cls₁ : (i : Fin (suc r′)) (a : Fin d → Trit) → Σ (Fin d) (λ k → (a k) ≢ T₀) →
         Σ (Fin N) (λ q → Σ Trit (λ m → ∀ c → (a c) ≡ (m ⊗ sumFin (λ k → (δc c k) ⊗ (ω q k)))))
  cls₁ i a nz with cov a nz
  ... | (q , m , pr) = q , m , (λ c → trans (pr c) (cong (λ v → m ⊗ v) (sym (sumFin-δ (λ k → ω q k) c))))

  -- 恒零的第一因子: 指到 n₁, 倍数取 0
  cls₀ : (i : Fin (suc r′)) (a : Fin d → Trit) → (∀ k → (a k) ≡ T₀) →
         Σ (Fin N) (λ q → Σ Trit (λ m → ∀ c → (a c) ≡ (m ⊗ sumFin (λ k → (δc c k) ⊗ (ω q k)))))
  cls₀ i a z = n₁ , T₀ , (λ c → trans (z c) (sym (⊗-zeroˡ (sumFin (λ k → (δc c k) ⊗ (ω n₁ k))))))

  -- 每一项的类与倍数
  cls : (i : Fin (suc r′)) → Σ (Fin N) (λ q → Σ Trit (λ m → ∀ c → (ra ρ i c) ≡ (m ⊗ sumFin (λ k → (δc c k) ⊗ (ω q k)))))
  cls i with nz? {d} (ra ρ i)
  ... | inj₁ (k , hk) = cls₁ i (ra ρ i) (k , hk)
  ... | inj₂ z = cls₀ i (ra ρ i) z

'''
s = s[:i] + new + s[k:]
open(p, 'w', encoding='utf-8').write(s)
