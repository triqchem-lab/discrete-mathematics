p = '/tmp/hk2/probe-rank3/m47/m47_s1.agda'
s = open(p, encoding='utf-8').read()
i = s.index('-- ★★ 回溯树（mask = 整条路径）上的张量至少 L 项。根上的基取单位矩阵。')
tail = r'''-- ★★ 回溯树（mask = 整条路径）上的张量至少 L 项。根上的基取单位矩阵。
bt-sound : ∀ {N L d} (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) (n₁ : Fin N) →
  (∀ (a : Fin d → Trit) → Σ (Fin d) (λ k → (a k) ≢ T₀) → Σ (Fin N) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω i k))))) →
  BT N L d ω Y Z T zero d (λ c k → δc c k) N → ∀ r (ρ : RankLE (Fin d) Y Z T r) → L ≤ r
bt-sound {N} {zero} ω Y Z T n₁ cov tree r ρ = z≤n
bt-sound {N} {suc L′} ω Y Z T n₁ cov tree zero ρ =
  ⊥-elim (zero-sound ω Y Z T n₁ zero d (λ c k → δc c k) N (toℕ<n n₁) (s≤s z≤n) tree ρ₀)
  where
  ρ₀ = rank-cong (λ c y z → sumFin-δ (λ k → T k y z) c) ρ
bt-sound {N} {suc L′} ω Y Z T n₁ cov tree (suc r′) ρ = ≤-trans hroot (≤-reflexive (+-identityʳ (suc r′)))
  where
  ρ₀ = rank-cong (λ c y z → sumFin-δ (λ k → T k y z) c) ρ

  -- 每一项的类与倍数: 非零的用 cov, 恒零的指到 n₁、倍数取 0
  cls : (i : Fin (suc r′)) → Σ (Fin N) (λ q → Σ Trit (λ m → ∀ c → (ra ρ i c) ≡ (m ⊗ sumFin (λ k → (δc c k) ⊗ (ω q k)))))
  cls i with nz? {d} (ra ρ i)
  ... | inj₁ (k , hk) with cov (ra ρ i) (k , hk)
  ...   | (q , m , pr) = q , m , (λ c → trans (pr c) (cong (λ v → m ⊗ v) (sumFin-δ (λ k → ω q k) c)))
  ... | inj₂ z = n₁ , T₀ , (λ c → trans (z c) (sym (⊗-zeroˡ (sumFin (λ k → (δc c k) ⊗ (ω n₁ k))))))

  hroot : suc L′ ≤ suc r′ + zero
  hroot = sound ω Y Z T n₁ zero d (λ c k → δc c k) N tree (suc r′) ρ₀ (λ i → proj₁ (cls i)) (λ i → proj₁ (proj₂ (cls i)))
           (λ i c → proj₂ (proj₂ (cls i)) c) (λ i → toℕ<n (proj₁ (cls i))) (s≤s z≤n)
'''
s = s[:i] + tail
pairs = [
 ("  hj′ = subst (λ q → j + q ≤ j) (n≤0⇒n≡0 (hyp ρ)) (≤-reflexive (+-identityʳ j))\n",
  "  hj′ = subst (λ q → j + q ≤ j) (sym (n≤0⇒n≡0 (hyp ρ))) (≤-reflexive (+-identityʳ j))\n"),
 ("""  inv′ j′ c′ =
    trans (sumFin-cong (λ c → cong (λ q → (S c′ c) ⊗ q) (inv (skip t j′) c)))
          (trans (sym (sumFin-scale (μ (skip t j′)) (λ c → (S c′ c) ⊗ sumFin (λ k → (A c k) ⊗ (ω (cl (skip t j′)) k)))))
                (cong (λ q → (μ′ j′) ⊗ q) (sumFin-swap-lin _ _ (S c′) (λ k c → A c k) (ω (cl (skip t j′))))))
""",
  """  inv′ j′ c′ =
    trans (sumFin-cong (λ c → trans (cong (λ q → (S c′ c) ⊗ q) (inv (skip t j′) c))
                                  (TritSolver.solve 3 (λ sc mm ww → (sc :* (mm :* ww)) := (mm :* (sc :* ww))) refl (S c′ c) (μ′ j′) (sumFin (λ k → (A c k) ⊗ (ω (cl′ j′) k))))))
          (trans (sumFin-scale (μ′ j′) (λ c → (S c′ c) ⊗ sumFin (λ k → (A c k) ⊗ (ω (cl′ j′) k))))
                (cong (λ q → (μ′ j′) ⊗ q) (sumFin-swap-lin _ _ (S c′) (λ k c → A c k) (ω (cl′ j′)))))
"""),
 ("open import Sovereign.Base.Trit using (Trit; T₀; _⊗_; ⊗-zeroˡ)\n",
  "open import Sovereign.Base.Trit using (Trit; T₀; _⊗_; ⊗-zeroˡ)\nopen import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)\nopen TritSolver using (_:=_; _:*_) renaming (con to conₜ)\n"),
 ("open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale; sumFin-swap-lin; rank-cong; _≡ₜ?_)\n",
  "open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale; sumFin-swap-lin; rank-cong; _≡ₜ?_; skip)\n"),
 ("--   rank-cong·sumFin-scale·sumFin-swap-lin·_≡ₜ?_(TensorRankAlgebraGF3, M23)",
  "--   rank-cong·sumFin-scale·sumFin-swap-lin·_≡ₜ?_·skip(TensorRankAlgebraGF3, M23)"),
 ("--   sumFin·sumFin-cong(GF3LaplacianN) / ⊗-zeroˡ·⊗-zeroʳ(Base.Trit) /",
  "--   sumFin·sumFin-cong(GF3LaplacianN) / ⊗-zeroˡ(Base.Trit) / TritSolver(RingTheory/TritStdlibRing) /"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print(s.count('\n'), '行')
