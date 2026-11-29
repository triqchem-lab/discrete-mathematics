p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
i = s.index('--------------------------------------------------------------------------------\n-- §4 零项分解走不到叶子')
k = s.index('--------------------------------------------------------------------------------\n-- §5 树上的分解')
new4 = '''--------------------------------------------------------------------------------
-- §4 零项分解走不到叶子
--------------------------------------------------------------------------------

-- ★ 节点上放一个零项分解: 叶子的界 ≤ 0 而深度 < L, 矛盾; 内部节点随便往下走一步（沿用同一个下标）。
--   i₀ 是往下走用的候选下标, hn 说它在当前节点的上界之内。
--   f 是燃料（j + f ≡ L）: 内部节点深度 < L−1 保证 f ≥ 1, 所以可以按 f 做结构递归
--   （子树是从「孩子函数」里取出来的, 终止检查器看不见它变小）。
zero-sound : ∀ {N L d} (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) (i₀ : Fin N) →
  ∀ (j e : ℕ) (A : Fin e → Fin d → Trit) (b : ℕ) → (toℕ i₀) < b → (f : ℕ) → j + f ≡ L →
  BT N L d ω Y Z T j e A b → RankLE (Fin e) Y Z (λ c y z → sumFin (λ k → (A c k) ⊗ (T k y z))) zero → ⊥
zero-sound {N} {L} {d} ω Y Z T i₀ j e A b hn f (leaf hb hj hyp hcl) ρ = <⇒≱ hj hL
  where
  -- j + hb = j
  hj′ : j + hb ≤ j
  hj′ = subst (λ q → j + q ≤ j) (sym (n≤0⇒n≡0 (hyp ρ))) (≤-reflexive (+-identityʳ j))

  hL : L ≤ j
  hL = ≤-trans hcl hj′
zero-sound {N} {L} {d} ω Y Z T i₀ j e A b hn zero hf (node hl ch) ρ = <-irrefl refl (subst (λ q → suc j < q) hLj hl)
  where
  -- 没有燃料: j = L, 而内部节点要求 suc j < L
  hLj : L ≡ j
  hLj = sym (trans hf (+-identityʳ j))
zero-sound {N} {L} {d} ω Y Z T i₀ j e A b hn (suc f′) hf (node hl ch) ρ =
  zero-sound ω Y Z T i₀ (suc j) e′ A′ (suc (toℕ i₀)) (s≤s ≤-refl) f′ hf′ hl sub (res T A S ρ)
  where
  hf′ : suc j + f′ ≡ L
  hf′ = trans (sym (+-suc j f′)) hf
  ch′ = ch i₀ hn
  e′ = proj₁ ch′
  S = proj₁ (proj₂ ch′)
  A′ = λ c′ k → sumFin (λ c → (S c′ c) ⊗ (A c k))
  sub = proj₂ (proj₂ (proj₂ ch′))

'''
s = s[:i] + new4 + s[k:]
pairs = [
 # leaf 构造子加深度 < L
 ("  leaf : ∀ {j e A b} (hb : ℕ) (hyp :", "  leaf : ∀ {j e A b} (hb : ℕ) (hj : j < L) (hyp :"),
 ("--   leaf: 叶子上的张量（按 A 限制）至少 hb 项, 且 j + hb ≥ L。\n",
  "--   leaf: 叶子上的张量（按 A 限制）至少 hb 项, j + hb ≥ L, 且深度 < L（验证端: 内部节点深度 < L−1）。\n"),
 # sound: 结论写成 j + r
 ("  1 ≤ r → L ≤ r + j\n", "  1 ≤ r → L ≤ j + r\n"),
 ("       (∀ i → (toℕ (cl″ i)) < suc (toℕ i′)) → L ≤ suc r″ + j\n", "       (∀ i → (toℕ (cl″ i)) < suc (toℕ i′)) → L ≤ j + suc r″\n"),
 ("  go zero ρ₀ cl₀ μ₀ inv₀ bnd₀ = ⊥-elim (zero-sound {N} {L} {d} ω Y Z T i′ (suc j) e′ A′ (suc (toℕ i′)) (s≤s ≤-refl) hl sub ρ₀)\n",
  "  go zero ρ₀ cl₀ μ₀ inv₀ bnd₀ = ⊥-elim (zero-sound {N} {L} {d} ω Y Z T i′ (suc j) e′ A′ (suc (toℕ i′)) (s≤s ≤-refl) (L ∸ suc j) (m+[n∸m]≡n (<⇒≤ hl)) hl sub ρ₀)\n"),
 ("  go (suc r″) ρ₁ cl₁ μ₁ inv₁ bnd₁ = ≤-trans hstep (≤-reflexive eq-arith)\n", "  go (suc r″) ρ₁ cl₁ μ₁ inv₁ bnd₁ = ≤-trans hstep (≤-reflexive (sym (+-suc j r″)))\n"),
 ("    hstep : L ≤ r″ + suc j\n", "    hstep : L ≤ suc j + r″\n"),
 ("    eq-arith : r″ + suc j ≡ suc r″ + j\n    eq-arith = +-suc r″ j\n", ""),
 # bt-sound
 ("  ⊥-elim (zero-sound ω Y Z T n₁ zero d (λ c k → δc c k) N (toℕ<n n₁) (s≤s z≤n) tree ρ₀)\n",
  "  ⊥-elim (zero-sound {N} {suc L′} {d} ω Y Z T n₁ zero d (λ c k → δc c k) N (toℕ<n n₁) L′ refl (s≤s z≤n) tree ρ₀)\n"),
 ("bt-sound {N} {suc L′} {d} ω Y Z T n₁ cov tree (suc r′) ρ = ≤-trans hroot (≤-reflexive (+-identityʳ (suc r′)))\n",
  "bt-sound {N} {suc L′} {d} ω Y Z T n₁ cov tree (suc r′) ρ = ≤-trans hroot (≤-reflexive (+-identityˡ (suc r′)))\n"),
 ("  hroot : suc L′ ≤ suc r′ + zero\n", "  hroot : suc L′ ≤ zero + suc r′\n"),
 # imports
 ("open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; <⇒≱; +-monoʳ-≤; +-suc; +-identityʳ; n≤0⇒n≡0; ≰⇒≥; _≤?_)\n",
  "open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; <⇒≱; <⇒≤; <-irrefl; +-monoʳ-≤; +-suc; +-identityˡ; +-identityʳ; n≤0⇒n≡0; m+[n∸m]≡n; ≰⇒≥; _≤?_)\n"),
 ("--   ≤-refl·≤-trans·≤-reflexive·<⇒≱·+-monoʳ-≤·+-suc·+-identityʳ·n≤0⇒n≡0·≰⇒≥·_≤?_(stdlib Data.Nat.Properties)。",
  "--   ≤-refl·≤-trans·≤-reflexive·<⇒≱·<⇒≤·<-irrefl·+-monoʳ-≤·+-suc·+-identityˡ·+-identityʳ·n≤0⇒n≡0·m+[n∸m]≡n·≰⇒≥·_≤?_(stdlib Data.Nat.Properties)。"),
 ("--   · §4 ★ zero-sound: 深度 < L 的节点上放零项分解, 子树必矛盾;\n",
  "--   · §4 ★ zero-sound: 节点上放零项分解, 按燃料做结构递归, 子树必矛盾;\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:70]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print(s.count('\n'), '行')
