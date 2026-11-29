p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("E('-- 各层节点的基（原坐标 = V₁₁ 的基的坐标）')\n",
  "E('-- 上界是 1 时, 下标 fsuc i″ 不可能: 奇迹模式在这里不可靠（--cubical 下覆盖检查不往下展开）, 写成函数')\nE('no-s≤0 : ∀ m → suc m ≤ zero → ⊥')\nE('no-s≤0 m ()')\nE('')\nE('no-lt₁ : ∀ (i″ : Fin 3) → (toℕ (fsuc i″)) < 1 → ⊥')\nE('no-lt₁ i″ (s≤s h) = no-s≤0 _ h')\nE('')\nE('-- 各层节点的基（原坐标 = V₁₁ 的基的坐标）')\n"),
 ("""    E('nd%s = node (%s) (λ { fzero _ → 1 , I₁ , (λ { fzero → refl }) , nd%s ; (fsuc i″) () })' % (sub(q), lt(q + 1, 10), sub(q + 1)))\n""",
  """    E('nd%s = node (%s) (λ { fzero _ → 1 , I₁ , (λ { fzero → refl }) , nd%s ; (fsuc i″) h → ⊥-elim (no-lt₁ i″ h) })' % (sub(q), lt(q + 1, 10), sub(q + 1)))\n"""),
 ("open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s)\n", "open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s)\nopen import Data.Fin using (toℕ)\n"),
 ("--   ⊗-comm(Base.Trit) / Mat₃(Matrix3DetGF3)", "--   toℕ(Data.Fin) / ⊗-comm(Base.Trit) / Mat₃(Matrix3DetGF3)"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:50]
    s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
