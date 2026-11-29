p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
    ("  sym (trans (sumFin-cong (λ k → trans (cong (λ q → (c k) ⊗ q) (SL-eval (B k) a b k' k))\n",
     "  sym (trans (sumFin-cong (λ m → trans (cong (λ q → (c m) ⊗ q) (SL-eval (B m) a b k' k))\n"),
    ("                                      (TritSolver.solve 3 (λ cc m dd → (cc :* (m :* dd)) := ((cc :* m) :* dd)) refl (c k) (B k k' a) (δc b k))))\n",
     "                                      (TritSolver.solve 3 (λ cc mm dd → (cc :* (mm :* dd)) := ((cc :* mm) :* dd)) refl (c m) (B m k' a) (δc b k))))\n"),
    ("          (trans (sym (sumFin-⊗ʳ (λ k → (c k) ⊗ (B k k' a))) (δc b k))\n",
     "          (trans (sym (sumFin-⊗ʳ (λ m → (c m) ⊗ (B m k' a))) (δc b k))\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:70]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('ok')
