p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
i = s.index("sumFin-cut (suc m) n f =\n")
k = s.index("--------------------------------------------------------------------------------\n-- §2 补零项")
new = """sumFin-cut (suc m) n f = trans (cong₂ _⊕_ refl (sumFin-cut m n (λ i → f (fsuc i)))) X
  where
  -- 归纳假设的两段
  P = sumFin (λ (i : Fin m) → f (fsuc (i ↑ˡ n)))
  Q = sumFin (λ (j : Fin n) → f (fsuc (m ↑ʳ j)))

  -- 右端的两段按定义展开: 前 m+1 项之和 = 首项 ⊕ P, 后 n 项之和 = Q
  X : ((f fzero) ⊕ (P ⊕ Q)) ≡ ((sumFin (λ (i : Fin (suc m)) → f (i ↑ˡ n))) ⊕ (sumFin (λ (j : Fin n) → f ((suc m) ↑ʳ j))))
  X = sym (⊕-assoc (f fzero) P Q)

"""
s = s[:i] + new + s[k:]
open(p, 'w', encoding='utf-8').write(s)
