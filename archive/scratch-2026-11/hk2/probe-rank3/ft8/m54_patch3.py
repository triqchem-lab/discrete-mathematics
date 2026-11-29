p = 'TensorRankTransportGF3.agda'
s = open(p, encoding='utf-8').read()
a = s.index("-- ★ 右复合落在第二变元: SL (M·R) y z = Σ_i αR R (pos₉ y) i ⊗ SL M (unpos i) z\nSL-·ʳ :")
b = s.index("-- ★ 转置对换两个变元")
new = r'''-- ★ 右复合落在第二变元: SL (M·R) y z = Σ_i αR R (pos₉ y) i ⊗ SL M (unpos i) z
SL-·ʳ : ∀ M R (y : Pos 3) (z : Out 3) → (SL (M ·₃ R) y z) ≡ sumFin (λ i → (αR R (pos₉ y) i) ⊗ (SL M (unpos i) z))
SL-·ʳ M R (a , b) (k' , k) =
  trans (SL-eval (M ·₃ R) a b k' k)
        (trans (cong (λ v → v ⊗ (δc b k)) (sumFin-cong (λ p → ⊗-comm (M k' p) (R p a))))
              (trans (sym (sumFin-⊗ʳ (λ p → (R p a) ⊗ (M k' p)) (δc b k)))
                    (trans (sumFin-cong (λ p → TritSolver.solve 3 (λ r m d → (r :* m) :* d := r :* (m :* d)) refl (R p a) (M k' p) (δc b k)))
                          (trans (sym (sumFin-cong (λ p → collapseʳ (R p a) (M k' p) b k))) comb′))))
  where
  -- 右端: 二重和逐点读成 Fin 9 上的和, 再由 combine 合起来
  comb′ : sumFin (λ p → sumFin (λ q → ((R p a) ⊗ (δc q b)) ⊗ ((M k' p) ⊗ (δc q k)))) ≡
          sumFin (λ i → (αR R (pos₉ (a , b)) i) ⊗ (SL M (unpos i) (k' , k)))
  comb′ = trans (sym (sumFin-combine 3 3 G)) (sumFin-cong (λ p → sumFin-cong (λ q → G-eqʳ M R a b k' k p q)))
    where
    G : Fin 9 → Trit
    G i = (αR R (pos₉ (a , b)) i) ⊗ (SL M (unpos i) (k' , k))

-- ★ 左复合落在第三变元: SL (X·M) y z = Σ_j βT X (pos₉ z) j ⊗ SL M y (unpos j)
SL-·ˡ : ∀ X M (y : Pos 3) (z : Out 3) → (SL (X ·₃ M) y z) ≡ sumFin (λ j → (βT X (pos₉ z) j) ⊗ (SL M y (unpos j)))
SL-·ˡ X M (a , b) (k' , k) =
  trans (SL-eval (X ·₃ M) a b k' k)
        (trans (sym (sumFin-⊗ʳ (λ p → (X k' p) ⊗ (M p a)) (δc b k)))
              (trans (sym (sumFin-cong (λ p → TritSolver.solve 3 (λ x m d → (x :* m) :* d := x :* (m :* d)) refl (X k' p) (M p a) (δc b k))))
                    (trans (sym (sumFin-cong (λ p → collapseˡ (X k' p) (M p a) b k))) comb′)))
  where
  comb′ : sumFin (λ p → sumFin (λ q → ((δc k q) ⊗ (X k' p)) ⊗ ((M p a) ⊗ (δc b q)))) ≡
          sumFin (λ j → (βT X (pos₉ (k' , k)) j) ⊗ (SL M (a , b) (unpos j)))
  comb′ = trans (sym (sumFin-combine 3 3 G)) (sumFin-cong (λ p → sumFin-cong (λ q → G-eqˡ X M a b k' k p q)))
    where
    G : Fin 9 → Trit
    G j = (βT X (pos₉ (k' , k)) j) ⊗ (SL M (a , b) (unpos j))

'''
s = s[:a] + new + s[b:]
open(p, 'w', encoding='utf-8').write(s)
print('M54 源: %d 字符, %d 行' % (len(s), s.count('\n')))
