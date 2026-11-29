p = 'TensorRankTransportGF3.agda'
s = open(p, encoding='utf-8').read()
a = s.index("-- ★ 右复合落在第二变元")
b = s.index("--------------------------------------------------------------------------------\n-- §5 搬运定理")
new = r'''-- 内层对第二分量求和: δ 把它钉住
collapseʳ : ∀ (r m : Trit) (b k : Fin 3) →
  sumFin (λ q → ((r ⊗ (δc q b)) ⊗ (m ⊗ (δc q k)))) ≡ (r ⊗ (m ⊗ (δc b k)))
collapseʳ r m b k =
  trans (sumFin-cong (λ q → TritSolver.solve 4 (λ rr d1 mm d2 → (rr :* d1) :* (mm :* d2) := d1 :* (rr :* (mm :* d2))) refl r (δc q b) m (δc q k)))
        (trans (sumFin-cong (λ q → cong (λ v → v ⊗ (r ⊗ (m ⊗ (δc q k)))) (δc-sym q b)))
              (sumFin-δ (λ q → r ⊗ (m ⊗ (δc q k))) b))

-- 内层对第二分量求和: δ 在最前, 直接钉住
collapseˡ : ∀ (x m : Trit) (b k : Fin 3) →
  sumFin (λ q → ((δc k q) ⊗ x) ⊗ (m ⊗ (δc b q))) ≡ (x ⊗ (m ⊗ (δc b k)))
collapseˡ x m b k =
  trans (sumFin-cong (λ q → TritSolver.solve 4 (λ d xx mm d2 → (d :* xx) :* (mm :* d2) := d :* (xx :* (mm :* d2))) refl (δc k q) x m (δc b q)))
        (sumFin-δ (λ q → x ⊗ (m ⊗ (δc b q))) k)

-- Fin 9 上的和经 combine 读成二重和: 逐点的核对
G-eqʳ : ∀ M R (a b k' k : Fin 3) (p q : Fin 3) →
  ((R p a) ⊗ (δc q b)) ⊗ ((M k' p) ⊗ (δc q k)) ≡
  ((αR R (pos₉ (a , b)) (combine p q)) ⊗ (SL M (unpos (combine p q)) (k' , k)))
G-eqʳ M R a b k' k p q = cong₂ (λ u v → u ⊗ v) part₁ part₂
  where
  part₁ : (αR R (pos₉ (a , b)) (combine p q)) ≡ ((R p a) ⊗ (δc q b))
  part₁ =
    cong₂ (λ u v → u ⊗ v)
      (cong₂ (λ u v → R u v) (cong proj₁ (unpos-combine p q)) (cong proj₁ (unpos-combine a b)))
      (cong₂ (λ u v → δc u v) (cong proj₂ (unpos-combine p q)) (cong proj₂ (unpos-combine a b)))
  part₂ : (SL M (unpos (combine p q)) (k' , k)) ≡ ((M k' p) ⊗ (δc q k))
  part₂ =
    trans (SL-eval M (proj₁ (unpos (combine p q))) (proj₂ (unpos (combine p q))) k' k)
          (cong₂ (λ u v → (M k' u) ⊗ (δc v k)) (cong proj₁ (unpos-combine p q)) (cong proj₂ (unpos-combine p q)))

G-eqˡ : ∀ X M (a b k' k : Fin 3) (p q : Fin 3) →
  ((δc k q) ⊗ (X k' p)) ⊗ ((M p a) ⊗ (δc b q)) ≡
  ((βT X (pos₉ (k' , k)) (combine p q)) ⊗ (SL M (a , b) (unpos (combine p q))))
G-eqˡ X M a b k' k p q = cong₂ (λ u v → u ⊗ v) part₁ part₂
  where
  part₁ : (βT X (pos₉ (k' , k)) (combine p q)) ≡ ((δc k q) ⊗ (X k' p))
  part₁ =
    cong₂ (λ u v → u ⊗ v)
      (cong₂ (λ u v → δc u v) (cong proj₂ (unpos (combine k' k))) (cong proj₂ (unpos-combine p q)))
      (cong₂ (λ u v → X u v) (cong proj₁ (unpos (combine k' k))) (cong proj₁ (unpos-combine p q)))
  part₂ : (SL M (a , b) (unpos (combine p q))) ≡ ((M p a) ⊗ (δc b q))
  part₂ =
    trans (SL-eval M a b (proj₁ (unpos (combine p q))) (proj₂ (unpos (combine p q))))
          (cong₂ (λ u v → (M u a) ⊗ (δc b v)) (cong proj₁ (unpos-combine p q)) (cong proj₂ (unpos-combine p q)))

-- ★ 右复合落在第二变元: SL (M·R) y z = Σ_i αR R (pos₉ y) i ⊗ SL M (unpos i) z
SL-·ʳ : ∀ M R (y : Pos 3) (z : Out 3) → (SL (M ·₃ R) y z) ≡ sumFin (λ i → (αR R (pos₉ y) i) ⊗ (SL M (unpos i) z))
SL-·ʳ M R (a , b) (k' , k) =
  trans (SL-eval (M ·₃ R) a b k' k)
        (trans (cong (λ v → v ⊗ (δc b k)) (sumFin-cong (λ p → ⊗-comm (M k' p) (R p a))))
              (trans (sym (sumFin-⊗ʳ (λ p → (R p a) ⊗ (M k' p)) (δc b k)))
                    (trans (sumFin-cong (λ p → TritSolver.solve 3 (λ r m d → (r :* m) :* d := r :* (m :* d)) refl (R p a) (M k' p) (δc b k)))
                          (trans (sym (sumFin-cong (λ p → collapseʳ (R p a) (M k' p) b k)))
                                (trans (sym (sumFin-combine 3 3 (λ i → (αR R (pos₉ (a , b)) i) ⊗ (SL M (unpos i) (k' , k)))))
                                      (sumFin-cong (λ p → sumFin-cong (λ q → G-eqʳ M R a b k' k p q))))))))

-- ★ 左复合落在第三变元: SL (X·M) y z = Σ_j βT X (pos₉ z) j ⊗ SL M y (unpos j)
SL-·ˡ : ∀ X M (y : Pos 3) (z : Out 3) → (SL (X ·₃ M) y z) ≡ sumFin (λ j → (βT X (pos₉ z) j) ⊗ (SL M y (unpos j)))
SL-·ˡ X M (a , b) (k' , k) =
  trans (SL-eval (X ·₃ M) a b k' k)
        (trans (sym (sumFin-⊗ʳ (λ p → (X k' p) ⊗ (M p a)) (δc b k)))
              (trans (sym (sumFin-cong (λ p → TritSolver.solve 3 (λ x m d → (x :* m) :* d := x :* (m :* d)) refl (X k' p) (M p a) (δc b k))))
                    (trans (sym (sumFin-cong (λ p → collapseˡ (X k' p) (M p a) b k)))
                          (trans (sym (sumFin-combine 3 3 (λ j → (βT X (pos₉ (k' , k)) j) ⊗ (SL M (a , b) (unpos j)))))
                                (sumFin-cong (λ p → sumFin-cong (λ q → G-eqˡ X M a b k' k p q)))))))

-- ★ 转置对换两个变元
SL-ᵀ : ∀ M (y : Pos 3) (z : Out 3) → (SL (tr₃ M) y z) ≡ (SL M z y)
SL-ᵀ M (a , b) (k' , k) = trans (cong₂ (λ u v → u ⊗ v) refl (δc-sym b k)) (sym (SL-eval M k' k a b))

-- 乘积转置的换位: X·Yᵀ = (Y·Xᵀ)ᵀ
·-ᵀ : ∀ X Y (i j : Fin 3) → ((X ·₃ (tr₃ Y)) i j) ≡ ((tr₃ (Y ·₃ (tr₃ X))) i j)
·-ᵀ X Y i j = sumFin-cong (λ k → ⊗-comm (X i k) (Y j k))

'''
s = s[:a] + new + s[b:]
a = s.index("PLACEHOLDER")
b = s.index("--------------------------------------------------------------------------------\n-- §6 叶子的基读成规范平面的基")
new2 = r'''-- ★★ 无转置: 逐项 B′_k = Li·C_k·Ri ⟹ C 上的分解给出 TB B′ 的分解
transport-mat : ∀ {e r} (C : Fin e → Mat₃) (Li Ri : Mat₃) (B′ : Fin e → Mat₃) →
  (∀ k i j → ((Li ·₃ (C k)) ·₃ Ri) i j ≡ (B′ k i j)) →
  RankLE (Fin e) (Pos 3) (Out 3) (λ k y z → SL (C k) y z) r → RankLE (Fin e → Trit) (Pos 3) (Out 3) (TB B′) r
transport-mat C Li Ri B′ hB ρ =
  transport (λ k y z → SL (C k) y z) (αR Ri) (βT Li) B′
    (λ k y z → trans (SL-cong (B′ k) ((Li ·₃ (C k)) ·₃ Ri) y z (λ i j → sym (hB k i j)))
                     (trans (SL-·ʳ (Li ·₃ (C k)) Ri y z)
                            (sumFin-cong (λ i → cong (λ w → (αR Ri (pos₉ y) i) ⊗ w) (SL-·ˡ Li (C k) (unpos i) z)))))
    ρ

-- ★★ 有转置: 逐项 B′_k = Li·(C_k)ᵀ·Ri ⟹ C 上的分解给出 TB B′ 的分解。两个变元是交叉的:
--    SL (B′_k) y z = Σ_i αR Ri y i ⊗ Σ_j αR (Liᵀ) z j ⊗ SL (C_k) (unpos j) (unpos i), 所以源张量取 S k y z = SL (C_k) z y
transport-matᵀ {e} {r} C Li Ri B′ hB ρ =
  transport S (αR Ri) (αR (tr₃ Li)) B′
    (λ k y z → trans (SL-cong (B′ k) ((Li ·₃ (tr₃ (C k))) ·₃ Ri) y z (λ i j → sym (hB k i j)))
                     (trans (SL-·ʳ (Li ·₃ (tr₃ (C k))) Ri y z)
                            (sumFin-cong (λ i → cong (λ w → (αR Ri (pos₉ y) i) ⊗ w)
                              (trans (SL-cong (Li ·₃ (tr₃ (C k))) (tr₃ (C k ·₃ (tr₃ Li))) (unpos i) z (·-ᵀ Li (C k)))
                                     (trans (SL-ᵀ (C k ·₃ (tr₃ Li)) (unpos i) z)
                                            (SL-·ʳ (C k) (tr₃ Li) z (unpos i))))))))
    (swap-yz (λ k y z → SL (C k) y z) ρ)
  where
  S : Fin e → Pos 3 → Out 3 → Trit
  S k y z = SL (C k) z y

'''
s = s[:a] + new2 + s[b:]
assert '= ?' not in s and 'PLACEHOLDER' not in s
open(p, 'w', encoding='utf-8').write(s)
print('M54 源: %d 字符, %d 行' % (len(s), s.count('\n')))
