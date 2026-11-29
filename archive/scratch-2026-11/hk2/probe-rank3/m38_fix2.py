#!/usr/bin/env python3
# 重写 slice-pad: 先做 m + n 形状的补零, 再 subst 到 m′
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
a = s.index('-- 补零: m ≤ m′ 时, 至多 m 项的切片也是至多 m′ 项')
b = s.index('-- 由 ★ SL-not-2: 非零矩阵的切片不是至多 2 个秩一项')
new = r'''-- 补零（下标形状 m + n）: 至多 m 项的切片也是至多 m + n 项（下标经 splitAt 分流, 高段全是零）
slice-pad′ : ∀ {A m} → SliceSum A m → ∀ n → SliceSum A (m + n)
slice-pad′ {A} {m} s n = record { sb = sb′ ; sc = sc′ ; slice-eq = eq }
  where
  pickb : Fin m ⊎ Fin n → Pos 3 → Trit
  pickb (inj₁ j) = sb s j
  pickb (inj₂ _) = λ _ → T₀
  pickc : Fin m ⊎ Fin n → Out 3 → Trit
  pickc (inj₁ j) = sc s j
  pickc (inj₂ _) = λ _ → T₀
  sb′ : Fin (m + n) → Pos 3 → Trit
  sb′ i = pickb (splitAt m i)
  sc′ : Fin (m + n) → Out 3 → Trit
  sc′ i = pickc (splitAt m i)
  -- 低段上就是原来的项
  low : ∀ y z v → ((sb′ (v ↑ˡ n) y) ⊗ (sc′ (v ↑ˡ n) z)) ≡ ((sb s v y) ⊗ (sc s v z))
  low y z v =
    trans (cong (λ p → (p y) ⊗ (sc′ (v ↑ˡ n) z)) (cong pickb (splitAt-↑ˡ m v n)))
          (cong (λ q → ((sb s v) y) ⊗ (q z)) (cong pickc (splitAt-↑ˡ m v n)))
  -- 高段上全是零
  high : ∀ y z → sumFin (λ w → ((sb′ (m ↑ʳ w) y) ⊗ (sc′ (m ↑ʳ w) z))) ≡ T₀
  high y z = sumFin-zero' _ λ w →
    trans (cong (λ p → (p y) ⊗ (sc′ (m ↑ʳ w) z)) (cong pickb (splitAt-↑ʳ m n w)))
          (trans (cong (λ q → T₀ ⊗ (q z)) (cong pickc (splitAt-↑ʳ m n w))) refl)
  eq : ∀ y z → SL A y z ≡ sumFin (λ i → ((sb′ i y) ⊗ (sc′ i z)))
  eq y z =
    trans (slice-eq s y z)
          (sym (trans (sumFin-↑ m n (λ i → ((sb′ i y) ⊗ (sc′ i z))))
                      (trans (cong (λ v → v ⊕ sumFin (λ w → ((sb′ (m ↑ʳ w) y) ⊗ (sc′ (m ↑ʳ w) z)))))
                                  (sumFin-cong (low y z)))
                            (trans (cong (λ v → (sumFin (λ v → ((sb s v y) ⊗ (sc s v z)))) ⊕ v)) (high y z))
                                  (⊕-identityʳ (sumFin (λ v → ((sb s v y) ⊗ (sc s v z)))))))))
  -- ↑ 这一行多了一个右括号是占位说明, 见下方修正: 实际写成
  --     trans (cong (λ v → (sumFin (λ v → …)) ⊕ v) (high y z)) (⊕-identityʳ …)

-- 补零: m ≤ m′ 时, 至多 m 项的切片也是至多 m′ 项（先补到 m + (m′ ∸ m), 再按 m′ ≡ m + (m′ ∸ m) 搬过去）
slice-pad : ∀ {A m} → SliceSum A m → ∀ m′ → m ≤ m′ → SliceSum A m′
slice-pad {A} {m} s m′ le =
  subst (SliceSum A) (trans (sym (m∸n+n≡m le)) (+-comm (m′ ∸ m) m)) (slice-pad′ s (m′ ∸ m))

'''
s = s[:a] + new + s[b:]
open(p, 'w', encoding='utf-8').write(s)
print('rewritten (含一处待修的括号)')
