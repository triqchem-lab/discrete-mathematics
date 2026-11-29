#!/usr/bin/env python3
# 生成 M39 §1（★ rows-le: 切片分解上的鸽笼）并追加到模块。用法: 10_s1.py <模块路径>
import sys

PATH = sys.argv[1]
s = open(PATH, encoding='utf-8').read()
assert '-- §1 切片分解上的鸽笼' not in s, '§1 已经在文件里'

SEC1 = r'''--------------------------------------------------------------------------------
-- §1 切片分解上的鸽笼: 线性无关的行数 ≤ 项数
--------------------------------------------------------------------------------

-- 和的线性组合: Σ (aᵢ ⊕ 2·bᵢ) ≡ Σa ⊕ 2·Σb
sumFin-comb : ∀ {n} (a b : Fin n → Trit) →
  sumFin (λ i → (a i) ⊕ (T₂ ⊗ (b i))) ≡ (sumFin a) ⊕ (T₂ ⊗ (sumFin b))
sumFin-comb a b =
  trans (sumFin-add (λ i → a i) (λ i → T₂ ⊗ (b i)))
        (cong (λ v → (sumFin a) ⊕ v) (sumFin-scale T₂ b))

-- A 的 k 个切片（行 yₓ ↦ z ↦ SL A yₓ z）线性无关: 在所有 z 处为零的组合是零组合
RowsIndep : (A : Mat₃) → (k : ℕ) → (Fin k → Pos 3) → Set
RowsIndep A k y = ∀ (c : Fin k → Trit) → (∀ z → sumFin (λ (x : Fin k) → (c x) ⊗ (SL A (y x) z)) ≡ T₀) →
                 ∀ (x : Fin k) → c x ≡ T₀

-- ★ 行数下界: SL A 是 m 个秩一项之和, 且有 k 行线性无关 ⟹ k ≤ m
rows-le : ∀ {A m k} (s : SliceSum A m) (y : Fin k → Pos 3) → RowsIndep A k y → k ≤ m
rows-le {A} {m} {k} s y ind = lin-dim Φ Φ-inj
  where
  -- 系数向量 ↦ 第 t 项的系数在这 k 行上的值
  Φ : (Fin k → Trit) → (Fin m → Trit)
  Φ c t = sumFin (λ x → (c x) ⊗ (sb s t (y x)))

  -- 换序: Σₓ cₓ·SL A (yₓ) z = Σₜ (Σₓ cₓ·sbₜ (yₓ))·scₜ z
  swap : ∀ (c : Fin k → Trit) (z : Out 3) → sumFin (λ x → (c x) ⊗ (SL A (y x) z)) ≡ sumFin (λ t → (Φ c t) ⊗ (sc s t z))
  swap c z =
    trans (sumFin-cong (λ x → cong (λ v → (c x) ⊗ v) (slice-eq s (y x) z)))
    (trans (sumFin-cong (λ x → sym (sumFin-scale₃ (c x) (λ t → sb s t (y x)) (λ t → sc s t z))))
    (trans (sumFin-cong (λ x → sumFin-cong (λ t → sym (⊗-assoc (c x) (sb s t (y x)) (sc s t z)))))
          (sym (sumFin-swap₃ k m (λ x t → (c x) ⊗ (sb s t (y x))) (λ t → sc s t z)))))

  -- Φ 线性
  Φ-lin : ∀ (c c' : Fin k → Trit) (t : Fin m) → Φ (λ x → (c x) ⊕ (T₂ ⊗ (c' x))) t ≡ (Φ c t) ⊕ (T₂ ⊗ (Φ c' t))
  Φ-lin c c' t =
    trans (sumFin-cong (λ x → TritSolver.solve 4 (λ p q r t → ((p :+ (t :* q)) :* r) := ((p :* r) :+ (t :* (q :* r))))
                                  refl (c x) (c' x) (sb s t (y x)) T₂))
          (sumFin-comb (λ x → (c x) ⊗ (sb s t (y x))) (λ x → (c' x) ⊗ (sb s t (y x))))

  -- 行组合对系数线性
  lin : ∀ (c c' : Fin k → Trit) (z : Out 3) → sumFin (λ x → ((c x) ⊕ (T₂ ⊗ (c' x))) ⊗ (SL A (y x) z)) ≡
                    (sumFin (λ x → (c x) ⊗ (SL A (y x) z))) ⊕ (T₂ ⊗ (sumFin (λ x → (c' x) ⊗ (SL A (y x) z))))
  lin c c' z =
    trans (sumFin-cong (λ x → TritSolver.solve 4 (λ p q r t → ((p :+ (t :* q)) :* r) := ((p :* r) :+ (t :* (q :* r))))
                                  refl (c x) (c' x) (SL A (y x) z) T₂))
          (sumFin-comb (λ x → (c x) ⊗ (SL A (y x) z)) (λ x → (c' x) ⊗ (SL A (y x) z)))

  -- 像相同 ⟹ 行组合相同
  eq : ∀ (c c' : Fin k → Trit) → (∀ t → Φ c t ≡ Φ c' t) → ∀ z →
       sumFin (λ x → (c x) ⊗ (SL A (y x) z)) ≡ sumFin (λ x → (c' x) ⊗ (SL A (y x) z))
  eq c c' e z =
    trans (swap c z)
    (trans (sumFin-cong (λ t → cong (λ v → v ⊗ (sc s t z)) (e t))) (sym (swap c' z)))

  -- 行组合的差分为零
  van : ∀ (c c' : Fin k → Trit) → (∀ t → Φ c t ≡ Φ c' t) → ∀ z →
        sumFin (λ x → ((c x) ⊕ (T₂ ⊗ (c' x))) ⊗ (SL A (y x) z)) ≡ T₀
  van c c' e z =
    trans (lin c c' z)
    (trans (cong (λ v → v ⊕ (T₂ ⊗ (sumFin (λ x → (c' x) ⊗ (SL A (y x) z))))) (eq c c' e z))
          (⊕T₂ (sumFin (λ x → (c' x) ⊗ (SL A (y x) z)))))

  -- Φ 单射: 行无关
  Φ-inj : ∀ (c c' : Fin k → Trit) → (∀ t → Φ c t ≡ Φ c' t) → ∀ x → c x ≡ c' x
  Φ-inj c c' e x =
    ⊖-zero→≡ (c x) (c' x)
      (trans (cong (λ v → (c x) ⊕ v) (neg≡T₂⊗ (c' x)))
             (ind (λ x → (c x) ⊕ (T₂ ⊗ (c' x))) (van c c' e) x))
'''

for chunk in SEC1.split('\n\n'):
    code = '\n'.join(l.split('--')[0] for l in chunk.split('\n'))
    assert code.count('(') == code.count(')'), ('括号不平衡', chunk[:60])
s = s.rstrip('\n') + '\n\n' + SEC1
open(PATH, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
