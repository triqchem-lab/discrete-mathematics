#!/usr/bin/env python3
# M36 步骤 A (重写): SL-inner / SL-outer 各拆成三步带显式签名的小引理, 再串起来。读入 → 改 → 写回, 断言计数。
import sys

p = sys.argv[1]
s = open(p, encoding='utf-8').read()
n0 = len(s.encode('utf-8'))

a = s.index('-- 内层求和: 对 j 求和只剩 j = a')
b = s.index('-- ★ 求值公式')
assert a < b, (a, b)
new = r'''-- 内层求和: 对 j 求和只剩 j = a。三步: 求解器把 δ 挪到最前 → δc-sym 调成「固定指标在前」→ sumFin-δ
--   （每步带显式签名: 不给检查器留未赋值的元变量）
SL-inner₁ : ∀ (A : Mat₃) (i a k' : Fin 3) (c : Trit) →
  sumFin (λ j → (A i j) ⊗ ((δc i k') ⊗ ((δc j a) ⊗ c))) ≡
  sumFin (λ j → (δc j a) ⊗ ((A i j) ⊗ ((δc i k') ⊗ c)))
SL-inner₁ A i a k' c =
  sumFin-cong (λ j → TritSolver.solve 4 (λ p q r s → p :* (r :* (q :* s)) := q :* (p :* (r :* s)))
                        refl (A i j) (δc j a) (δc i k') c)

SL-inner₂ : ∀ (A : Mat₃) (i a k' : Fin 3) (c : Trit) →
  sumFin (λ j → (δc j a) ⊗ ((A i j) ⊗ ((δc i k') ⊗ c))) ≡
  sumFin (λ j → (δc a j) ⊗ ((A i j) ⊗ ((δc i k') ⊗ c)))
SL-inner₂ A i a k' c =
  sumFin-cong (λ j → cong (λ v → v ⊗ ((A i j) ⊗ ((δc i k') ⊗ c))) (δc-sym j a))

SL-inner₃ : ∀ (A : Mat₃) (i a k' : Fin 3) (c : Trit) →
  sumFin (λ j → (δc a j) ⊗ ((A i j) ⊗ ((δc i k') ⊗ c))) ≡ (A i a) ⊗ ((δc i k') ⊗ c)
SL-inner₃ A i a k' c = sumFin-δ (λ j → (A i j) ⊗ ((δc i k') ⊗ c)) a

SL-inner : ∀ (A : Mat₃) (i a k' : Fin 3) (c : Trit) →
  sumFin (λ j → (A i j) ⊗ ((δc i k') ⊗ ((δc j a) ⊗ c))) ≡ (A i a) ⊗ ((δc i k') ⊗ c)
SL-inner A i a k' c =
  trans (SL-inner₁ A i a k' c) (trans (SL-inner₂ A i a k' c) (SL-inner₃ A i a k' c))

-- 外层求和: 对 i 求和只剩 i = k'（同样的三步）
SL-outer₁ : ∀ (A : Mat₃) (a k' : Fin 3) (c : Trit) →
  sumFin (λ i → (A i a) ⊗ ((δc i k') ⊗ c)) ≡ sumFin (λ i → (δc i k') ⊗ ((A i a) ⊗ c))
SL-outer₁ A a k' c =
  sumFin-cong (λ i → TritSolver.solve 3 (λ p r s → p :* (r :* s) := r :* (p :* s))
                        refl (A i a) (δc i k') c)

SL-outer₂ : ∀ (A : Mat₃) (a k' : Fin 3) (c : Trit) →
  sumFin (λ i → (δc i k') ⊗ ((A i a) ⊗ c)) ≡ sumFin (λ i → (δc k' i) ⊗ ((A i a) ⊗ c))
SL-outer₂ A a k' c =
  sumFin-cong (λ i → cong (λ v → v ⊗ ((A i a) ⊗ c)) (δc-sym i k'))

SL-outer₃ : ∀ (A : Mat₃) (a k' : Fin 3) (c : Trit) →
  sumFin (λ i → (δc k' i) ⊗ ((A i a) ⊗ c)) ≡ (A k' a) ⊗ c
SL-outer₃ A a k' c = sumFin-δ (λ i → (A i a) ⊗ c) k'

SL-outer : ∀ (A : Mat₃) (a k' : Fin 3) (c : Trit) →
  sumFin (λ i → (A i a) ⊗ ((δc i k') ⊗ c)) ≡ (A k' a) ⊗ c
SL-outer A a k' c =
  trans (SL-outer₁ A a k' c) (trans (SL-outer₂ A a k' c) (SL-outer₃ A a k' c))

'''
s = s[:a] + new + s[b:]

old = "open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (oneIf-δc)"
if s.count(old) == 1:
    s = s.replace(old, "open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (oneIf-δc; δc-sym)")
else:
    assert s.count("using (oneIf-δc; δc-sym)") == 1

with open(p, 'w', encoding='utf-8') as fh:
    fh.write(s)
n1 = len(open(p, encoding='utf-8').read().encode('utf-8'))
print('→ %d → %d 字节, %d 行' % (n0, n1, s.count('\n') + 1))
