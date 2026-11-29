#!/usr/bin/env python3
import sys
p = sys.argv[1]
s = open(p, encoding='utf-8').read()
a = s.index('-- 由 ★ SL-not-2: 非零矩阵的切片不是至多 2 个秩一项')
b = s.index('--------------------------------------------------------------------------------\n-- §2 单射')
new = r'''-- SliceSum 换成 M36 的 SL-not-2 要的形状「权 ⊗ (左 ⊗ 右)」（权取 T₁）
slice-eq′ : ∀ {A m} (s : SliceSum A m) → ∀ y z → SL A y z ≡ sumFin (λ u → (T₁ ⊗ ((sb s u y) ⊗ (sc s u z))))
slice-eq′ s y z =
  trans (slice-eq s y z) (sym (sumFin-cong (λ u → ⊗-identityˡ ((sb s u y) ⊗ (sc s u z))))))

-- 由 ★ SL-not-2: 非零矩阵的切片不是至多 2 个秩一项
nonzero-slice≥3 : ∀ A m → m ≤ 2 → NonZero A → SliceSum A m → ⊥
nonzero-slice≥3 A m le (x , a≢0) s =
  a≢0 (SL-not-2 A (λ _ → T₁) (sb s₂) (sc s₂) (slice-eq′ s₂) (proj₁ x) (proj₂ x))
  where
  s₂ : SliceSum A 2
  s₂ = slice-pad s 2 le

'''
s = s[:a] + new + s[b:]
open(p, 'w', encoding='utf-8').write(s)
print('ok')
