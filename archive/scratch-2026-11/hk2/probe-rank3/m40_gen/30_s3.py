#!/usr/bin/env python3
# 生成 M40 §3（★★ F27-cap / F27-cap⊥）并追加到模块。用法: 30_s3.py <模块路径>
import sys

PATH = sys.argv[1]
s = open(PATH, encoding='utf-8').read()
assert '-- §3 容量不等式' not in s, '§3 已经在文件里'

SEC3 = r'''--------------------------------------------------------------------------------
-- §3 容量不等式
--------------------------------------------------------------------------------

-- ★★ F27 容量: V = F27（3 维; 非零元全可逆, 切片至少 9 项）, W 由 w 张成、与 F27 正交。
--   对 ⟨3,3,3⟩ 的任何 r 项分解, 首因子落在 W 里的项数 N 满足 N + 11 ≤ r。
--   （= M38 的 ★★ cap-sub 取 d = 6、u = 2、n = 8: suc 2 + 8 = 11）
F27-cap : ∀ {r} (P : Fin r → Set) (P? : ∀ t → Dec (P t)) (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (∀ t (p : P t) → inSpan (λ s → at₃ (w s)) (ra ρ t)) →
  (yesCnt P?) + 11 ≤ r
F27-cap = cap-sub 6 2 8 w F27 orth F27-inj H₈

-- 取判据 P = 三条定义方程: 首因子（位置上的函数）满足 W-eq 的项数 N 满足 N + 11 ≤ r
F27-cap⊥ : ∀ {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (yesCnt (λ t → W-eq? (ra ρ t))) + 11 ≤ r
F27-cap⊥ ρ = F27-cap (λ t → W-eq (ra ρ t)) (λ t → W-eq? (ra ρ t)) ρ (λ t p → W-eq→span (ra ρ t) p)
'''

for chunk in SEC3.split('\n\n'):
    code = '\n'.join(l.split('--')[0] for l in chunk.split('\n'))
    assert code.count('(') == code.count(')'), ('括号不平衡', chunk[:60])
s = s.rstrip('\n') + '\n\n' + SEC3
open(PATH, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
