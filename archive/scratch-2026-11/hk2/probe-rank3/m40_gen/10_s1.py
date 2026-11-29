#!/usr/bin/env python3
# 生成 M40 §1（F27 的参数化、单射、26 个非零元全可逆）并追加到模块。用法: 10_s1.py <模块路径>
import sys

PATH = sys.argv[1]
s = open(PATH, encoding='utf-8').read()
assert '-- §1 F27 的参数化' not in s, '§1 已经在文件里'

FIN3 = ('fzero', '(fsuc fzero)', '(fsuc (fsuc fzero))')
TRIT = ('T₀', 'T₁', 'T₂')

N_ROWS = ((0, 0, 1), (1, 0, 1), (0, 1, 0))
N2_ROWS = ((0, 1, 0), (0, 1, 1), (1, 0, 1))


def mat_clauses(name, rows):
    out = []
    for i in range(3):
        for j in range(3):
            out.append('%s %s %s = %s' % (name, FIN3[i], FIN3[j], TRIT[rows[i][j]]))
    return '\n'.join(out)


DET_CLAUSES = []
for x in TRIT:
    for y in TRIT:
        for z in TRIT:
            if (x, y, z) == ('T₀', 'T₀', 'T₀'):
                DET_CLAUSES.append('... | T₀ | T₀ | T₀ = ⊥-elim (nz (refl , (refl , refl)))')
            else:
                DET_CLAUSES.append('... | %s | %s | %s = λ ()' % (x, y, z))

SEC1 = r'''--------------------------------------------------------------------------------
-- §1 F27 的参数化、单射、26 个非零元全可逆
--------------------------------------------------------------------------------

-- N: x³ + 2x + 2 的友矩阵
N₃ : Mat₃
NCL
-- N² = N·N
N²₃ : Mat₃
N2CL
-- F27 的三个基矩阵: I、N、N²
F27 : Fin 3 → Mat₃
F27 fzero = I₃
F27 (fsuc fzero) = N₃
F27 (fsuc (fsuc fzero)) = N²₃

-- 三个参数的线性组合在位置 (i, j) 的读法（去掉 sumFin 的零尾）
par-pick : ∀ (B : Fin 3 → Mat₃) (c : Fin 3 → Trit) (i j : Fin 3) →
  (par B c) i j ≡ ((c fzero) ⊗ (B fzero i j)) ⊕
                 (((c (fsuc fzero)) ⊗ (B (fsuc fzero) i j)) ⊕ ((c (fsuc (fsuc fzero))) ⊗ (B (fsuc (fsuc fzero)) i j)))
par-pick B c i j = sumFin-sum₃ (λ k → (c k) ⊗ (B k i j))

-- 显式的三值参数化（行指标是系数: x·I + y·N + z·N²）
par-val : Trit → Trit → Trit → Mat₃
par-val x y z i j = (x ⊗ (I₃ i j)) ⊕ ((y ⊗ (N₃ i j)) ⊕ (z ⊗ (N²₃ i j)))

par-read : ∀ (c : Fin 3 → Trit) (i j : Fin 3) →
  (par F27 c) i j ≡ (par-val (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero)))) i j
par-read c i j = par-pick F27 c i j

-- 三项和为零、其中两个位置上的系数是 0 ⟹ 第三个位置上的值为零（整系数环恒等式 x·1 + y·0 + z·0 = x）
tri₀ : ∀ x y z → ((x ⊗ T₁) ⊕ ((y ⊗ T₀) ⊕ (z ⊗ T₀))) ≡ T₀ → x ≡ T₀
tri₀ x y z h =
  trans (TritSolver.solve 3 (λ p q r → p := (p :* conₜ T₁) :+ ((q :* conₜ T₀) :+ (r :* conₜ T₀))) refl x y z) h

tri₁ : ∀ x y z → ((x ⊗ T₀) ⊕ ((y ⊗ T₁) ⊕ (z ⊗ T₀))) ≡ T₀ → y ≡ T₀
tri₁ x y z h =
  trans (TritSolver.solve 3 (λ p q r → q := (p :* conₜ T₀) :+ ((q :* conₜ T₁) :+ (r :* conₜ T₀))) refl x y z) h

tri₂ : ∀ x y z → ((x ⊗ T₀) ⊕ ((y ⊗ T₀) ⊕ (z ⊗ T₁))) ≡ T₀ → z ≡ T₀
tri₂ x y z h =
  trans (TritSolver.solve 3 (λ p q r → r := (p :* conₜ T₀) :+ ((q :* conₜ T₀) :+ (r :* conₜ T₁))) refl x y z) h

-- 参数化单射: 位置 (0,0) 上只有 I 非零, (0,2) 上只有 N 非零, (2,0) 上只有 N² 非零
F27-inj : ∀ (c : Fin 3 → Trit) → (∀ i j → (par F27 c) i j ≡ T₀) → ∀ k → (c k) ≡ T₀
F27-inj c z fzero =
  tri₀ (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero))) (trans (sym (par-pick F27 c fzero fzero)) (z fzero fzero))
F27-inj c z (fsuc fzero) =
  tri₁ (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero)))
       (trans (sym (par-pick F27 c fzero (fsuc (fsuc fzero)))) (z fzero (fsuc (fsuc fzero))))
F27-inj c z (fsuc (fsuc fzero)) =
  tri₂ (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero)))
       (trans (sym (par-pick F27 c (fsuc (fsuc fzero)) fzero)) (z (fsuc (fsuc fzero)) fzero))

-- 全零的参数值给出零矩阵
par-val-zero : ∀ i j → (par-val T₀ T₀ T₀) i j ≡ T₀
par-val-zero i j =
  TritSolver.solve 3 (λ p q r → (conₜ T₀ :* p) :+ ((conₜ T₀ :* q) :+ (conₜ T₀ :* r)) := conₜ T₀)
    refl (I₃ i j) (N₃ i j) (N²₃ i j)

-- ★ 27 个 (x, y, z) 逐个算行列式: (0, 0, 0) 的是 0, 其余 26 个都不为 0 —— F27 的非零元全可逆
F27-det : ∀ x y z → ¬ ((x ≡ T₀) × ((y ≡ T₀) × (z ≡ T₀))) → (det₃ (par-val x y z)) ≢ T₀
F27-det x y z nz with x | y | z
DET
-- 用在参数 c 上: 先换成显式的三值（par-read）, 非零性排除三个系数全为零
F27-det-par : ∀ (c : Fin 3 → Trit) → NonZero (par F27 c) → (det₃ (par F27 c)) ≢ T₀
F27-det-par c ((p , q) , e) d =
  F27-det (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero))) nz′
          (trans (sym (det₃-ext (par-read c))) d)
  where
  -- 三个系数全为零 ⟹ par F27 c 在 (p, q) 处为零, 与 e 矛盾
  nz′ : ¬ ((c fzero ≡ T₀) × ((c (fsuc fzero) ≡ T₀) × (c (fsuc (fsuc fzero)) ≡ T₀)))
  nz′ (e0 , (e1 , e2)) = e (trans (par-read c p q) step)
    where
    step : (par-val (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero)))) p q ≡ T₀
    step =
      trans (cong (λ v → (par-val v (c (fsuc fzero)) (c (fsuc (fsuc fzero)))) p q) e0)
      (trans (cong (λ v → (par-val T₀ v (c (fsuc (fsuc fzero)))) p q) e1)
             (trans (cong (λ v → (par-val T₀ T₀ v) p q) e2) (par-val-zero p q)))

-- F27 的非零元的切片至少 9 项（M39 的 ★★ SL-det≥9）: 至多 8 项的切片分解不存在
H₈ : ∀ c m → m ≤ 8 → NonZero (par F27 c) → SliceSum (par F27 c) m → ⊥
H₈ c m le nz s = <⇒≱ {x = 8} {y = 9} ≤-refl (≤-trans (SL-det≥9 s (F27-det-par c nz)) le)
'''

for k, v in (('NCL', mat_clauses('N₃ ', N_ROWS).replace('N₃  ', 'N₃ ')), ('N2CL', mat_clauses('N²₃ ', N2_ROWS).replace('N²₃  ', 'N²₃ ')),
             ('DET', '\n'.join(DET_CLAUSES))):
    assert SEC1.count('\n' + k + '\n') == 1, k
    SEC1 = SEC1.replace('\n' + k + '\n', '\n' + v + '\n')
for k in ('NCL', 'N2CL', 'DET'):
    assert k not in SEC1

for chunk in SEC1.split('\n\n'):
    code = '\n'.join(l.split('--')[0] for l in chunk.split('\n'))
    assert code.count('(') == code.count(')'), ('括号不平衡', chunk[:60], code.count('('), code.count(')'))
s = s.rstrip('\n') + '\n\n' + SEC1
open(PATH, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
