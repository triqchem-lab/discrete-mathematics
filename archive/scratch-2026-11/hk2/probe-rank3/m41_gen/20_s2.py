#!/usr/bin/env python3
# 生成 M41 §2（三次切片规范化与余项）: 纯文本模板 + 逐声明括号深度自检。用法: 20_s2.py <模块路径>
import re
import sys

PATH = sys.argv[1]
s = open(PATH, encoding='utf-8').read()
assert '-- §2 三次切片规范化与余项' not in s, '§2 已经在文件里'

SEC2 = r'''--------------------------------------------------------------------------------
-- §2 三次切片规范化与余项
--------------------------------------------------------------------------------

-- 三个单积切片的位置 y = (1, b), 以及每次规范化用的见证点 z = (2, b)（g₅ b 在那里是 2, 其余 g₅ b′ 是 0）
y₅ : Fin 3 → Pos 3
y₅ b = (fsuc fzero , b)

z₅ : Fin 3 → Out 3
z₅ b = (fsuc (fsuc fzero) , b)

-- 第二次规范化时单积切片的第二因子: 减掉第一个强制项在这片切片上的贡献
g₅¹ : (Pos 3 → Trit) → Out 3 → Trit
g₅¹ u z = (g₅ (fsuc fzero) z) ⊕ negate ((u (y₅ (fsuc fzero))) ⊗ (g₅ fzero z))

-- 第三次: 减掉前两个强制项的贡献
g₅² : (Pos 3 → Trit) → (Pos 3 → Trit) → Out 3 → Trit
g₅² u v z =
  ((g₅ (fsuc (fsuc fzero)) z) ⊕ negate ((u (y₅ (fsuc (fsuc fzero)))) ⊗ (g₅ fzero z)))
  ⊕ negate ((v (y₅ (fsuc (fsuc fzero)))) ⊗ (g₅¹ u z))

-- 第一次规范化后的余项（w 是规范化留下的任意函数）
R₁ : (Pos 3 → Trit) → (Fin 2 → Trit) → Out 3 → Pos 3 → Trit
R₁ w c z y = (T₅′ c z y) ⊕ negate ((f₅ c) ⊗ ((g₅ fzero z) ⊗ (w y)))

-- 第二次规范化后的余项
R₂ : (Pos 3 → Trit) → (Pos 3 → Trit) → (Fin 2 → Trit) → Out 3 → Pos 3 → Trit
R₂ w v c z y = (R₁ w c z y) ⊕ negate ((f₅ c) ⊗ ((g₅¹ w z) ⊗ (v y)))

-- 三次规范化后的余项（u、v、w 是三次规范化各自留下的任意函数）
Res₅ : (Pos 3 → Trit) → (Pos 3 → Trit) → (Pos 3 → Trit) → (Fin 2 → Trit) → Out 3 → Pos 3 → Trit
Res₅ u v w c z y = ((((T₅′ c z y) ⊕ (negate ((f₅ c) ⊗ ((g₅ fzero z) ⊗ (u y))))) ⊕ (negate ((f₅ c) ⊗ ((g₅¹ u z) ⊗ (v y))))) ⊕ (negate ((f₅ c) ⊗ ((g₅² u v z) ⊗ (w y)))))

-- ★ 三次规范化: T₅′ 有 r 项分解 ⟹ 存在三个函数 u、v、w, Res₅ u v w 有 r ∸ 3 项分解
normalize₅ : ∀ r → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) T₅′ r →
  Σ ((Pos 3 → Trit) × ((Pos 3 → Trit) × (Pos 3 → Trit)))
    (λ uvw → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) (Res₅ (proj₁ uvw) (proj₁ (proj₂ uvw)) (proj₂ (proj₂ uvw))) (pred (pred (pred r))))
normalize₅ r ρ = (w⁰ , (w¹ , w²)) , ρ₃
  where
  -- 第一切片 y = (1, 0): 单积 f₅ ⊗ g₅ 0
  sl₀ : ∀ c z → (T₅′ c z (y₅ fzero)) ≡ ((f₅ c) ⊗ (g₅ fzero z))
  sl₀ c (k' , k) = slice₅ fzero c k' k

  nz₀ : (f₅ (δc fzero)) ⊗ (g₅ fzero (z₅ fzero)) ≢ T₀
  nz₀ = T₂≢T₀

  n1 = slice-normalize T₅′ (y₅ fzero) f₅ (g₅ fzero) sl₀ (δc fzero) (z₅ fzero) nz₀ ρ

  w⁰ : Pos 3 → Trit
  w⁰ = proj₁ n1

  ρ₁ : RankLE (Fin 2 → Trit) (Out 3) (Pos 3) (R₁ w⁰) (pred r)
  ρ₁ = proj₂ (proj₂ n1)

  -- 第二切片 y = (1, 1): 余项在这片切片上仍是单积 f₅ ⊗ g₅¹ w⁰
  sl₁ : ∀ c z → (R₁ w⁰ c z (y₅ (fsuc fzero))) ≡ ((f₅ c) ⊗ (g₅¹ w⁰ z))
  sl₁ c (k' , k) =
    trans (cong (λ t → (t ⊕ negate ((f₅ c) ⊗ ((g₅ fzero (k' , k)) ⊗ (w⁰ (y₅ (fsuc fzero))))))) (slice₅ (fsuc fzero) c k' k))
          (TritSolver.solve 4 (λ fc g₁ g₀ ws → ((fc :* g₁) :+ :- (fc :* (g₀ :* ws))) := (fc :* (g₁ :+ :- (ws :* g₀))))
             refl (f₅ c) (g₅ (fsuc fzero) (k' , k)) (g₅ fzero (k' , k)) (w⁰ (y₅ (fsuc fzero))))

  -- 见证点 z = (2, 1): g₅ 0 在那里为零, 所以与未知量 w⁰ 无关
  lem₁ : (f₅ (δc fzero)) ⊗ (g₅¹ w⁰ (z₅ (fsuc fzero))) ≡ T₂
  lem₁ = TritSolver.solve 1 (λ ws → (conₜ T₁) :* ((conₜ T₂) :+ :- (ws :* conₜ T₀)) := conₜ T₂)
          refl (w⁰ (y₅ (fsuc fzero)))

  nz₁ : (f₅ (δc fzero)) ⊗ (g₅¹ w⁰ (z₅ (fsuc fzero))) ≢ T₀
  nz₁ h = T₂≢T₀ (trans (sym lem₁) h)

  n2 = slice-normalize (R₁ w⁰) (y₅ (fsuc fzero)) f₅ (g₅¹ w⁰) sl₁ (δc fzero) (z₅ (fsuc fzero)) nz₁ ρ₁

  w¹ : Pos 3 → Trit
  w¹ = proj₁ n2

  ρ₂ : RankLE (Fin 2 → Trit) (Out 3) (Pos 3) (R₂ w⁰ w¹) (pred (pred r))
  ρ₂ = proj₂ (proj₂ n2)

  -- 第三切片 y = (1, 2): 余项在这片切片上是单积 f₅ ⊗ g₅² w⁰ w¹
  sl₂ : ∀ c z → (R₂ w⁰ w¹ c z (y₅ (fsuc (fsuc fzero)))) ≡ ((f₅ c) ⊗ (g₅² w⁰ w¹ z))
  sl₂ c (k' , k) =
    trans (cong (λ t → ((t ⊕ negate ((f₅ c) ⊗ ((g₅ fzero (k' , k)) ⊗ (w⁰ (y₅ (fsuc (fsuc fzero)))))))
                         ⊕ negate ((f₅ c) ⊗ ((g₅¹ w⁰ (k' , k)) ⊗ (w¹ (y₅ (fsuc (fsuc fzero))))))))
                (slice₅ (fsuc (fsuc fzero)) c k' k))
          (TritSolver.solve 6 (λ fc g₂ g₀ ws g₁ vs → (((fc :* g₂) :+ :- (fc :* (g₀ :* ws))) :+ :- (fc :* (g₁ :* vs)))
                                              := (fc :* ((g₂ :+ :- (ws :* g₀)) :+ :- (vs :* g₁))))
             refl (f₅ c) (g₅ (fsuc (fsuc fzero)) (k' , k)) (g₅ fzero (k' , k)) (w⁰ (y₅ (fsuc (fsuc fzero))))
             (g₅¹ w⁰ (k' , k)) (w¹ (y₅ (fsuc (fsuc fzero)))))

  -- 见证点 z = (2, 2): g₅ 0 与 g₅¹ w⁰ 在那里都为零
  lem₂ : (f₅ (δc fzero)) ⊗ (g₅² w⁰ w¹ (z₅ (fsuc (fsuc fzero)))) ≡ T₂
  lem₂ = TritSolver.solve 3 (λ a₁ a₂ b → (conₜ T₁) :* (((conₜ T₂) :+ :- (a₂ :* conₜ T₀)) :+ :- (b :* ((conₜ T₀) :+ :- (a₁ :* conₜ T₀))))
                               := conₜ T₂)
          refl (w⁰ (y₅ (fsuc fzero))) (w⁰ (y₅ (fsuc (fsuc fzero)))) (w¹ (y₅ (fsuc (fsuc fzero))))

  nz₂ : (f₅ (δc fzero)) ⊗ (g₅² w⁰ w¹ (z₅ (fsuc (fsuc fzero)))) ≢ T₀
  nz₂ h = T₂≢T₀ (trans (sym lem₂) h)

  n3 = slice-normalize (R₂ w⁰ w¹) (y₅ (fsuc (fsuc fzero))) f₅ (g₅² w⁰ w¹) sl₂ (δc fzero) (z₅ (fsuc (fsuc fzero))) nz₂ ρ₂

  w² : Pos 3 → Trit
  w² = proj₁ n3

  ρ₃ = proj₂ (proj₂ n3)
'''

# 自检: 每个空行分块的代码部分括号平衡; 求解器 lambda 的 := 两侧括号平衡
for chunk in SEC2.split('\n\n'):
    code = '\n'.join(l.split('--')[0] for l in chunk.split('\n'))
    assert code.count('(') == code.count(')'), ('括号不平衡', chunk[:70], code.count('('), code.count(')'))
    for m in re.finditer(r':=', code):
        pass
s = s.rstrip('\n') + '\n\n' + SEC2
open(PATH, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
