#!/usr/bin/env python3
# 生成 M39 §2（A 的行无关见证: row₁ / row₂ / row-dep→sum₂ / row₃）并追加到模块。
# 等式链用 T / S / C 逐层构造; 每个空行分块自检括号平衡。用法: 20_s2.py <模块路径>
import re
import sys

PATH = sys.argv[1]
s = open(PATH, encoding='utf-8').read()
assert '-- §2 A 的行无关见证' not in s, '§2 已经在文件里'


def T(*xs):
    out = '(' + xs[-1] + ')'
    for x in reversed(xs[:-1]):
        out = '(trans (' + x + ') ' + out + ')'
    return out


def S(x):
    return '(sym (' + x + '))'


def C(f, p):
    return '(cong (' + f + ') (' + p + '))'


def fmt(t, base=4):
    t = re.sub(r'  +', ' ', t).strip()
    out, i, d = [], 0, 0
    while i < len(t):
        if t[i] == ' ' and re.match(r' \((trans|cong|sym) ', t[i:]):
            out.append('\n' + ' ' * (base + 2 * d))
            i += 1
            continue
        ch = t[i]
        if ch == '(':
            d += 1
        elif ch == ')':
            d -= 1
        out.append(ch)
        i += 1
    r = ''.join(out)
    assert r.count('(') == r.count(')') and d == 0, r
    return '\n' + ' ' * base + r


def balance(text):
    for chunk in text.split('\n\n'):
        code = '\n'.join(l.split('--')[0] for l in chunk.split('\n'))
        assert code.count('(') == code.count(')'), ('括号不平衡', chunk[:70], code.count('('), code.count(')'))


Z, O, TW = 'conₜ T₀', 'conₜ T₁', 'conₜ T₂'

# ---------------- ⊕-zero→⊖₂ ----------------
ZERO2 = fmt(T(
    S('⊕-identityʳ x'),
    S(C('λ v → x ⊕ v', '⊕T₂ (y ⊕ z)')),
    'TritSolver.solve 4 (λ p q r t → p :+ ((q :+ r) :+ (t :* (q :+ r))) := (p :+ (q :+ r)) :+ (t :* (q :+ r))) refl x y z T₂',
    C('λ v → v ⊕ (T₂ ⊗ (y ⊕ z))', 'e'),
    '⊕-identityˡ (T₂ ⊗ (y ⊕ z))',
    'TritSolver.solve 3 (λ t q r → t :* (q :+ r) := (t :* q) :+ (t :* r)) refl T₂ y z'))

# ---------------- elim₂₀ / elim₂₁ ----------------
XM = '((a ⊗ y) ⊕ negate (b ⊗ x))'
E1 = '((d₀ ⊗ a) ⊕ (d₁ ⊗ b))'
E2 = '((d₀ ⊗ x) ⊕ (d₁ ⊗ y))'
X0 = '(d₀ ⊗ ' + XM + ')'
X1 = '(d₁ ⊗ ' + XM + ')'
ELIM0 = fmt(T(
    '⊕-absorb ' + X0 + ' (negate (' + E1 + ' ⊗ y)) (cong negate (trans (cong (λ v → v ⊗ y) e1) (⊗-zeroˡ y)))',
    '⊕-absorb (' + X0 + ' ⊕ (negate (' + E1 + ' ⊗ y))) (' + E2 + ' ⊗ b) (trans (cong (λ v → v ⊗ b) e2) (⊗-zeroˡ b))',
    'TritSolver.solve 6 (λ v w p q r s → (v :* ((p :* s) :+ :- (q :* r))) :+ :- ((((v :* p) :+ (w :* q)) :* s)) :+ (((v :* r) :+ (w :* s)) :* q) := ' + Z + ')'
    ' refl d₀ d₁ a b x y'))
ELIM1 = fmt(T(
    '⊕-absorb ' + X1 + ' (' + E1 + ' ⊗ x) (trans (cong (λ v → v ⊗ x) e1) (⊗-zeroˡ x))',
    '⊕-absorb (' + X1 + ' ⊕ (' + E1 + ' ⊗ x)) (negate (' + E2 + ' ⊗ a)) (cong negate (trans (cong (λ v → v ⊗ a) e2) (⊗-zeroˡ a)))',
    'TritSolver.solve 6 (λ v w p q r s → (w :* ((p :* s) :+ :- (q :* r))) :+ (((v :* p) :+ (w :* q)) :* r) :+ :- (((v :* r) :+ (w :* s)) :* p) := ' + Z + ')'
    ' refl d₀ d₁ a b x y'))

# ---------------- row-dep→sum₂ 的内部 ----------------
INV = '(inv3 (c i₀))'
TA = '(' + '(' + INV + ' ⊗ (c i₀)) ⊗ (A i₀ j)' + ')'
TB = '(' + '(' + INV + ' ⊗ (c (o₀ i₀))) ⊗ (A (o₀ i₀) j)' + ')'
TD = '(' + '(' + INV + ' ⊗ (c (o₁ i₀))) ⊗ (A (o₁ i₀) j)' + ')'
MUL = fmt(T(
    'TritSolver.solve 7 (λ v p x q y r z → ((v :* p) :* x) :+ (((v :* q) :* y) :+ ((v :* r) :* z)) := v :* ((p :* x) :+ ((q :* y) :+ (r :* z))))'
    ' refl ' + INV + ' (c i₀) (A i₀ j) (c (o₀ i₀)) (A (o₀ i₀) j) (c (o₁ i₀)) (A (o₁ i₀) j)',
    C('λ v → ' + INV + ' ⊗ v', 'strip j'),
    C('λ v → ' + INV + ' ⊗ v', 'h j'),
    '⊗-zeroʳ ' + INV), base=4)
STEPA = fmt(T(
    C('λ v → v ⊗ (A i₀ j)', 'trans (⊗-comm ' + INV + ' (c i₀)) (⊗-invʳ (c i₀) piv)'),
    '⊗-identityˡ (A i₀ j)'), base=4)
EE = fmt(T(
    C('λ v → v ⊕ (' + TB + ' ⊕ ' + TD + ')', S('stepA j')),
    'mul j'), base=4)
PB = '(lam c i₀ (o₀ i₀)) ⊗ (A (o₀ i₀) j)'
PD = '(lam c i₀ (o₁ i₀)) ⊗ (A (o₁ i₀) j)'
HD = fmt(T(
    '⊕-zero→⊖₂ (A i₀ j) ' + TB + ' ' + TD + ' (e j)',
    C('λ v → v ⊕ (T₂ ⊗ ' + TD + ')', S('⊗-assoc T₂ (' + INV + ' ⊗ (c (o₀ i₀))) (A (o₀ i₀) j)')),
    C('λ v → (' + PB + ') ⊕ v', S('⊗-assoc T₂ (' + INV + ' ⊗ (c (o₁ i₀))) (A (o₁ i₀) j)')),
    'TritSolver.solve 2 (λ p q → p :+ q := p :+ (q :+ ' + Z + ')) refl (' + PB + ') (' + PD + ')'), base=4)


def solver4(lhs, rhs, i):
    # i₀ 在 with 子句里是具体模式
    return ('TritSolver.solve 4 (λ l₁ x l₂ y → ' + lhs + ' := ' + rhs + ') refl '
            '(lam c ' + i + ' (σ₂ ' + i + ' fzero)) (A (σ₂ ' + i + ' fzero) j) '
            '(lam c ' + i + ' (σ₂ ' + i + ' (fsuc fzero))) (A (σ₂ ' + i + ' (fsuc fzero)) j)')


def term(l, x):
    # 一片的显式形状: ((T₀ ⊕ (l ⊗ T₁)) ⊗ x)
    return '((' + Z + ' :+ (' + l + ' :* ' + O + ')) :* ' + x + ')'


def diag_clause(i):
    G = 'λ k → ((ℓ₂ c ' + i + ' k ' + i + ') ⊗ (rv₂ A ' + i + ' k j))'
    return ('... | ' + i + ' | ' + i + ' =\n'
            + fmt(T('hd j',
                    'sumFin-sum₂ (λ k → ((lam c ' + i + ' (σ₂ ' + i + ' k)) ⊗ (A (σ₂ ' + i + ' k) j)))',
                    solver4('((l₁ :* x) :+ (l₂ :* y))',
                            '(' + term('l₁', 'x') + ' :+ ' + term('l₂', 'y') + ')', i),
                    S('sumFin-sum₂ (' + G + ')')), base=2) + '\n')


def off_clause(i, e, first):
    # i' = o₀ i₀: 第一片落在这行上; i' = o₁ i₀: 第二片
    lx = '((' + (O if first else Z) + ' :+ (l₁ :* ' + Z + ')) :* x)'
    ly = '((' + (Z if first else O) + ' :+ (l₂ :* ' + Z + ')) :* y)'
    G = 'λ k → ((ℓ₂ c ' + i + ' k ' + e + ') ⊗ (rv₂ A ' + i + ' k j))'
    return ('... | ' + i + ' | ' + e + ' =\n'
            + fmt(T(S(solver4('(' + lx + ' :+ ' + ly + ')', 'x' if first else 'y', i)),
                    S('sumFin-sum₂ (' + G + ')')), base=2) + '\n')


F, S1, S2 = 'fzero', '(fsuc fzero)', '(fsuc (fsuc fzero))'
# {0,1,2} 去掉 i₀ 之后剩下的两个指标, 升序（与 Matrix3CrossGF3 的 o₀ / o₁ 一致）
O0 = {F: S1, S1: F, S2: F}
O1 = {F: S2, S1: S2, S2: S1}
CLAUSES = ''
for i in (F, S1, S2):
    for e in (F, S1, S2):
        if e == i:
            CLAUSES += diag_clause(i)
        else:
            CLAUSES += off_clause(i, e, first=(e == O0[i]))

SEC2 = r'''--------------------------------------------------------------------------------
-- §2 A 的行无关见证
--------------------------------------------------------------------------------

-- A 的 n 行（σₜ ↦ A 的第 σₜ 行）线性无关: 在所有列上为零的组合是零组合
RowIndep : (A : Mat₃) → (n : ℕ) → (Fin n → Fin 3) → Set
RowIndep A n σ =
  ∀ (d : Fin n → Trit) → (∀ j → sumFin (λ t → (d t) ⊗ (A (σ t) j)) ≡ T₀) → ∀ (t : Fin n) → (d t) ≡ T₀

-- 三项和、二项和的显式读法（sumFin 在 Fin 3 / Fin 2 上展开, 去掉零尾）
sum₃ : (Fin 3 → Trit) → Trit
sum₃ f = (f fzero ⊕ (f (fsuc fzero) ⊕ f (fsuc (fsuc fzero))))

sumFin-sum₃ : ∀ (f : Fin 3 → Trit) → sumFin f ≡ sum₃ f
sumFin-sum₃ f = cong (λ v → (f fzero) ⊕ ((f (fsuc fzero)) ⊕ v)) (⊕-identityʳ (f (fsuc (fsuc fzero))))

-- 三项和按「i₀ + 其余两个」重排
sum₃-split : ∀ (i₀ : Fin 3) (f : Fin 3 → Trit) → (f i₀ ⊕ (f (o₀ i₀) ⊕ f (o₁ i₀))) ≡ sum₃ f
sum₃-split fzero f = refl
sum₃-split (fsuc fzero) f =
  TritSolver.solve 3 (λ p q r → q :+ (p :+ r) := p :+ (q :+ r)) refl (f fzero) (f (fsuc fzero)) (f (fsuc (fsuc fzero)))
sum₃-split (fsuc (fsuc fzero)) f =
  TritSolver.solve 3 (λ p q r → r :+ (p :+ q) := p :+ (q :+ r)) refl (f fzero) (f (fsuc fzero)) (f (fsuc (fsuc fzero)))

-- 二项和的读法（去掉零尾）
sumFin-sum₂ : ∀ (g : Fin 2 → Trit) → sumFin g ≡ (g fzero ⊕ g (fsuc fzero))
sumFin-sum₂ g = cong (λ v → (g fzero) ⊕ v) (⊕-identityʳ (g (fsuc fzero)))

-- 零项可以补进去
⊕-absorb : ∀ g z → z ≡ T₀ → g ≡ (g ⊕ z)
⊕-absorb g z e = trans (sym (⊕-identityʳ g)) (cong (λ v → g ⊕ v) (sym e))

-- 组合为零 ⟹ 首项是其余两项的 −1 倍
⊕-zero→⊖₂ : ∀ x y z → (x ⊕ (y ⊕ z)) ≡ T₀ → x ≡ (T₂ ⊗ y) ⊕ (T₂ ⊗ z)
⊕-zero→⊖₂ x y z e =
ZERO2

-- 单行: 主元非零 ⟹ 这一行不是零向量
row₁ : ∀ (A : Mat₃) (r c : Fin 3) → (A r c ≢ T₀) → RowIndep A 1 (λ _ → r)
row₁ A r c piv d h fzero =
  ⊗-zero-cancel (A r c) (d fzero) piv
    (trans (⊗-comm (A r c) (d fzero)) (trans (sym (⊕-identityʳ ((d fzero) ⊗ (A r c)))) (h c)))

-- 两行的指标
pair : Fin 3 → Fin 3 → Fin 2 → Fin 3
pair r p fzero = r
pair r p (fsuc fzero) = p

-- 2×2 消元: d₀·a + d₁·b = 0 且 d₀·x + d₁·y = 0, 记 Δ = a·y − b·x。则 d₀·Δ = 0 且 d₁·Δ = 0。
--   记两个方程的左边为 E₁、E₂。d₀·Δ − E₁·y + E₂·b 与 d₁·Δ + E₁·x − E₂·a 是整系数环恒等式
--   （只用交换律: d₀·a·x = d₀·x·a）, 再用 ⊕-absorb 把为零的项补进去。
elim₂₀ : ∀ (d₀ d₁ a b x y : Trit) → ((d₀ ⊗ a) ⊕ (d₁ ⊗ b)) ≡ T₀ → ((d₀ ⊗ x) ⊕ (d₁ ⊗ y)) ≡ T₀ →
         (d₀ ⊗ ((a ⊗ y) ⊕ negate (b ⊗ x))) ≡ T₀
elim₂₀ d₀ d₁ a b x y e1 e2 =
ELIM0

elim₂₁ : ∀ (d₀ d₁ a b x y : Trit) → ((d₀ ⊗ a) ⊕ (d₁ ⊗ b)) ≡ T₀ → ((d₀ ⊗ x) ⊕ (d₁ ⊗ y)) ≡ T₀ →
         (d₁ ⊗ ((a ⊗ y) ⊕ negate (b ⊗ x))) ≡ T₀
elim₂₁ d₀ d₁ a b x y e1 e2 =
ELIM1

-- 两行的组合为零（去掉零尾）
row₂-strip : ∀ (A : Mat₃) (r p : Fin 3) (d : Fin 2 → Trit) → (∀ j → sumFin (λ t → (d t) ⊗ (A (pair r p t) j)) ≡ T₀) →
             ∀ j → ((d fzero ⊗ A r j) ⊕ (d (fsuc fzero) ⊗ A p j)) ≡ T₀
row₂-strip A r p d h j = trans (sym (sumFin-sum₂ (λ t → (d t) ⊗ (A (pair r p t) j)))) (h j)

-- 两行: 以 (r, c) 为主元、行 r p、列 c q 的交叉子式非零 ⟹ 行 r、p 线性无关
--   Δ = A(r,c)·A(p,q) − A(p,c)·A(r,q); 两个方程分别在列 c、列 q 上取
row₂ : ∀ (A : Mat₃) (r c p q : Fin 3) → (xminor A r c p q ≢ T₀) → RowIndep A 2 (pair r p)
row₂ A r c p q m≢0 d h t =
  ⊗-zero-cancel (xminor A r c p q) (d t) m≢0 (elim t (row₂-strip A r p d h c) (row₂-strip A r p d h q))
  where
  -- 系数 d₀ 的方程用 elim₂₀, d₁ 的用 elim₂₁（子式写在乘积的左边, 所以先交换）
  elim : (t : Fin 2) → ((d fzero ⊗ A r c) ⊕ (d (fsuc fzero) ⊗ A p c)) ≡ T₀ →
         ((d fzero ⊗ A r q) ⊕ (d (fsuc fzero) ⊗ A p q)) ≡ T₀ → ((xminor A r c p q) ⊗ (d t)) ≡ T₀
  elim fzero e1 e2 =
    trans (⊗-comm (xminor A r c p q) (d fzero))
          (elim₂₀ (d fzero) (d (fsuc fzero)) (A r c) (A p c) (A r q) (A p q) e1 e2)
  elim (fsuc fzero) e1 e2 =
    trans (⊗-comm (xminor A r c p q) (d (fsuc fzero)))
          (elim₂₁ (d fzero) (d (fsuc fzero)) (A r c) (A p c) (A r q) (A p q) e1 e2)

-- 行相关 ⟹ 两片。记号（i₀ 是系数非零的那一行, σ₂ i₀ = (o₀ i₀, o₁ i₀) 是其余两行）:
--   lam c i₀ i = 2·c(i₀)⁻¹·cᵢ 是消元系数; ℓ₂ 的第 k 片左向量是 e_{σₖ} + λ_{σₖ}·e_{i₀}; 右向量是 A 的第 σₖ 行
σ₂ : Fin 3 → Fin 2 → Fin 3
σ₂ i₀ fzero = o₀ i₀
σ₂ i₀ (fsuc fzero) = o₁ i₀

lam : (Fin 3 → Trit) → Fin 3 → Fin 3 → Trit
lam c i₀ i = T₂ ⊗ ((inv3 (c i₀)) ⊗ (c i))

ℓ₂ : (Fin 3 → Trit) → Fin 3 → Fin 2 → Fin 3 → Trit
ℓ₂ c i₀ k i' = (δc (σ₂ i₀ k) i') ⊕ ((lam c i₀ (σ₂ i₀ k)) ⊗ (δc i₀ i'))

rv₂ : Mat₃ → Fin 3 → Fin 2 → Fin 3 → Trit
rv₂ A i₀ k j = A (σ₂ i₀ k) j

-- 两片之和等于 A: 行 i₀ 处读出 hd, 其余两行处只剩自己那一片（δ 挑出一项, 另一片乘 0）
--   i₀ 与 i' 都要是模式变量（δ 才归约）, 所以单独做成函数, 不放在 where 里
row-dep-isSum : ∀ (A : Mat₃) (c : Fin 3 → Trit) (i₀ : Fin 3) →
  (∀ j → (A i₀ j) ≡ sumFin (λ k → ((lam c i₀ (σ₂ i₀ k)) ⊗ (A (σ₂ i₀ k) j)))) →
  ∀ i' j → (A i' j) ≡ sumFin (λ k → ((ℓ₂ c i₀ k i') ⊗ (rv₂ A i₀ k j)))
row-dep-isSum A c i₀ hd i' j with i₀ | i'
CLAUSES
-- 行相关 ⟹ 两片: 三行的组合为零、系数在 i₀ 处非零 ⟹ 第 i₀ 行是其余两行的组合（乘 c(i₀)⁻¹ 之后）
row-dep→sum₂ : ∀ (A : Mat₃) (c : Fin 3 → Trit) (i₀ : Fin 3) →
  (∀ j → sumFin (λ i → (c i) ⊗ (A i j)) ≡ T₀) → (c i₀ ≢ T₀) → SumOf 2 A
row-dep→sum₂ A c i₀ h piv = record { ℓ = ℓ₂ c i₀ ; rv = rv₂ A i₀ ; isSum = row-dep-isSum A c i₀ hd }
  where
  -- 三项和按 i₀ 拆开
  strip : ∀ j → ((c i₀ ⊗ A i₀ j) ⊕ ((c (o₀ i₀) ⊗ A (o₀ i₀) j) ⊕ (c (o₁ i₀) ⊗ A (o₁ i₀) j))) ≡
               sumFin (λ i → (c i) ⊗ (A i j))
  strip j = trans (sum₃-split i₀ (λ i → (c i) ⊗ (A i j))) (sym (sumFin-sum₃ (λ i → (c i) ⊗ (A i j))))
  -- 两片之和（左向量已乘 c(i₀)⁻¹）为零
  mul : ∀ j → (TA ⊕ (TB ⊕ TD)) ≡ T₀
  mul j =
MUL
  -- 首片在乘以 c(i₀)⁻¹ 之后就是 A 的第 i₀ 行
  stepA : ∀ j → TA ≡ (A i₀ j)
  stepA j =
STEPA
  -- A 的第 i₀ 行与其余两行（乘过 c(i₀)⁻¹）的组合为零
  e : ∀ j → ((A i₀ j) ⊕ (TB ⊕ TD)) ≡ T₀
  e j =
EE
  -- 第 i₀ 行是其余两行的组合
  hd : ∀ j → (A i₀ j) ≡ sumFin (λ k → (lam c i₀ (σ₂ i₀ k)) ⊗ (A (σ₂ i₀ k) j))
  hd j =
HD

-- 三行的指标
id₃ : Fin 3 → Fin 3
id₃ i = i

-- 三行: det ≠ 0。行相关时系数有一个非零（find₁）, 于是两片（row-dep→sum₂）, 于是 det = 0。
row₃ : ∀ (A : Mat₃) → (det₃ A ≢ T₀) → RowIndep A 3 id₃
row₃ A d c h t with find₁ c
... | inj₂ z = z t
... | inj₁ (i₀ , piv) = ⊥-elim (d (det-sumOf≤2 ≤-refl (row-dep→sum₂ A c i₀ h piv)))
'''

for k, v in (('TA', TA), ('TB', TB), ('TD', TD)):
    pat = re.compile(r'\b' + k + r'\b')
    assert len(pat.findall(SEC2)) >= 1, k
    SEC2 = pat.sub(lambda m: v, SEC2)
REP = {'ZERO2': ZERO2, 'ELIM0': ELIM0, 'ELIM1': ELIM1, 'MUL': MUL, 'STEPA': STEPA, 'EE': EE, 'HD': HD, 'CLAUSES': CLAUSES}
# 只替换独占一行的占位符（大写占位名 + 换行）, 避免 TA/TB 等在类型里的名字被误替换
for k, v in REP.items():
    pat = re.compile(r'^' + k + r'$', re.M)
    assert len(pat.findall(SEC2)) == 1, (k, len(pat.findall(SEC2)))
    SEC2 = pat.sub(lambda m: v, SEC2)
balance(SEC2)
s = s.rstrip('\n') + '\n\n' + SEC2
open(PATH, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
