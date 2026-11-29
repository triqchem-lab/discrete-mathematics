#!/usr/bin/env python3
# 生成 M39 §3（★★ SL-rows / row-wit / SL-sum-rank）并追加到模块。用法: 30_s3.py <模块路径>
import re
import sys

PATH = sys.argv[1]
s = open(PATH, encoding='utf-8').read()
assert '-- §3 转置、嵌入与主定理' not in s, '§3 已经在文件里'


def T(*xs):
    out = '(' + xs[-1] + ')'
    for x in reversed(xs[:-1]):
        out = '(trans (' + x + ') ' + out + ')'
    return out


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


B, t = 'b′', 't'
DT = '((d (combine ' + B + ' ' + t + ')) ⊗ (' + 'A j (σ ' + t + ')))'      # d(combine b′ t) ⊗ A j (σ t)


def chk(name, x):
    assert x.count('(') == x.count(')'), (name, x.count('('), x.count(')'), x)
    return x


STEPS = [
    chk('1', 'sumFin-combine 3 n (λ x → ((d x) ⊗ (SL A (SL-y n σ x) (j , b))))'),
    chk('2', 'sumFin-cong (λ ' + B + ' → sumFin-cong (λ ' + t + ' → cong (λ v → ((d (combine ' + B + ' ' + t + ')) ⊗ v)) '
     + '(cong (λ v → (SL A ((σ (proj₂ v)) , (proj₁ v)) (j , b))) (remQuot-combine ' + B + ' ' + t + '))))'),
    chk('3', 'sumFin-cong (λ ' + B + ' → sumFin-cong (λ ' + t + ' → cong (λ v → ((d (combine ' + B + ' ' + t + ')) ⊗ v)) '
     + '(SL-eval A (σ ' + t + ') ' + B + ' j b)))'),
    chk('4', 'sumFin-cong (λ ' + B + ' → sumFin-cong (λ ' + t + ' → TritSolver.solve 3 (λ p q r → p :* (q :* r) := r :* (p :* q)) '
     + 'refl (d (combine ' + B + ' ' + t + ')) (A j (σ ' + t + ')) (δc ' + B + ' b)))'),
    chk('5', 'sumFin-cong (λ ' + B + ' → sumFin-scale₃ (δc ' + B + ' b) (λ ' + t + ' → (d (combine ' + B + ' ' + t + '))) '
     + '(λ ' + t + ' → (A j (σ ' + t + '))))'),
    chk('5b', 'sumFin-cong (λ ' + B + ' → ⊗-comm (δc ' + B + ' b) (sumFin (λ ' + t + ' → ' + DT + ')))'),
    chk('6', 'sumFin-swap₃ n 3 (λ ' + t + ' ' + B + ' → ' + DT + ') (λ ' + B + ' → (δc ' + B + ' b))'),
    chk('7', 'sumFin-cong (λ ' + t + ' → trans (sumFin-cong (λ ' + B + ' → ⊗-comm ' + DT + ' (δc ' + B + ' b))) '
     + '(trans (sumFin-cong (λ ' + B + ' → cong (λ v → v ⊗ ' + DT + ') (δc-sym ' + B + ' b))) '
     + '(sumFin-δ (λ ' + B + ' → ' + DT + ') b)))'),
]
CHAIN = fmt(T(*STEPS), base=4)

SEC3 = r'''--------------------------------------------------------------------------------
-- §3 转置、嵌入与主定理
--------------------------------------------------------------------------------

-- 转置。切片的行 (a, b) 在 (k′, k) 处是 A k′ a·δ(b, k)（M36 的 ★ SL-eval）: 固定 k, (a, k′) ↦ A k′ a 是 Aᵀ。
--   所以 SL A 的行对应的是 A 的列, §2 的行无关要用在 T₃ A 上。下面四条说转置不改变片数、行列式、子式与秩。
T₃ : Mat₃ → Mat₃
T₃ A i j = A j i

-- 秩一片在转置下左右向量互换
sumOf-ᵀ : ∀ {k} {A : Mat₃} → SumOf k A → SumOf k (T₃ A)
sumOf-ᵀ {k} {A} s = record { ℓ = rv s ; rv = ℓ s ; isSum = isSumᵀ }
  where
  isSumᵀ : ∀ i j → (T₃ A) i j ≡ sumFin (λ u → ((rv s u i) ⊗ (ℓ s u j)))
  isSumᵀ i j = trans (isSum s j i) (sumFin-cong (λ u → ⊗-comm (ℓ s u j) (rv s u i)))

-- 秩在转置下不变（两个方向都用 RankF.lower）
rk-ᵀ : ∀ (A : Mat₃) → (rk (rankF (T₃ A))) ≡ (rk (rankF A))
rk-ᵀ A =
  ≤-antisym (lower (rankF (T₃ A)) (rk (rankF A)) (sumOf-ᵀ (upper (rankF A))))
            (lower (rankF A) (rk (rankF (T₃ A))) (sumOf-ᵀ (upper (rankF (T₃ A)))))

-- 行列式在转置下不变（九元多项式恒等式, 整条交给 TritSolver）
det-ᵀ : ∀ (A : Mat₃) → (det₃ (T₃ A)) ≡ (det₃ A)
det-ᵀ A =
  TritSolver.solve 9
    (λ a b c d e f g h i →
     ((((a :* e) :* i) :+ ((d :* h) :* c)) :+ ((g :* b) :* f)) :+
     :- ((((g :* e) :* c) :+ ((d :* b) :* i)) :+ ((a :* h) :* f))
     :=
     ((((a :* e) :* i) :+ ((b :* f) :* g)) :+ ((c :* d) :* h)) :+
     :- ((((c :* e) :* g) :+ ((b :* d) :* i)) :+ ((a :* f) :* h)))
    refl
    (A fzero fzero) (A fzero (fsuc fzero)) (A fzero (fsuc (fsuc fzero)))
    (A (fsuc fzero) fzero) (A (fsuc fzero) (fsuc fzero)) (A (fsuc fzero) (fsuc (fsuc fzero)))
    (A (fsuc (fsuc fzero)) fzero) (A (fsuc (fsuc fzero)) (fsuc fzero)) (A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))

-- 交叉子式在转置下: 主元 (r, c)、块 (p, q) 变成主元 (c, r)、块 (q, p)（第二个乘积的因子次序交换, 交给 TritSolver）
xminor-ᵀ : ∀ (A : Mat₃) (r c p q : Fin 3) → (xminor (T₃ A) r c p q) ≡ (xminor A c r q p)
xminor-ᵀ A r c p q =
  TritSolver.solve 4 (λ a b u v → (a :* b) :+ :- (u :* v) := (a :* b) :+ :- (v :* u))
    refl (A c r) (A q p) (A c p) (A q r)

-- 把 A 的 n 个行指标嵌进 SL A 的行指标: 序号 x ↔ (b, t) = remQuot n x, 行取 (σ t, b)
SL-y : (n : ℕ) → (Fin n → Fin 3) → Fin (3 * n) → Pos 3
SL-y n σ x = (σ (proj₂ (remQuot {3} n x)) , proj₁ (remQuot {3} n x))

-- ★ 行族嵌入: Aᵀ 的行 σ（= A 的列 σ）线性无关 ⟹ SL A 的行 (σₜ, b)（共 3n 个）线性无关
--   行 (σₜ, b′) 在 (j, b) 处是 A j (σₜ)·δ(b′, b); 对 b′ 求和用 δ 挑出 b′ = b 的那一块
SL-rows : ∀ (A : Mat₃) (n : ℕ) (σ : Fin n → Fin 3) → RowIndep (T₃ A) n σ → RowsIndep A (3 * n) (SL-y n σ)
SL-rows A n σ ind d h x with combine-surjective {3} {n} x
... | b , t , hij = trans (cong d (sym hij)) (ind (λ t' → (d (combine b t'))) (col b) t)
  where
  -- 换序: 对序号求和, 先按 b′ 分块; 块 b′ 在 (j, b) 处乘 δ(b′, b)
  swap-col : ∀ b j → sumFin (λ x → ((d x) ⊗ (SL A (SL-y n σ x) (j , b)))) ≡
                       sumFin (λ t' → ((d (combine b t')) ⊗ (A j (σ t'))))
  swap-col b j =
CHAIN
  col : ∀ b j → sumFin (λ t' → ((d (combine b t')) ⊗ (A j (σ t')))) ≡ T₀
  col b j = trans (sym (swap-col b j)) (h (j , b))

-- 零行族
row₀ : ∀ (A : Mat₃) → RowIndep A zero (λ ())
row₀ A d h ()

-- 行无关见证的记录: n 个无关的行指标, 且秩不超过 n
record RowWit (A : Mat₃) : Set where
  field
    n    : ℕ
    σ    : Fin n → Fin 3
    indep : RowIndep A n σ
    rk≤  : (rk (rankF A)) ≤ n
open RowWit using (n; σ; indep; rk≤) public

-- ★ 见证的搜索（三步, 与 M33 的 rankF 同形）: det ≠ 0 取全部三行; 否则找主元,
--   交叉子式全零取主元所在的一行, 有非零交叉子式取 (主元行, 子式行)。
--   每一步带一个 SumOf n A, 用 RankF.lower 得 rk ≤ n。用在 T₃ A 上就得到 A 的列无关见证。
row-wit : ∀ (A : Mat₃) → RowWit A
row-wit A with nz? (det₃ A)
... | yes d = record { n = 3 ; σ = id₃ ; indep = row₃ A d ; rk≤ = lower (rankF A) 3 (col-decomp₃ A) }
... | no nd = go-nz (find₂ A)
  where
  det₀ : det₃ A ≡ T₀
  det₀ = ≢-no (det₃ A) nd
  go-nz : (Σ (Fin 3 × Fin 3) (λ (i , j) → A i j ≢ T₀)) ⊎ (∀ i j → A i j ≡ T₀) → RowWit A
  go-nz (inj₂ z) = record { n = zero ; σ = λ () ; indep = row₀ A ; rk≤ = lower (rankF A) zero (sumOf-0 z) }
  go-nz (inj₁ ((r , c) , a≢0)) = go-x (find₂ (λ p q → xminor A r c p q))
    where
    go-x : (Σ (Fin 3 × Fin 3) (λ (p , q) → xminor A r c p q ≢ T₀)) ⊎ (∀ p q → xminor A r c p q ≡ T₀) → RowWit A
    go-x (inj₂ hz) =
      record { n = 1 ; σ = (λ _ → r) ; indep = row₁ A r c a≢0 ; rk≤ = lower (rankF A) 1 (factor₁ A r c a≢0 hz) }
    go-x (inj₁ ((p , q) , m≢0)) =
      record { n = 2 ; σ = (pair r p) ; indep = row₂ A r c p q m≢0 ; rk≤ = lower (rankF A) 2 (factor₂₃ A r c a≢0 det₀) }

-- ★★ 切片分解的项数 ≥ 3·rk: SL A = Σ_{t<m} sbₜ ⊗ scₜ ⟹ 3·rk (rankF A) ≤ m
--   （SL A 是块对角阵 diag(Aᵀ, Aᵀ, Aᵀ), 秩 = 3·rk(A); 这里是它的「秩一项分解」版本）
SL-sum-rank : ∀ {A m} (s : SliceSum A m) → (3 * (rk (rankF A))) ≤ m
SL-sum-rank {A} {m} s =
  ≤-trans (subst (λ v → (3 * v) ≤ (3 * (n w))) (rk-ᵀ A) (*-monoʳ-≤ 3 (rk≤ w)))
          (rows-le s (SL-y (n w) (σ w)) (SL-rows A (n w) (σ w) (indep w)))
  where
  -- Aᵀ 的行无关见证（= A 的列无关见证）
  w : RowWit (T₃ A)
  w = row-wit (T₃ A)

-- det ≠ 0 ⟹ 秩恰为 3（上界: 列分解; 下界: 少于三片拼不出）
rk-3 : ∀ (A : Mat₃) → (det₃ A ≢ T₀) → (rk (rankF A)) ≡ 3
rk-3 A d =
  ≤-antisym (lower (rankF A) 3 (col-decomp₃ A))
            (≮⇒≥ (λ lt → d (det-sumOf≤2 (<⇒≤pred lt) (upper (rankF A)))))

-- ★★ 秩 3 的读法: 可逆矩阵的切片至少 9 个秩一项（M36 的「非零至少 3」在可逆情形下的三倍）
SL-det≥9 : ∀ {A m} (s : SliceSum A m) → (det₃ A ≢ T₀) → 9 ≤ m
SL-det≥9 {A} {m} s d = subst (λ v → (3 * v) ≤ m) (rk-3 A d) (SL-sum-rank s)
'''

REP = {'CHAIN': CHAIN}
for k, v in REP.items():
    pat = re.compile(r'^' + k + r'$', re.M)
    assert len(pat.findall(SEC3)) == 1, (k, len(pat.findall(SEC3)))
    SEC3 = pat.sub(lambda mm: v, SEC3)
balance(SEC3)
s = s.rstrip('\n') + '\n\n' + SEC3
open(PATH, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
