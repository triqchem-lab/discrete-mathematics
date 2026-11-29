#!/usr/bin/env python3
# 生成 M38 §5（★★ cap-sub 及其推论）并追加到模块。等式链用 T / S / C 逐层构造; 每条声明自检括号平衡。
# 用法: 20_s5.py <模块路径>   （在 10_s4.py 之后运行）
import re
import sys

PATH = sys.argv[1]
s = open(PATH, encoding='utf-8').read()
assert '-- §4 ★ 一般子空间的限制引理' in s and '-- §5 ★★ 一般容量不等式' not in s


def T(*xs):
    out = '(' + xs[-1] + ')'
    for x in reversed(xs[:-1]):
        out = '(trans (' + x + ') ' + out + ')'
    return out


def S(x):
    return '(sym (' + x + '))'


def C(f, p):
    return '(cong (' + f + ') (' + p + '))'


def fmt(t, base=6):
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


def decl_balance(text):
    for chunk in text.split('\n\n'):
        code = '\n'.join(l.split('--')[0] for l in chunk.split('\n'))
        assert code.count('(') == code.count(')'), ('括号不平衡', chunk[:80], code.count('('), code.count(')'))


SOLVE3 = "TritSolver.solve 3 (λ a b c → (a :* (b :* c)) := (b :* (a :* c)))"

# ---------------- sumX-fubini ----------------
STEP1 = "\n    " + "sumFin-cong (λ i → sym (⊗-identityʳ (F x i)))"
XOFUB = fmt(T("sumX-cong step", S("sumX-swap F (λ _ → T₁)"),
              "sumFin-cong (λ i → ⊗-identityʳ (sumX (λ x → F x i)))"), base=4)

# ---------------- par-orth ----------------
PX = "(at₃ (par B c) x)"
WSX = "(at₃ (w s) x)"
BKX = "(at₃ (B k) x)"

SC = "\n    " + "trans (sumX-cong (λ x → " + SOLVE3 + " refl " + WSX + " (c k) " + BKX + ")) (sumX-scale₃ (c k) (λ x → " + WSX + ") (λ x → " + BKX + "))"
INNER = fmt(T(
    "sumX-cong (λ x → trans (⊗-comm " + PX + " " + WSX + ") (trans (cong (λ v → (" + WSX + " ⊗ v)) (par-at₃ B c x)) (sym (sumFin-scale₃ " + WSX + " c (λ k → (at₃ (B k) x))))))",
    "sumX-fubini (λ x k → (" + WSX + " ⊗ ((c k) ⊗ (at₃ (B k) x))))",
    "sumFin-cong (fac s)",
    "sumFin-zero' _ (λ k → trans (cong (λ v → (c k) ⊗ v) (orth s k)) (⊗-zeroʳ (c k)))"), base=8)

COL = fmt(T(
    "sumX-cong (λ x → " + SOLVE3 + " refl " + PX + " (α s) " + WSX + ")",
    "sumX-scale₃ (α s) (λ x → " + PX + ") (λ x → " + WSX + ")",
    "cong (λ v → (α s) ⊗ v) (inner s)",
    "⊗-zeroʳ (α s)"), base=6)

PARORTH = fmt(T(
    "sumX-cong (λ x → sym (sumFin-scale₃ " + PX + " α (λ s → " + WSX + ")))",
    "sumX-fubini (λ x s → (" + PX + ") ⊗ ((α s) ⊗ " + WSX + "))",
    "sumFin-zero' _ col"), base=4)

SEC5 = r'''--------------------------------------------------------------------------------
-- §5 ★★ 一般容量不等式
--------------------------------------------------------------------------------

-- 双重和与单重和交换（Fubini）: Σₓ Σᵢ F x i ≡ Σᵢ Σₓ F x i（sumX-swap 配上单位元 T₁）
sumX-fubini : ∀ {k r} (F : Pos k → Fin r → Trit) → sumX (λ x → sumFin (λ i → F x i)) ≡ sumFin (λ i → sumX (λ x → F x i))
sumX-fubini F =
XOFUB
  where
  step : ∀ x → sumFin (λ i → F x i) ≡ sumFin (λ i → ((F x i) ⊗ T₁))
  step x =
STEP1

-- 参数化的读法: at₃ (Σ cₖ Bₖ) x = Σₖ cₖ·(Bₖ 在 x 处)（x 是变元时 at₃ 不归约, 用这条桥接）
par-at₃ : ∀ {u} (B : Fin u → Mat₃) (c : Fin u → Trit) (x : Pos 3) →
  (at₃ (par B c) x) ≡ sumFin (λ k → ((c k) ⊗ (at₃ (B k) x)))
par-at₃ B c (p , q) = refl

-- 线性参数化的像与 W 正交: ⟨Σ cₖ Bₖ, Σ αₛ wₛ⟩ = Σₖ Σₛ cₖ αₛ ⟨Bₖ, wₛ⟩ = 0
par-orth : ∀ {d u} (w : Fin d → Mat₃) (B : Fin (suc u) → Mat₃) → (∀ t k → dot₃ (w t) (B k) ≡ T₀) →
  ∀ (c : Fin (suc u) → Trit) (α : Fin d → Trit) →
  sumX (λ x → ((at₃ (par B c) x) ⊗ (sumFin (λ s → (α s) ⊗ (at₃ (w s) x))))) ≡ T₀
par-orth w B orth c α =
PARORTH
  where
  -- 提公因子: Σₓ w·(cₖ·b) = cₖ·Σₓ w·b
  fac : ∀ s k → sumX (λ x → (WSX ⊗ ((c k) ⊗ BKX))) ≡ ((c k) ⊗ sumX (λ x → (WSX ⊗ BKX)))
  fac s k =
SC
  -- ⟨Σ cₖ Bₖ, wₛ⟩ = Σₖ cₖ ⟨Bₖ, wₛ⟩ = 0
  inner : ∀ s → sumX (λ x → ((at₃ (par B c) x) ⊗ (at₃ (w s) x))) ≡ T₀
  inner s =
INNER
  -- 对 s 求和: Σₛ αₛ ⟨par B c, wₛ⟩ = 0
  col : ∀ s → sumX (λ x → ((at₃ (par B c) x) ⊗ ((α s) ⊗ (at₃ (w s) x)))) ≡ T₀
  col s =
COL

-- ★★ 一般容量不等式: #{P-项} + (u + 1 + n) ≤ r
--   W 由 w 张成; par B 的像落在 W^⊥ 里; P-项的首因子落在 W 里（inSpan (λ s → at₃ (w s))）, 在 par B 的像上恒零;
--   丢掉它们, 剩下的分解限制到 par B 上至少 (u + 1) + n 项（★ sub-le）。
cap-sub : ∀ (d u n : ℕ) (w : Fin d → Mat₃) (B : Fin (suc u) → Mat₃) →
  (∀ t k → dot₃ (w t) (B k) ≡ T₀) →
  (∀ c → (∀ i j → (par B c) i j ≡ T₀) → ∀ k → c k ≡ T₀) →
  (∀ c m → m ≤ n → NonZero (par B c) → SliceSum (par B c) m → ⊥) →
  ∀ {r} (P : Fin r → Set) (P? : ∀ t → Dec (P t)) (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (∀ t (p : P t) → inSpan (λ s → at₃ (w s)) (ra ρ t)) →
  (yesCnt P?) + (suc u + n) ≤ r
cap-sub d u n w B orth inj H {r} P P? ρ inW =
  -- 右端: N + (r ∸ N) = (r ∸ N) + N = r
  subst (λ v → (yesCnt P?) + (suc u + n) ≤ v)
        (trans (+-comm (yesCnt P?) (r ∸ yesCnt P?)) (m∸n+n≡m (yesCnt≤ P?)))
        (+-monoʳ-≤ (yesCnt P?) (sub-le u n B inj H _ (rank-drops (TB B) P P? ρ′ vanish)))
  where
  ρ′ : RankLE (Fin (suc u) → Trit) (Pos 3) (Out 3) (TB B) r
  ρ′ = rank-cong (λ c y z → SL-sumX (par B c) y z) (rank-slice (Fin (suc u) → Trit) (mm 3) (λ c → at₃ (par B c)) ρ)
  vanish : ∀ t (p : P t) c → (ra ρ′ t c) ≡ T₀
  vanish t p c =
    trans (sumX-cong (λ x → cong (λ v → (at₃ (par B c) x) ⊗ v) (proj₂ (inW t p) x)))
          (par-orth w B orth c (proj₁ (inW t p)))

-- ★★ ρ = 3 的版本（只用 M36 的 ★ SL-not-2）: N(W) + (dim V + 2) ≤ r, 其中 V ⊇ par B 的像
cap₃ : ∀ (d u : ℕ) (w : Fin d → Mat₃) (B : Fin (suc u) → Mat₃) →
  (∀ t k → dot₃ (w t) (B k) ≡ T₀) →
  (∀ c → (∀ i j → (par B c) i j ≡ T₀) → ∀ k → c k ≡ T₀) →
  ∀ {r} (P : Fin r → Set) (P? : ∀ t → Dec (P t)) (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (∀ t (p : P t) → inSpan (λ s → at₃ (w s)) (ra ρ t)) →
  (yesCnt P?) + (suc u + 2) ≤ r
cap₃ d u w B orth inj P P? ρ inW =
  cap-sub d u 2 w B orth inj (λ c m le nz s → nonzero-slice≥3 (par B c) m le nz s) P P? ρ inW

-- dim W = 2 的读法: V 是 7 维时 N(平面) + 9 ≤ r
cap₃-plane : ∀ (w : Fin 2 → Mat₃) (B : Fin 7 → Mat₃) →
  (∀ t k → dot₃ (w t) (B k) ≡ T₀) →
  (∀ c → (∀ i j → (par B c) i j ≡ T₀) → ∀ k → c k ≡ T₀) →
  ∀ {r} (P : Fin r → Set) (P? : ∀ t → Dec (P t)) (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (∀ t (p : P t) → inSpan (λ s → at₃ (w s)) (ra ρ t)) →
  (yesCnt P?) + 9 ≤ r
cap₃-plane = cap₃ 2 6
'''

SEC5 = (SEC5.replace('fac s k =\nSC', 'fac s k =' + SC).replace('WSX', WSX).replace('BKX', BKX).replace('STEP1', STEP1).replace('XOFUB', XOFUB).replace('INNER', INNER).replace('COL', COL).replace('PARORTH', PARORTH))
for ph in ('WSX', 'BKX', 'SC', 'STEP1', 'XOFUB', 'INNER', 'COL', 'PARORTH'):
    assert ph not in SEC5, ph
decl_balance(SEC5)
s = s.rstrip('\n') + '\n\n' + SEC5
open(PATH, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
