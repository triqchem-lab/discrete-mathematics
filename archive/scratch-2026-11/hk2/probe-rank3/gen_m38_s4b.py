#!/usr/bin/env python3
# 生成 M38 §4（★ sub-le 及其推论）并追加到模块。
# 等式链用 T / S / C 逐层构造; 每条声明自检括号平衡。用法: gen_m38_s4b.py <模块路径>
import re
import sys

PATH = sys.argv[1]
s = open(PATH, encoding='utf-8').read()
assert '-- §4 ★ 一般子空间的限制引理' not in s, '§4 已经在文件里'


def T(*xs):
    """trans 链: T(a, b, c) = trans a (trans b c)"""
    out = xs[-1]
    for x in reversed(xs[:-1]):
        out = '(trans ' + x + ' ' + out + ')'
    return out


def S(x):
    return '(sym ' + x + ')'


def C(f, p):
    return '(cong ' + f + ' ' + p + ')'


def fmt(t, base=6):
    """在（前面带空格的）(trans / (cong / (sym 之前断行, 缩进 = base + 2 × 括号深度"""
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
    return r


def decl_balance(text):
    """按空行分块, 每块（去掉注释后）括号平衡"""
    for chunk in text.split('\n\n'):
        code = '\n'.join(l.split('--')[0] for l in chunk.split('\n'))
        assert code.count('(') == code.count(')'), ('括号不平衡', chunk[:80], code.count('('), code.count(')'))


# ---------------- sd 的 slice-eq 与 head-part（sd 的 where 里）----------------
HD = "sumFin (λ t → ((A₀ c t) ⊗ ((B₀ t y) ⊗ (C₀ t z))))"
SB = "((A₀ c t) ⊕ (T₂ ⊗ (A₀ c' t))) ⊗ (B₀ t y)"

sd_eq = T(
    "SL-cong (par B (λ k → (c k) ⊕ (T₂ ⊗ (c' k)))) (λ i j → ((par B c) i j) ⊕ (T₂ ⊗ ((par B c') i j))) y z (λ i j → "
    + S("par-lin B c c' i j") + ")",
    "SL-diff (par B c) (par B c') y z",
    C("λ v → v ⊕ (T₂ ⊗ (TB B c' y z))", "split c y z"),
    C("λ v → ((hd c y z) ⊕ (tl c y z)) ⊕ (T₂ ⊗ v)", "split c' y z"),
    "TritSolver.solve 5 (λ a b a' b' t → (a :+ b) :+ (t :* (a' :+ b')) := (a :+ (t :* a')) :+ (b :+ (t :* b'))) "
    "refl (hd c y z) (tl c y z) (hd c' y z) (tl c' y z) T₂",
    C("λ v → ((hd c y z) ⊕ (T₂ ⊗ (hd c' y z))) ⊕ v", "Sa y z"),
    "⊕-identityʳ ((hd c y z) ⊕ (T₂ ⊗ (hd c' y z)))",
    "head-part y z",
)

head_part = T(
    C("λ v → v ⊕ (T₂ ⊗ (hd c' y z))", "hd-read c y z"),
    C("λ v → (" + HD + ") ⊕ (T₂ ⊗ v)", "hd-read c' y z"),
    C("λ v → (" + HD + ") ⊕ v", "sumFin-scale T₂ (λ t → ((A₀ c' t) ⊗ ((B₀ t y) ⊗ (C₀ t z))))"),
    S("sumFin-add (λ t → ((A₀ c t) ⊗ ((B₀ t y) ⊗ (C₀ t z)))) (λ t → (T₂ ⊗ ((A₀ c' t) ⊗ ((B₀ t y) ⊗ (C₀ t z)))))"),
    "sumFin-cong (λ t → " + S(T(
        "⊗-assoc ((A₀ c t) ⊕ (T₂ ⊗ (A₀ c' t))) (B₀ t y) (C₀ t z)",
        "merge-term (A₀ c t) (A₀ c' t) (B₀ t) (C₀ t) y z")) + ")",
)

# ---------------- par-full 的三段 ----------------
PARFULL = fmt(T("sumFin-combine 3 3 (λ κ → (c κ) ⊗ (B-full κ i j))",
                "sumFin-cong percol",
                "sumFin-cong (λ p → ⊗-comm (δc i p) (c (combine p j)))",
                "sumFin-δ (λ p → c (combine p j)) i"), base=2)
TERM = fmt(T("cong (λ M → (c (combine p q)) ⊗ (M i j)) (B-full-read p q)",
             "cong (λ v → (c (combine p q)) ⊗ (v ⊗ (δc q j))) (δc-sym p i)",
             "cong (λ v → (c (combine p q)) ⊗ ((δc i p) ⊗ v)) (δc-sym q j)",
             "TritSolver.solve 3 (λ a r s → a :* (r :* s) := r :* (a :* s)) refl (c (combine p q)) (δc i p) (δc j q)"), base=4)
PERCOL = fmt(T("sumFin-cong (λ q → term p q)",
               "sumFin-scale₃ (δc i p) (λ q → c (combine p q)) (λ q → δc j q)",
               "cong (λ v → (δc i p) ⊗ v) (sumFin-δ (λ q → c (combine p q)) j)"), base=4)

SEC4 = r'''--------------------------------------------------------------------------------
-- §4 ★ 一般子空间的限制引理
--------------------------------------------------------------------------------

-- 一项的差分并成一项: a·(c·d) + 2·(a′·(c·d)) ≡ ((a + 2a′)·c)·d
merge-term : ∀ (a a' : Trit) (c : Pos 3 → Trit) (d : Out 3 → Trit) y z →
  ((a ⊗ ((c y) ⊗ (d z))) ⊕ (T₂ ⊗ (a' ⊗ ((c y) ⊗ (d z))))) ≡ (((a ⊕ (T₂ ⊗ a')) ⊗ (c y)) ⊗ (d z))
merge-term a a' c d y z =
  sym (trans (⊗-assoc (a ⊕ (T₂ ⊗ a')) (c y) (d z))
             (sym (trans (⊗-distribʳ-⊕ a (T₂ ⊗ a') ((c y) ⊗ (d z)))
                         (cong (λ v → (a ⊗ ((c y) ⊗ (d z))) ⊕ v) (⊗-assoc T₂ a' ((c y) ⊗ (d z)))))))

-- ★ 一般子空间的限制引理: par B 的每个非零取值至少 n + 1 个秩一项 ⟹ 切片族 TB B 至少 (u + 1) + n 项
sub-le : ∀ (u n : ℕ) (B : Fin (suc u) → Mat₃) →
  (∀ c → (∀ i j → (par B c) i j ≡ T₀) → ∀ k → c k ≡ T₀) →
  (∀ c m → m ≤ n → NonZero (par B c) → SliceSum (par B c) m → ⊥) →
  LowerBound (TB B) (suc u + n)
sub-le u n B inj H k ρ = step (k ≤? n)
  where
  -- 项数 ≤ n: 整个分解就是一个至多 n 项的切片, 取 c₀ = δ₀（非零: par B 单射）即与假设矛盾
  c₀ : Fin (suc u) → Trit
  c₀ = δc fzero
  nz₀ : NonZero (par B c₀)
  nz₀ with find₂ (par B c₀)
  ... | inj₁ nz = nz
  ... | inj₂ z = ⊥-elim (T₀≢T₁ (inj c₀ z fzero))
  decomp-slice : ∀ c → SliceSum (par B c) k
  decomp-slice c = record
    { sb = λ t y → (ra ρ t c) ⊗ (rb ρ t y)
    ; sc = rc ρ
    ; slice-eq = λ y z → trans (sym (rank-eq ρ c y z)) (sumFin-cong (λ t → sym (⊗-assoc (ra ρ t c) (rb ρ t y) (rc ρ t z)))) }
  step : Dec (k ≤ n) → suc u + n ≤ k
  step (yes le) = ⊥-elim (H c₀ k le nz₀ (decomp-slice c₀))
  -- 项数 > n: 丢掉前 n 项, 后面的系数单射, 鸽笼
  step (no nle) = subst (λ v → suc u + n ≤ v) done ≤-refl
    where
    n<k : n < k
    n<k = ≰⇒> nle
    j : ℕ
    j = k ∸ suc n
    e : k ≡ n + suc j
    e = trans (sym (m∸n+n≡m n<k)) (trans (+-suc j n) (trans (cong suc (+-comm j n)) (sym (+-suc n j))))
    ρ′ : RankLE (Fin (suc u)) (Pos 3) (Out 3) (TB B) (n + suc j)
    ρ′ = subst (λ M → RankLE (Fin (suc u)) (Pos 3) (Out 3) (TB B) M) e ρ
    -- 前 n 项的记号
    A₀ : (Fin (suc u) → Trit) → Fin n → Trit
    A₀ c t = ra ρ′ (t ↑ˡ suc j) c
    B₀ : Fin n → Pos 3 → Trit
    B₀ t = rb ρ′ (t ↑ˡ suc j)
    C₀ : Fin n → Out 3 → Trit
    C₀ t = rc ρ′ (t ↑ˡ suc j)
    hd : ∀ c y z → Trit
    hd c y z = sumFin (λ t → (A₀ c t) ⊗ ((B₀ t y) ⊗ (C₀ t z)))
    tl : ∀ c y z → Trit
    tl c y z = sumFin (λ i → (ra ρ′ (n ↑ʳ i) c) ⊗ ((rb ρ′ (n ↑ʳ i) y) ⊗ (rc ρ′ (n ↑ʳ i) z)))
    split : ∀ c y z → (TB B c y z) ≡ ((hd c y z) ⊕ (tl c y z))
    split c y z = trans (sym (rank-eq ρ′ c y z)) (sumFin-↑ n (suc j) (λ t → (ra ρ′ t c) ⊗ ((rb ρ′ t y) ⊗ (rc ρ′ t z))))
    -- 后 suc j 项的系数: 单射
    Ψ : (Fin (suc u) → Trit) → Fin (suc j) → Trit
    Ψ c i = ra ρ′ (n ↑ʳ i) c
    Ψ-inj : ∀ c c' → (∀ i → Ψ c i ≡ Ψ c' i) → ∀ t → c t ≡ c' t
    Ψ-inj c c' h t = go (find₂ (par B d))
      where
      d : Fin (suc u) → Trit
      d k' = (c k') ⊕ (T₂ ⊗ (c' k'))
      go : NonZero (par B d) ⊎ (∀ i j → (par B d) i j ≡ T₀) → c t ≡ c' t
      go (inj₁ nz) = ⊥-elim (H d n ≤-refl nz (sd c c' h))
      go (inj₂ z) = ⊖-zero→≡ (c t) (c' t) (trans (cong (λ s → (c t) ⊕ s) (neg≡T₂⊗ (c' t))) (inj d z t))
    -- 差分只剩前 n 项
    sd : ∀ c c' → (∀ i → Ψ c i ≡ Ψ c' i) → SliceSum (par B (λ k → (c k) ⊕ (T₂ ⊗ (c' k)))) n
    sd c c' h = record
      { sb = λ t y → ((A₀ c t) ⊕ (T₂ ⊗ (A₀ c' t))) ⊗ (B₀ t y)
      ; sc = C₀
      ; slice-eq = sd-eq c c' h }
      where
      hd-read : ∀ c'' y z → (hd c'' y z) ≡ sumFin (λ t → (((A₀ c'' t) ⊗ (B₀ t y)) ⊗ (C₀ t z)))
      hd-read c'' y z = sumFin-cong (λ t → sym (⊗-assoc (A₀ c'' t) (B₀ t y) (C₀ t z)))
      tl≡ : ∀ y z → (tl c y z) ≡ (tl c' y z)
      tl≡ y z = sumFin-cong (λ i → cong (λ q → q ⊗ ((rb ρ′ (n ↑ʳ i) y) ⊗ (rc ρ′ (n ↑ʳ i) z))) (h i))
      Sa : ∀ y z → ((tl c y z) ⊕ (T₂ ⊗ (tl c' y z))) ≡ T₀
      Sa y z = trans (cong (λ v → (tl c y z) ⊕ (T₂ ⊗ v)) (sym (tl≡ y z))) (⊕T₂ (tl c y z))
      head-part : ∀ y z → ((hd c y z) ⊕ (T₂ ⊗ (hd c' y z))) ≡ sumFin (λ t → (SB ⊗ (C₀ t z)))
      head-part y z =
SDHEAD
      sd-eq : ∀ y z → (SL (par B (λ k → (c k) ⊕ (T₂ ⊗ (c' k)))) y z) ≡ sumFin (λ t → (SB ⊗ (C₀ t z)))
      sd-eq y z =
SDEQ
    le : suc u ≤ suc j
    le = lin-dim Ψ Ψ-inj
    done : suc u + n ≡ k
    done = trans (+-comm (suc u) n) (trans (cong (λ v → n + v) (+-monoʳ-≤ n le)) (sym e))

-- ★ n = 2 的版本: 只用 M36 的 ★ SL-not-2
sub-le₃ : ∀ (u : ℕ) (B : Fin (suc u) → Mat₃) →
  (∀ c → (∀ i j → (par B c) i j ≡ T₀) → ∀ k → c k ≡ T₀) →
  LowerBound (TB B) (suc u + 2)
sub-le₃ u B inj = sub-le u 2 B inj (λ c m le nz s → nonzero-slice≥3 (par B c) m le nz s)

-- 全空间的参数化: 9 个基矩阵（位置按 combine 编号）
B-full : Fin 9 → Mat₃
B-full κ = basis-mat (proj₁ (remQuot κ)) (proj₂ (remQuot κ))

-- 基矩阵的读法
B-full-read : ∀ (i j : Fin 3) → B-full (combine i j) ≡ basis-mat i j
B-full-read i j = cong (λ p → basis-mat (proj₁ p) (proj₂ p)) (remQuot-combine i j)

-- 参数化把全空间铺满: Σ_{p,q} c (combine p q)·(δ_{p i}·δ_{q j}) ≡ c (combine i j)
par-full : ∀ c i j → (par B-full c) i j ≡ c (combine i j)
par-full c i j =
PARFULL
  where
  -- 一项: c·(δ_{p i}·δ_{q j}) ≡ δ_{i p}·(c·δ_{j q})
  term : ∀ p q → ((c (combine p q)) ⊗ ((B-full (combine p q)) i j)) ≡ ((δc i p) ⊗ ((c (combine p q)) ⊗ (δc j q)))
  term p q =
TERM
  -- 对 q 求和: δ_{i p}·Σ_q c (combine p q)·δ_{j q} ≡ δ_{i p}·c (combine p j)
  percol : ∀ p → sumFin (λ q → ((c (combine p q)) ⊗ ((B-full (combine p q)) i j))) ≡ ((δc i p) ⊗ (c (combine p j)))
  percol p =
PERCOL

par-full-inj : ∀ c → (∀ i j → (par B-full c) i j ≡ T₀) → ∀ k → c k ≡ T₀
par-full-inj c z k with combine-surjective k
... | i , j , hij = trans (sym (cong c hij)) (trans (sym (par-full c i j)) (z i j))

-- ★ M37 的 11 经由本件重新得到（同一个鸽笼论证的另一个排版）
full-le11′ : LowerBound FT 11
full-le11′ r ρ = sub-le₃ 8 B-full par-full-inj r (rank-pull (Fin 9) FT (par B-full) ρ)
'''

SEC4 = (SEC4.replace('SDHEAD', fmt(head_part, base=8)).replace('SDEQ', fmt(sd_eq, base=8))
        .replace('PARFULL', PARFULL).replace('TERM', TERM).replace('PERCOL', PERCOL))
for ph in ('SDHEAD', 'SDEQ', 'PARFULL', 'TERM', 'PERCOL'):
    assert ph not in SEC4, ph
decl_balance(SEC4)
s = s.rstrip('\n') + '\n\n' + SEC4
open(PATH, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
