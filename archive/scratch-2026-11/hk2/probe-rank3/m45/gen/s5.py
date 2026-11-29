"""生成 M45 §5（module FlattenRows）的文本。所有长项由构造器生成, 括号平衡由构造保证。每一步的类型写在注释里。"""


def TR(*ps):
    out = ps[-1]
    for p in reversed(ps[:-1]):
        out = '(trans ' + p + ' ' + out + ')'
    return out


def CG(f, p):
    return '(cong ' + f + ' ' + p + ')'


def L(binders, body):
    return '(λ ' + binders + ' → ' + body + ')'


def SOLVE(binders, lhs, rhs, args):
    n = len(binders.split())
    return '(TritSolver.solve %d (λ %s → %s := %s) refl %s)' % (n, binders, lhs, rhs, args)


X_R = "(proj₁ (sel k₀ r))"
K_R = "(proj₂ (sel k₀ r))"
HMR = "(Hm %s %s a)" % (X_R, K_R)            # Hm x_r k′_r a
KCA = "(κ (combine a k₀))"
KAB = "(κ (combine a b))"

# ---------- step: κ(combine a b) ⊗ TH x (a,b) (k′,k₀) ≡ δc k₀ b ⊗ (κ(combine a b) ⊗ Hm x k′ a) ----------
STEP = TR(CG(L('q', "%s ⊗ q" % KAB), "(read x a b k' k₀)"),
          CG(L('q', "%s ⊗ (q ⊗ (Hm x k' a))" % KAB), "(δc-sym b k₀)"),
          SOLVE('x₁ d h₁', '(x₁ :* (d :* h₁))', '(d :* (x₁ :* h₁))', "%s (δc k₀ b) (Hm x k' a)" % KAB))

# ---------- col-eq 的 chain: Σ_j κ j ⊗ TH x (rows j) (k′,k₀) ≡ Σ_a κ(combine a k₀) ⊗ Hm x k′ a ----------
G = "(κ j) ⊗ (TH x (rows j) (k' , k₀))"
c1 = "(sumFin-combine 3 3 (λ j → %s))" % G
c2 = "(sumFin-cong (λ a → %s))" % ("(sumFin-cong (λ b → %s))" % CG(L('q', "%s ⊗ (TH x q (k' , k₀))" % KAB), "(remQuot-combine a b)"))
c3 = "(sumFin-cong (λ a → sumFin-cong (λ b → (step κ k₀ x k' a b))))"
c4 = "(sumFin-cong (λ a → sumFin-δ (λ b → %s ⊗ (Hm x k' a)) k₀))" % KAB
CHAIN1 = TR(c1, c2, c3, c4)

# ---------- indep-k 的 chain: T₀ ≡ κ(combine q k₀) ----------
s1 = "(sym %s)" % TR("(sumFin-⊗ʳ (λ r → C k₀ q r) T₀)", "(⊗-zeroʳ (sumFin (λ r → C k₀ q r)))")          # T₀ ≡ Σ_r C_r ⊗ T₀
s2 = "(sumFin-cong (λ r → %s))" % CG(L('q₁', "(C k₀ q r) ⊗ q₁"), "(sym (eqs %s %s))" % (X_R, K_R))   # ≡ Σ_r C_r ⊗ E_r
s2b = "(sumFin-cong (λ r → %s))" % CG(L('q₁', "(C k₀ q r) ⊗ q₁"), "(sumFin-cong (λ a → (⊗-comm %s %s)))" % (KCA, HMR))   # ≡ Σ_r C_r ⊗ Σ_a (Hm ⊗ κ)
s3 = "(sumFin-swap-lin 3 3 (λ r → C k₀ q r) (λ a r → %s) (λ a → %s))" % (HMR, KCA)                    # ≡ Σ_a (Σ_r C_r ⊗ Hm) ⊗ κ_a
s4 = "(sumFin-cong (λ a → %s))" % CG(L('q₁', "q₁ ⊗ %s" % KCA), "(cert k₀ q a)")                       # ≡ Σ_a δc q a ⊗ κ_a
s6 = "(sumFin-δ (λ a → %s) q)" % KCA                                                               # ≡ κ(combine q k₀)
CHAIN2 = TR(s1, s2, s2b, s3, s4, s6)
for t in (STEP, CHAIN1, CHAIN2):
    assert t.count('(') == t.count(')'), t[:100]

TEXT = r'''--------------------------------------------------------------------------------
-- §5 ★ 展平 9 的证书格式
--------------------------------------------------------------------------------

-- TH 写在 e 个基向量上, 读法是 TH x (a, b) (k′, k) = [b = k]·Hm x k′ a。
-- 证书: 对每一列 k₀, 选 3 行 (x, k′)（sel）与一个 3×3 矩阵 C, 使 C·(选中的 3 行) = I（cert）。
-- 结论: 9 行 (y 的 9 个点) 线性无关, 所以 TH 沿 y 的展平秩是 9。
module FlattenRows (e : ℕ) (TH : Fin e → Pos 3 → Out 3 → Trit) (Hm : Fin e → Fin 3 → Fin 3 → Trit)
                  (read : ∀ (x : Fin e) (a b k' k : Fin 3) → (TH x (a , b) (k' , k)) ≡ ((δc b k) ⊗ (Hm x k' a)))
                  (sel : Fin 3 → Fin 3 → Fin e × Fin 3)
                  (C : Fin 3 → Fin 3 → Fin 3 → Trit)
                  (cert : ∀ (k₀ q a' : Fin 3) → sumFin (λ r → (C k₀ q r) ⊗ (Hm (proj₁ (sel k₀ r)) (proj₂ (sel k₀ r)) a')) ≡ (δc q a')) where

  rows : Fin 9 → Pos 3
  rows j = remQuot {3} 3 j

  -- 一项: 代入读法, 把 [b = k₀] 换成 [k₀ = b], 再把与 b 无关的因子收进去
  step : ∀ (κ : Fin 9 → Trit) (k₀ : Fin 3) (x : Fin e) (k' a b : Fin 3) →
    ((κ (combine a b)) ⊗ (TH x (a , b) (k' , k₀))) ≡ ((δc k₀ b) ⊗ ((κ (combine a b)) ⊗ (Hm x k' a)))
  step κ k₀ x k' a b = @STEP@

  -- 9 行的线性关系在 (k′, k₀) 处取值: 其余列的项都带 [b = k₀] 因子, 所以只剩这一列
  col-eq : ∀ (κ : Fin 9 → Trit) (k₀ : Fin 3) (x : Fin e) (k' : Fin 3) → (sumFin (λ j → (κ j) ⊗ (TH x (rows j) (k' , k₀)))) ≡ T₀ →
    sumFin (λ a → (κ (combine a k₀)) ⊗ (Hm x k' a)) ≡ T₀
  col-eq κ k₀ x k' h = trans (sym chain) h
    where
    chain : sumFin (λ j → (κ j) ⊗ (TH x (rows j) (k' , k₀))) ≡ sumFin (λ a → (κ (combine a k₀)) ⊗ (Hm x k' a))
    chain = @CHAIN1@

  -- 一列上的 3 行独立 ⟹ 这一列的 3 个系数为零:
  --   T₀ ≡ Σ_r C_r ⊗ T₀ ≡ Σ_r C_r ⊗ (选中的 3 行各自的方程) ≡ … ≡ Σ_a [q = a] ⊗ κ_a ≡ κ_q
  indep-k : ∀ (κ : Fin 9 → Trit) (k₀ : Fin 3) → (∀ (x : Fin e) (k' : Fin 3) → sumFin (λ a → (κ (combine a k₀)) ⊗ (Hm x k' a)) ≡ T₀) →
    ∀ (q : Fin 3) → (κ (combine q k₀)) ≡ T₀
  indep-k κ k₀ eqs q = sym chain
    where
    chain : T₀ ≡ (κ (combine q k₀))
    chain = @CHAIN2@

  -- 9 行线性无关
  indep : ∀ (κ : Fin 9 → Trit) → (∀ (x : Fin e) z → sumFin (λ j → (κ j) ⊗ (TH x (rows j) z)) ≡ T₀) → ∀ j → (κ j) ≡ T₀
  indep κ hyp j = go (combine-surjective {3} {3} j)
    where
    go : Σ (Fin 3) (λ a → Σ (Fin 3) (λ b → (combine {3} {3} a b) ≡ j)) → (κ j) ≡ T₀
    go (a , b , hij) = trans (sym (cong κ hij)) (indep-k κ b (λ x k' → col-eq κ b x k' (hyp x (k' , b))) a)

  -- ★ 沿 y 展平秩 9
  bound : ∀ {r} → RankLE (Fin e) (Pos 3) (Out 3) TH r → 9 ≤ r
  bound ρ = rows-bound-y TH ρ rows indep
'''
for k, v in (('@STEP@', STEP), ('@CHAIN1@', CHAIN1), ('@CHAIN2@', CHAIN2)):
    assert TEXT.count(k) == 1
    TEXT = TEXT.replace(k, v)
if __name__ == '__main__':
    import sys
    open(sys.argv[1], 'w', encoding='utf-8').write(TEXT)
    print('s5 →', TEXT.count('\n'), '行')
