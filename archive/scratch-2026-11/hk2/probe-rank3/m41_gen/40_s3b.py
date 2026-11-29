#!/usr/bin/env python3
# 生成 M41 §3b（余项的下界）与 §4（主定理）。环语法项由函数构造并断言平衡。用法: 40_s3b.py <模块路径>
import sys

PATH = sys.argv[1]
s = open(PATH, encoding='utf-8').read()
assert '-- §3b 余项的切片张成' not in s, '§3b 已经在文件里'


def R(*xs):
    out = xs[0]
    for x in xs[1:]:
        out = '(' + out + ' :* ' + x + ')'
    return out


def P(*xs):
    out = xs[0]
    for x in xs[1:]:
        out = '(' + out + ' :+ ' + x + ')'
    return out


def N(x):
    return '(:- ' + x + ')'


T0, T1 = '(conₜ T₀)', '(conₜ T₁)'
a, be, se, r, p, q, e = 'a', 'be', 'se', 'r', 'p', 'q', 'e'
# term₀: ((T₁ ⊗ a) ⊕ (T₀ ⊗ (be ⊕ −se))) ⊗ ((r ⊗ ((T₁ ⊗ p) ⊕ (T₀ ⊗ q))) ⊕ −((q ⊗ T₁) ⊗ e)) ≡ a ⊗ ((r ⊗ p) ⊕ −(q ⊗ e))
S_T0 = R(P(R(T1, a), R(T0, P(be, N(se)))), P(R(r, P(R(T1, p), R(T0, q))), N(R(R(q, T1), e))))
S_T0_RHS = R(a, P(R(r, p), N(R(q, e))))
# term₁: ((T₀ ⊗ a) ⊕ (T₁ ⊗ (be ⊕ −se))) ⊗ ((r ⊗ ((T₀ ⊗ p) ⊕ (T₁ ⊗ q))) ⊕ −((q ⊗ T₀) ⊗ e)) ≡ (be ⊕ −se) ⊗ (r ⊗ q)
S_T1 = R(P(R(T0, a), R(T1, P(be, se))), P(R(r, P(R(T0, p), R(T1, q))), N(R(R(q, T0), e))))
S_T1_RHS = R(P(be, se), R(r, q))
# 第二步 (x = 0): a ⊗ ((r ⊗ p) ⊕ −(q ⊗ e)) ≡ (r ⊗ (p ⊗ a)) ⊕ (q ⊗ −(a ⊗ e))
S_S0 = R(a, P(R(r, p), N(R(q, e))))
S_S0_RHS = P(R(r, R(p, a)), R(q, N(R(a, e))))
# 第二步 (x = 1): (be ⊕ −se) ⊗ (r ⊗ q) ≡ r ⊗ (q ⊗ (be ⊕ −se))
S_S1 = S_T1_RHS
S_S1_RHS = R(r, R(q, P(be, se)))
# 末尾: (p ⊗ a) ⊕ −(q ⊗ se) ⊕ (q ⊗ (be ⊕ −se)) ≡ (p ⊗ a) ⊕ (q ⊗ be)
S_W = P(P(R(p, a), N(R(q, se))), R(q, P(be, se)))
S_W_RHS = P(R(p, a), R(q, be))
# 读数: (T₁ ⊗ a) ⊕ (T₀ ⊗ be) ≡ a ; (T₀ ⊗ a) ⊕ (T₁ ⊗ be) ≡ be
S_RA, S_RA_RHS = P(R(T1, a), R(T0, be)), a
S_RB, S_RB_RHS = P(R(T0, a), R(T1, be)), be
# neg-sum 的末步: q ⊗ (T₂ ⊗ x) ≡ −(q ⊗ x)
S_NS, S_NS_RHS = R(q, R('(conₜ T₂)', 'x')), N(R(q, 'x'))
for t in (S_T0, S_T0_RHS, S_T1, S_T1_RHS, S_S0, S_S0_RHS, S_S1, S_S1_RHS, S_W, S_W_RHS, S_RA, S_RB, S_NS, S_NS_RHS):
    assert t.count('(') == t.count(')'), t


def solve(n, lam, *args):
    return '(TritSolver.solve %d (λ %s → ' % (n, lam) + ' '.join(args) + ')'


SEC = r'''--------------------------------------------------------------------------------
-- §3b 余项的切片张成
--------------------------------------------------------------------------------

-- 负号与求和交换: q ⊗ Σ negate (f b) ≡ negate (q ⊗ Σ f b)
neg-sum : ∀ (q : Trit) (f : Fin 3 → Trit) → (q ⊗ sumFin (λ b → negate (f b))) ≡ negate (q ⊗ sumFin f)
neg-sum q f =
  trans (cong (λ v → q ⊗ v) (sumFin-cong (λ b → negate-T₂ (f b))))
        (trans (cong (λ v → q ⊗ v) (sumFin-scale T₂ f))
               (@SOLVE_NS@ := @R_NS@) refl q (sumFin f)))

-- 余项限制到 c = 基向量、y = (2, b), 并把 z 放到首位
S₅ : (Pos 3 → Trit) → (Pos 3 → Trit) → (Pos 3 → Trit) → Out 3 → Fin 2 → Fin 3 → Trit
S₅ u v w z x b = Res₅ u v w (δc x) z (r₅ b)

module ResSpan₅ (u v w : Pos 3 → Trit) (r₃ : ℕ) (ρ : RankLE (Fin 2 → Trit) (Out 3) (Pos 3) (Res₅ u v w) r₃) where

  -- 限制到 c = 基向量
  ρX : RankLE (Fin 2) (Out 3) (Pos 3) (λ x z y → Res₅ u v w (δc x) z y) r₃
  ρX = rank-pull (Fin 2) (Res₅ u v w) δc ρ

  -- y 限制到 y = (2, b)
  ρp : RankLE (Fin 3) (Out 3) (Fin 2) (λ b z x → Res₅ u v w (δc x) z (r₅ b)) r₃
  ρp =
    rank-pull (Fin 3) (λ y z x → Res₅ u v w (δc x) z y) r₅
      (rank-swap (λ z y x → Res₅ u v w (δc x) z y) (rank-rot (λ x z y → Res₅ u v w (δc x) z y) ρX))

  -- z 放到首位
  ρS : RankLE (Out 3) (Fin 2) (Fin 3) (S₅ u v w) r₃
  ρS = rank-rot (λ b z x → Res₅ u v w (δc x) z (r₅ b)) ρp

  module SG = SpanGen (Out 3) (Fin 2) (Fin 3) (S₅ u v w) r₃ ρS 2 3 (λ x → x) (λ b → b)

  -- 系数的读法
  α : (Fin 6 → Trit) → Fin 3 → Trit
  α κ b = κ (combine {2} {3} fzero b)

  β : (Fin 6 → Trit) → Fin 3 → Trit
  β κ b = κ (combine {2} {3} (fsuc fzero) b)

  -- 未知量的线性组合: ΣE κ b = Σ_{b′} (α κ b′) ⊗ E₅ u v w b′ b
  ΣE : (Fin 6 → Trit) → Fin 3 → Trit
  ΣE κ b = sumFin (λ b' → (α κ b') ⊗ (E₅ u v w b' b))

  -- 嵌入: x = 0 时系数是 α, x = 1 时是 β ⊕ ΣE（把未知量从 z = (2,k) 处的值里消掉）
  emb₅ : (Fin 6 → Trit) → Fin 2 → Fin 3 → Trit
  emb₅ κ x b = ((δc fzero x) ⊗ (α κ b)) ⊕ ((δc (fsuc fzero) x) ⊗ ((β κ b) ⊕ (ΣE κ b)))

  -- 嵌入后的组合在 z 处的值: 只在 z = (1,k)、(2,k) 处非零, 值是 α κ k、β κ k
  val : (Fin 6 → Trit) → Out 3 → Trit
  val κ (k' , k) = ((δc k' (fsuc fzero)) ⊗ (α κ k)) ⊕ ((δc k' (fsuc (fsuc fzero))) ⊗ (β κ k))

  -- x = 0 那一行的和
  row₀ : ∀ κ k' k → sumFin (λ b → (emb₅ κ fzero b) ⊗ (S₅ u v w (k' , k) fzero b)) ≡
         (((δc k' (fsuc fzero)) ⊗ (α κ k)) ⊕ negate ((δc k' (fsuc (fsuc fzero))) ⊗ (ΣE κ k)))
  row₀ κ k' k =
    trans (sumFin-cong tm₀)
          (trans (sumFin-cong st₀)
                (trans (sumFin-add (λ b → (δc k b) ⊗ ((δc k' (fsuc fzero)) ⊗ (α κ b))) (λ b → (δc k' (fsuc (fsuc fzero))) ⊗ negate ((α κ b) ⊗ (E₅ u v w b k))))
                      (trans (cong (λ t → t ⊕ (sumFin (λ b → (δc k' (fsuc (fsuc fzero))) ⊗ negate ((α κ b) ⊗ (E₅ u v w b k))))) (sumFin-δ (λ b → (δc k' (fsuc fzero)) ⊗ (α κ b)) k))
                            (trans (cong (λ t → ((δc k' (fsuc fzero)) ⊗ (α κ k)) ⊕ t) (sumFin-scale (δc k' (fsuc (fsuc fzero))) (λ b → negate ((α κ b) ⊗ (E₅ u v w b k)))))
                                  (trans (cong (λ t → ((δc k' (fsuc fzero)) ⊗ (α κ k)) ⊕ t) (neg-sum (δc k' (fsuc (fsuc fzero))) (λ b → (α κ b) ⊗ (E₅ u v w b k)))) refl)))))
    where
    -- 一项: 代入显式形状, 再把 x = 0 处的系数读成 α
    tm₀ : ∀ b → ((emb₅ κ fzero b) ⊗ (S₅ u v w (k' , k) fzero b)) ≡ ((α κ b) ⊗ (((δc b k) ⊗ (δc k' (fsuc fzero))) ⊕ negate ((δc k' (fsuc (fsuc fzero))) ⊗ (E₅ u v w b k))))
    tm₀ b =
      trans (cong (λ t → (emb₅ κ fzero b) ⊗ t) (S₅-eval u v w b (δc fzero) k' k))
            (@SOLVE_T0@ := @R_T0@) refl (α κ b) (β κ b) (ΣE κ b) (δc b k) (δc k' (fsuc fzero)) (δc k' (fsuc (fsuc fzero))) (E₅ u v w b k))
    -- 一项: 提出公因子, δ 换成 δc k b
    st₀ : ∀ b → ((α κ b) ⊗ (((δc b k) ⊗ (δc k' (fsuc fzero))) ⊕ negate ((δc k' (fsuc (fsuc fzero))) ⊗ (E₅ u v w b k)))) ≡
                 (((δc k b) ⊗ ((δc k' (fsuc fzero)) ⊗ (α κ b))) ⊕ ((δc k' (fsuc (fsuc fzero))) ⊗ negate ((α κ b) ⊗ (E₅ u v w b k))))
    st₀ b =
      trans (cong (λ t → (α κ b) ⊗ ((t ⊗ (δc k' (fsuc fzero))) ⊕ negate ((δc k' (fsuc (fsuc fzero))) ⊗ (E₅ u v w b k)))) (δc-sym b k))
            (@SOLVE_S0@ := @R_S0@) refl (α κ b) (δc k b) (δc k' (fsuc fzero)) (δc k' (fsuc (fsuc fzero))) (E₅ u v w b k))

  -- x = 1 那一行的和
  row₁ : ∀ κ k' k → sumFin (λ b → (emb₅ κ (fsuc fzero) b) ⊗ (S₅ u v w (k' , k) (fsuc fzero) b)) ≡
         ((δc k' (fsuc (fsuc fzero))) ⊗ ((β κ k) ⊕ (ΣE κ k)))
  row₁ κ k' k =
    trans (sumFin-cong tm₁) (trans (sumFin-cong st₁) (sumFin-δ (λ b → (δc k' (fsuc (fsuc fzero))) ⊗ ((β κ b) ⊕ (ΣE κ b))) k))
    where
    tm₁ : ∀ b → ((emb₅ κ (fsuc fzero) b) ⊗ (S₅ u v w (k' , k) (fsuc fzero) b)) ≡
                 (((β κ b) ⊕ (ΣE κ b)) ⊗ ((δc b k) ⊗ (δc k' (fsuc (fsuc fzero)))))
    tm₁ b =
      trans (cong (λ t → (emb₅ κ (fsuc fzero) b) ⊗ t) (S₅-eval u v w b (δc (fsuc fzero)) k' k))
            (@SOLVE_T1@ := @R_T1@) refl (α κ b) (β κ b) (ΣE κ b) (δc b k) (δc k' (fsuc fzero)) (δc k' (fsuc (fsuc fzero))) (E₅ u v w b k))
    st₁ : ∀ b → (((β κ b) ⊕ (ΣE κ b)) ⊗ ((δc b k) ⊗ (δc k' (fsuc (fsuc fzero))))) ≡
                 ((δc k b) ⊗ ((δc k' (fsuc (fsuc fzero))) ⊗ ((β κ b) ⊕ (ΣE κ b))))
    st₁ b =
      trans (cong (λ t → ((β κ b) ⊕ (ΣE κ b)) ⊗ (t ⊗ (δc k' (fsuc (fsuc fzero))))) (δc-sym b k))
            (@SOLVE_S1@ := @R_S1@) refl (β κ b) (ΣE κ b) (δc k b) (δc k' (fsuc (fsuc fzero))))

  -- ★ 嵌入后的组合就是 val: 未知量的组合 ΣE 在 z = (2, k) 处被消掉
  Wemb : ∀ κ z → (SG.W (emb₅ κ) z) ≡ (val κ z)
  Wemb κ (k' , k) =
    trans (sumFin-sum₂ (λ x → sumFin (λ b → (emb₅ κ x b) ⊗ (S₅ u v w (k' , k) x b))))
          (trans (cong (λ t → t ⊕ (sumFin (λ b → (emb₅ κ (fsuc fzero) b) ⊗ (S₅ u v w (k' , k) (fsuc fzero) b)))) (row₀ κ k' k))
                (trans (cong (λ t → (((δc k' (fsuc fzero)) ⊗ (α κ k)) ⊕ negate ((δc k' (fsuc (fsuc fzero))) ⊗ (ΣE κ k))) ⊕ t) (row₁ κ k' k))
                      (@SOLVE_W@ := @R_W@) refl (δc k' (fsuc fzero)) (δc k' (fsuc (fsuc fzero))) (α κ k) (β κ k) (ΣE κ k))))

  -- 读数: z = (1, k) 处读出 α, z = (2, k) 处读出 β
  val-readα : ∀ κ k → (val κ (fsuc fzero , k)) ≡ (α κ k)
  val-readα κ k = @SOLVE_RA@ := @R_RA@) refl (α κ k) (β κ k)

  val-readβ : ∀ κ k → (val κ (fsuc (fsuc fzero) , k)) ≡ (β κ k)
  val-readβ κ k = @SOLVE_RB@ := @R_RB@) refl (α κ k) (β κ k)

-- ★★ 余项至少 6 项: 三个未知量无论取什么, z = (1,k)、(2,k) 六个切片线性无关
res-bound₅ : ∀ r₃ u v w → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) (Res₅ u v w) r₃ → 6 ≤ r₃
res-bound₅ r₃ u v w ρ = lin-dim (λ κ → RS.SG.coord (RS.emb₅ κ)) inj
  where
  module RS = ResSpan₅ u v w r₃ ρ
  -- 坐标相同 ⟹ 组合处处相同 ⟹ α、β 相同 ⟹ 系数向量相同
  inj : ∀ κ κ' → (∀ i → (RS.SG.coord (RS.emb₅ κ)) i ≡ (RS.SG.coord (RS.emb₅ κ')) i) → ∀ j → κ j ≡ κ' j
  inj κ κ' h j = go (combine-surjective {2} {3} j)
    where
    w-eq : ∀ z → (RS.SG.W (RS.emb₅ κ) z) ≡ (RS.SG.W (RS.emb₅ κ') z)
    w-eq z =
      trans (sym (RS.SG.span-full (RS.emb₅ κ) z))
            (trans (sumFin-cong (λ i → cong (λ t → t ⊗ (ra RS.ρS i z)) (h i))) (RS.SG.span-full (RS.emb₅ κ') z))
    v-eq : ∀ z → (RS.val κ z) ≡ (RS.val κ' z)
    v-eq z = trans (sym (RS.Wemb κ z)) (trans (w-eq z) (RS.Wemb κ' z))
    -- x = 0 的系数在 z = (1, k) 处读出, x = 1 的在 z = (2, k) 处读出
    go : Σ (Fin 2) (λ x → Σ (Fin 3) (λ k → (combine {2} {3} x k) ≡ j)) → κ j ≡ κ' j
    go (fzero , k , hij) =
      trans (sym (cong κ hij))
            (trans (trans (sym (RS.val-readα κ k)) (trans (v-eq (fsuc fzero , k)) (RS.val-readα κ' k))) (cong κ' hij))
    go ((fsuc fzero) , k , hij) =
      trans (sym (cong κ hij))
            (trans (trans (sym (RS.val-readβ κ k)) (trans (v-eq (fsuc (fsuc fzero) , k)) (RS.val-readβ κ' k))) (cong κ' hij))

--------------------------------------------------------------------------------
-- §4 主定理
--------------------------------------------------------------------------------

-- 6 ≤ pred (pred (pred r)) ⟹ 9 ≤ r
@ARITH@

-- ★★ 轨道 5 的张量至少 9 项（切片轴在第三位的写法）: 三次规范化 ⟹ 余项 r ∸ 3 项, 余项至少 6 项
V₅-bound′ : ∀ r → RankLE (Fin 2 → Trit) (Out 3) (Pos 3) T₅′ r → 9 ≤ r
V₅-bound′ r ρ with normalize₅ r ρ
... | (u , (v , w)) , ρ₃ = arith₉ r (res-bound₅ (pred (pred (pred r))) u v w ρ₃)

-- ★★ 轨道 5 的张量至少 9 项
V₅-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ r → 9 ≤ r
V₅-bound r ρ = V₅-bound′ r ρ′
  where
  -- 对调 (c, y, z) 的后两个: 先对调前两个, 再轮回一次
  ρ₁ : RankLE (Pos 3) (Fin 2 → Trit) (Out 3) (λ y x z → T₅ x y z) r
  ρ₁ = rank-swap T₅ ρ
  ρ′ : RankLE (Fin 2 → Trit) (Out 3) (Pos 3) T₅′ r
  ρ′ = rank-rot (λ y x z → T₅ x y z) ρ₁
'''

# arith₉: 逐个 r < 9 推出矛盾
FIN = ['zero'] + ['(suc ' * k + 'zero' + ')' * k for k in range(1, 9)]
lines = ['arith₉ : ∀ r → 6 ≤ pred (pred (pred r)) → 9 ≤ r']
for k in range(9):
    d = max(k - 3, 0)             # pred³ r 的值
    n = 5 - d                     # 需要 suc d ≤ 6: d ≤ 5 是 ≤-step 嵌 5 − d 层, 外面一层 s≤s
    wit = '(s≤s (' + '≤-step (' * n + '≤-refl' + ')' * n + '))'
    lines.append('arith₉ %s h = ⊥-elim (<⇒≱ %s h)' % (FIN[k], wit))
lines.append('arith₉ (suc (suc (suc (suc (suc (suc (suc (suc (suc r))))))))) h = m≤m+n 9 r')
ARITH = '\n'.join(lines)

def open_solve(n, lam, lhs):
    return 'TritSolver.solve %d (λ %s → ' % (n, lam) + lhs


REP = {
    '@SOLVE_NS@': open_solve(2, 'q x', S_NS), '@R_NS@': S_NS_RHS,
    '@SOLVE_T0@': open_solve(7, 'a be se r p q e', S_T0), '@R_T0@': S_T0_RHS,
    '@SOLVE_S0@': open_solve(5, 'a r p q e', S_S0), '@R_S0@': S_S0_RHS,
    '@SOLVE_T1@': open_solve(7, 'a be se r p q e', S_T1), '@R_T1@': S_T1_RHS,
    '@SOLVE_S1@': open_solve(4, 'be se r q', S_S1), '@R_S1@': S_S1_RHS,
    '@SOLVE_W@': open_solve(5, 'p q a be se', S_W), '@R_W@': S_W_RHS,
    '@SOLVE_RA@': open_solve(2, 'a be', S_RA), '@R_RA@': S_RA_RHS,
    '@SOLVE_RB@': open_solve(2, 'a be', S_RB), '@R_RB@': S_RB_RHS,
    '@ARITH@': ARITH,
}
for k, v in REP.items():
    assert SEC.count(k) == 1, k
    SEC = SEC.replace(k, v)
assert SEC.count('@') == 0, [l for l in SEC.split('\n') if '@' in l][:3]
for chunk in SEC.split('\n\n'):
    code = '\n'.join(l.split('--')[0] for l in chunk.split('\n'))
    assert code.count('(') == code.count(')'), ('括号不平衡', chunk[:70], code.count('('), code.count(')'))
s = s.rstrip('\n') + '\n\n' + SEC
open(PATH, 'w', encoding='utf-8').write(s)
print('→ %d 字节, %d 行' % (len(s.encode('utf-8')), s.count('\n') + 1))
