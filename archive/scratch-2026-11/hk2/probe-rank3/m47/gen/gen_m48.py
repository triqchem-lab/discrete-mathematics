#!/usr/bin/env python3
# 生成 M48（证书轨道 11 的回溯树实例: 2 维, L = 10, 4 片叶子, 最深 7）。
# 用法: gen_m48.py <仓库根> <输出路径>。数据由 GF(3) 线代从证书算出; 表的正确性由内核的 refl 子句核对。
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = sys.argv[1]
OUT = sys.argv[2]
sys.path.insert(0, '/tmp/hk2/probe-rank3/m45')
sys.path.insert(0, os.path.join(ROOT, 'engineering'))
import lin3                                     # noqa: E402
import wang_cert_check as base                  # noqa: E402
import wang_cert_check_fq as F                  # noqa: E402

F.P = 3
CERT = os.path.join(ROOT, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt')
cert = base.parse_certificate(CERT)
ORBITS = [q for q in cert['orbits'] if q['index'] == 11]
assert len(ORBITS) == 1
O = ORBITS[0]
ROWS = list(F.rows_from_bytes_fq(b''.join(O['raw_rows']), 9))
ROWS9 = [tuple(F.digit(v, k) for k in range(9)) for v in ROWS]
L = O['rank_lower_bound']
assert O['kind'] == 'backtracking' and L == 10 and len(ROWS9) == 7, (O['kind'], L, len(ROWS9))
B = lin3.nullspace(ROWS9, 9)
assert len(B) == 2


def ip(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


MINIMAL = F.build_minimal_fq(ROWS)
M9 = [tuple(F.digit(v, k) for k in range(9)) for v in MINIMAL]
N = len(MINIMAL)
assert N == 4
# 候选限制到 V 上的泛函: ω_i,k = <B_k, m_i>
W = [tuple(ip(b, m) for b in B) for m in M9]
assert all(any(w) for w in W) and len({lin3.canonical(w) for w in W}) == N
# 每个候选的超平面直线、矩阵、逆
H, MAT, INV = [], [], []
for i, w in enumerate(W):
    hs = lin3.nullspace([list(w)], 2)
    assert len(hs) == 1
    h = hs[0]
    vec9 = tuple(sum(h[k] * B[k][j] for k in range(2)) % 3 for j in range(9))
    ns = lin3.nullspace(ROWS9 + [M9[i]], 9)          # 证书叶子: (约束行 + m_i) 的零空间
    assert len(ns) == 1 and lin3.canonical(ns[0]) == lin3.canonical(vec9), i
    M = [[sum(h[k] * B[k][3 * r + c] for k in range(2)) % 3 for c in range(3)] for r in range(3)]
    H.append(h)
    MAT.append(M)
    INV.append(lin3.inv3(M))
assert lin3.rank(MAT[0], 3) == 1 and INV[0] is None
for i in (1, 2, 3):
    assert lin3.rank(MAT[i], 3) == 3 and INV[i] is not None
    assert [[sum(INV[i][a][b] * MAT[i][b][c] for b in range(3)) % 3 for c in range(3)] for a in range(3)] == [
        [1 if a == b else 0 for b in range(3)] for a in range(3)]
# 覆盖表
COV = {}
for a in itertools.product(range(3), repeat=2):
    if not any(a):
        continue
    c = lin3.canonical(a)
    hit = [i for i, w in enumerate(W) if lin3.canonical(w) == c]
    assert len(hit) == 1, (a, hit)
    fz = next(k for k in range(2) if a[k])
    mu = a[fz] * lin3.INV[W[hit[0]][fz]] % 3
    assert tuple(mu * W[hit[0]][k] % 3 for k in range(2)) == a
    COV[a] = (hit[0], mu)
assert len(COV) == 8


def fin(k):
    return 'fzero' if k == 0 else '(fsuc ' * k + 'fzero' + ')' * k


def trit(v):
    return ('T₀', 'T₁', 'T₂')[v]


def mat_lit(digits):
    terms = []
    for r in range(3):
        for c in range(3):
            v = digits[3 * r + c]
            if v:
                terms.append('(%s ⊗ ((δc i %s) ⊗ (δc j %s)))' % (trit(v), fin(r), fin(c)))
    assert terms
    out = terms[0]
    for t in terms[1:]:
        out = '(%s ⊕ %s)' % (out, t)
    return out


def vec2_lit(w):
    return 'vec₂ %s %s' % tuple(trit(x) for x in w)


SUB = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')


def sub(n):
    return str(n).translate(SUB)


def lt(a, b):
    """a < b 的证明: suc a ≤ b"""
    assert a < b
    t = 'z≤n'
    for _ in range(a + 1):
        t = '(s≤s %s)' % t
    return t


O_ = []
E = O_.append
E(r'''{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves2GF3
-- M48: 证书轨道 11 上的张量至少 10 项 —— 一棵深度 7 的回溯树（2026-11-29 登记）。
--
-- 数学背景
--   轨道 11 是工程证书里 7 条约束的零空间 V₁₁ = span{B₁₁ 0, B₁₁ 1}（2 维）, 证书的界是 10, 证明是 backtracking:
--   4 片叶子 —— 路径 (0,0,0,0,0,0,0)（mask 全选, 7 + 3 ≥ 10）与 (1,) (2,) (3,)（各 1 + 9 ≥ 10）。
--   · 证书的「极小约束」候选 m₀ … m₃ 本身不在 V 里, 它们是陪集的代表; 对 V 起作用的是限制到 V 上的泛函
--     ω₁₁ i k = ⟨B₁₁ k, m_i⟩ = (%s)。
--   · 候选 i 的超平面是 V 里的一条直线 h_i = %s, 直线上的张量是 x ⊗ SL(M_i), M_i = %s。
--     i = 0: M₀ = E₂₂ 的秩是 1, 张量至少 3 项（hyp₇; 证书叶子 = 轨道 1, flatten 3; 「恰为 3 项」[直觉·未验证: M39 里 E₀₀ 的 3 项切片分解可以搬过来, 本件没有做]）;
--     i = 1, 2, 3: M_i 可逆, 张量至少 9 项（hyp₁ hyp₂ hyp₃; 证书叶子 = 轨道 3, flatten 9）。
--     直线 = (约束行 ∪ {m_i}) 的零空间, 与证书的叶子逐条相同（oracle 辛(4) 重放 .btp 轨迹核对）。
--   · 树: 根上 4 个孩子。孩子 0 是内部节点, 它唯一的孩子还是 0, 一路七层到叶子: 这就是「同一条约束重复七次」。
--     可靠性（M47 ★ sound / ★ zero-sound）: 反设分解少于 10 项, 每步取类最大的项; 若某项的第一因子非零, 它的类给出孩子;
--     沿孩子的超平面限制、丢掉这一项; 若一步之后同类项全为零, 后面每步丢一个零项, 而零项分解走不到深度 7 的叶子
--     （叶子上的张量至少 3 项）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 B₁₁、T₁₁、ω₁₁、vec₂、vec-ext₂、all-zero₂、tab-eq₂、cov₁₁（每个非零向量都与某条候选成比例）;
--   · §2 候选 1、2、3: Sᵢ、THᵢ、Hmᵢ、readᵢ、selᵢ、C₀ᵢ / Cmᵢ、certᵢ（C·M = I, 内核归约核对）、module FRᵢ、hypᵢ（直线至少 9 项）;
--   · §3 候选 0 的链: S₀、I₁、A₁ … A₇、TL、tl-eq、rows₇、inj₇、hyp₇（直线 ⟨B₁₁ 1⟩ 至少 3 项）;
--   · §4 tree₁₁（4 片叶子的树, 每条边的正交性由内核归约核对）与 ★★ V₁₁-bound: T₁₁ 至少 10 项。
--
-- 诚实边界
--   · 只是一片叶子: v1 证书 339 条 backtracking 里 mask 全等于路径的有 52 条（32 条深度 1 由 M45 的 bt₁ 覆盖, 本件是深度 ≥ 2 的 20 条里的 1 条）。
--   · 10 是下界, 不是 T₁₁ 的真实秩 [直觉·未验证]; 不改进全空间的内核下界（仍是 11, M37）。
--   · 证书里这棵树的形状（哪些孩子是叶子、深度 7）取自 .btp 轨迹的重放, 不是从约束推出来的。
--
-- 复用（先查后写）: bt-sound(TensorRankTreeGF3, M47) / ix·rank-ix·pick₃·FlattenRows·rows-bound-y(TensorRankLeafGF3, M45) /
--   TB·par(Matrix3SubspaceGF3, M38) / RankLE(TensorRankIndexGF3, M22) / δc·sumFin-δ(GF3Dim) / sumFin·sumFin-cong(GF3LaplacianN) /
--   toℕ(Data.Fin) / Data.Nat.Base.suc / ⊗-comm(Base.Trit) / Mat₃(Matrix3DetGF3) / Pos·Out(TensorRankGF3) / vec₃(TensorRankLadermanPiecesGF3) / ≤-refl(stdlib Data.Nat.Properties)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves2GF3 where

open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s)
open import Data.Nat.Base
open import Data.Fin using (toℕ)
open import Data.Nat.Properties using (≤-refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊗-comm)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankTreeGF3

--------------------------------------------------------------------------------
-- §1 轨道 11: V₁₁ 的基、候选泛函、覆盖表
--------------------------------------------------------------------------------

-- V₁₁ = 7 条约束的零空间
B₁₁ : Fin 2 → Mat₃
''' % (', '.join(str(tuple(w)) for w in W), ', '.join(str(tuple(h)) for h in H),
     ', '.join(str(tuple(tuple(r) for r in M)) for M in MAT)))
for k in range(2):
    E('B₁₁ %s i j = %s' % (fin(k), mat_lit(B[k])))
E('')
E('T₁₁ : Fin 2 → Pos 3 → Out 3 → Trit')
E('T₁₁ = ix B₁₁')
E('')
E('-- 两点查表小引理（M45 的三点版本的二维版）')
E('vec₂ : Trit → Trit → Fin 2 → Trit')
E('vec₂ x₀ x₁ fzero = x₀')
E('vec₂ x₀ x₁ (fsuc fzero) = x₁')
E('')
E('vec-ext₂ : ∀ (a : Fin 2 → Trit) (a₀ a₁ : Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ → ∀ (k : Fin 2) → (a k) ≡ (vec₂ a₀ a₁ k)')
E('vec-ext₂ a a₀ a₁ e₀ e₁ fzero = e₀')
E('vec-ext₂ a a₀ a₁ e₀ e₁ (fsuc fzero) = e₁')
E('')
E('all-zero₂ : ∀ (a : Fin 2 → Trit) → (a fzero) ≡ T₀ → (a (fsuc fzero)) ≡ T₀ → ∀ (k : Fin 2) → (a k) ≡ T₀')
E('all-zero₂ a e₀ e₁ fzero = e₀')
E('all-zero₂ a e₀ e₁ (fsuc fzero) = e₁')
E('')
E('tab-eq₂ : ∀ (a₀ a₁ μ : Trit) (w : Fin 2 → Trit) → (a₀ ≡ (μ ⊗ (w fzero))) → (a₁ ≡ (μ ⊗ (w (fsuc fzero)))) →')
E('  ∀ (k : Fin 2) → (vec₂ a₀ a₁ k) ≡ (μ ⊗ (w k))')
E('tab-eq₂ a₀ a₁ μ w e₀ e₁ fzero = e₀')
E('tab-eq₂ a₀ a₁ μ w e₀ e₁ (fsuc fzero) = e₁')
E('')
E('-- 候选限制到 V₁₁ 上的泛函（证书候选的次序）')
E('ω₁₁ : Fin 4 → Fin 2 → Trit')
for i in range(4):
    E('ω₁₁ %s = %s' % (fin(i), vec2_lit(W[i])))
E('')
E('-- 覆盖表: 8 个非零向量各自与哪条候选成比例')
E('go₁₁ : (a₀ a₁ : Trit) → ∀ (a : Fin 2 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →')
E('  Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₁ i k))))')
E('go₁₁ T₀ T₀ a e₀ e₁ (k , hk) = ⊥-elim (hk (all-zero₂ a e₀ e₁ k))')
for a in itertools.product(range(3), repeat=2):
    if not any(a):
        continue
    i, mu = COV[a]
    E('go₁₁ %s %s a e₀ e₁ _ = (%s , %s , λ k → trans (vec-ext₂ a %s %s e₀ e₁ k) (tab-eq₂ %s %s %s (ω₁₁ %s) refl refl k))' % (
        trit(a[0]), trit(a[1]), fin(i), trit(mu), trit(a[0]), trit(a[1]), trit(a[0]), trit(a[1]), trit(mu), fin(i)))
E('')
E('cov₁₁ : ∀ (a : Fin 2 → Trit) → Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₁ i k))))')
E('cov₁₁ a (k , hk) = go₁₁ (a fzero) (a (fsuc fzero)) a refl refl (k , hk)')
E('')
E('--------------------------------------------------------------------------------')
E('-- §2 候选 1、2、3: 直线上的张量至少 9 项（展平证书）')
E('--------------------------------------------------------------------------------')
E('')
E('x₀ : Fin 1')
E('x₀ = fzero')
E('y₀ y₁ y₂ : Fin 3')
E('y₀ = fzero')
E('y₁ = fsuc fzero')
E('y₂ = fsuc (fsuc fzero)')
E('')
for i in (1, 2, 3):
    n = sub(i)
    E('-- 候选 %d: 直线 h = %s（M45 的 FlattenRows, e = 1）' % (i, tuple(H[i])))
    E('S%s : Fin 1 → Fin 2 → Trit' % n)
    E('S%s fzero %s = %s' % (n, 'fzero', trit(H[i][0])))
    E('S%s fzero (fsuc fzero) = %s' % (n, trit(H[i][1])))
    E('')
    E('TH%s : Fin 1 → Pos 3 → Out 3 → Trit' % n)
    E('TH%s x y z = sumFin (λ k → sumFin (λ c → (S%s x c) ⊗ (δc c k)) ⊗ (T₁₁ k y z))' % (n, n))
    E('')
    E('Hm%s : Fin 1 → Fin 3 → Fin 3 → Trit' % n)
    E("Hm%s x k' a = par B₁₁ (S%s x) k' a" % (n, n))
    E('')
    E('-- 读法（闭项, 由内核归约核对）')
    E("read%s : ∀ (x : Fin 1) (a b k' k : Fin 3) → (TH%s x (a , b) (k' , k)) ≡ ((δc b k) ⊗ (Hm%s x k' a))" % (n, n, n))
    for a in range(3):
        for b in range(3):
            for kp in range(3):
                for k in range(3):
                    E("read%s fzero %s %s %s %s = refl" % (n, fin(a), fin(b), fin(kp), fin(k)))
    E('')
    E('sel%s : Fin 3 → Fin 3 → Fin 1 × Fin 3' % n)
    E('sel%s k₀ = pick₃ (x₀ , y₀) (x₀ , y₁) (x₀ , y₂)' % n)
    E('')
    E('-- 逆矩阵的行')
    E('C₀%s : Fin 3 → Fin 3 → Trit' % n)
    for q in range(3):
        E('C₀%s %s = %s' % (n, fin(q), 'vec₃ %s %s %s' % tuple(trit(v) for v in INV[i][q])))
    E('')
    E('Cm%s : Fin 3 → Fin 3 → Fin 3 → Trit' % n)
    E('Cm%s k₀ = C₀%s' % (n, n))
    E('')
    E('-- 证书: C·M = I（闭项, 由内核归约核对）')
    E("cert%s : ∀ (k₀ q a' : Fin 3) →" % n)
    E("  sumFin (λ r → (Cm%s k₀ q r) ⊗ (Hm%s (proj₁ (sel%s k₀ r)) (proj₂ (sel%s k₀ r)) a')) ≡ (δc q a')" % (n, n, n, n))
    for k0 in range(3):
        for q in range(3):
            for a2 in range(3):
                E("cert%s %s %s %s = refl" % (n, fin(k0), fin(q), fin(a2)))
    E('')
    E('module FR%s = FlattenRows 1 TH%s Hm%s read%s sel%s Cm%s cert%s' % (n, n, n, n, n, n, n))
    E('')
    E('hyp%s : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) TH%s r → 9 ≤ r' % (n, n))
    E('hyp%s = FR%s.bound' % (n, n))
    E('')
E('--------------------------------------------------------------------------------')
E('-- §3 候选 0: 直线 ⟨B₁₁ 1⟩ 上的张量至少 3 项')
E('--------------------------------------------------------------------------------')
E('')
E('-- 一步限制矩阵: 候选 0 的直线 h = %s; 之后每层都是同一条直线, 限制矩阵是 1×1 的单位矩阵' % (tuple(H[0]),))
E('S₀ : Fin 1 → Fin 2 → Trit')
E('S₀ fzero %s = %s' % ('fzero', trit(H[0][0])))
E('S₀ fzero (fsuc fzero) = %s' % trit(H[0][1]))
E('')
E('I₁ : Fin 1 → Fin 1 → Trit')
E('I₁ fzero fzero = T₁')
E('')
E('-- 上界是 1 时, 下标 fsuc i″ 不可能: 奇迹模式在这里不可靠（--cubical 下覆盖检查不往下展开）, 写成函数')
E('no-s≤0 : ∀ m → Data.Nat.Base.suc m ≤ zero → ⊥')
E('no-s≤0 m ()')
E('')
E('no-lt₁ : ∀ (i″ : Fin 3) → (toℕ (fsuc i″)) < 1 → ⊥')
E('no-lt₁ i″ (s≤s h) = no-s≤0 _ h')
E('')
E('-- 各层节点的基（原坐标 = V₁₁ 的基的坐标）')
for q in range(1, 8):
    E('A%s : Fin 1 → Fin 2 → Trit' % sub(q))
    if q == 1:
        E('A%s c′ k = sumFin (λ c → (S₀ c′ c) ⊗ (δc c k))' % sub(q))
    else:
        E('A%s c′ k = sumFin (λ c → (I₁ c′ c) ⊗ (A%s c k))' % (sub(q), sub(q - 1)))
    E('')
E('-- 深度 7 的叶子上的张量')
E('TL : Fin 1 → Pos 3 → Out 3 → Trit')
E('TL c y z = sumFin (λ k → (A₇ c k) ⊗ (T₁₁ k y z))')
E('')
E("-- 沿第二变元取第 2 行的三条: 值是 [j = j′]（闭项, 由内核归约核对）")
E('tl-eq : ∀ (j j′ : Fin 3) → (TL x₀ (fsuc (fsuc fzero) , j) (fsuc (fsuc fzero) , j′)) ≡ (δc j′ j)')
for j in range(3):
    for jp in range(3):
        E('tl-eq %s %s = refl' % (fin(j), fin(jp)))
E('')
E('rows₇ : Fin 3 → Pos 3')
E('rows₇ j = (fsuc (fsuc fzero) , j)')
E('')
E('-- 取第 0 个点与第 j′ 列: 三个值是 [j = j′], 和就是 κ j′')
E('sum-eq : ∀ (κ : Fin 3 → Trit) (j′ : Fin 3) →')
E('  sumFin (λ j → (κ j) ⊗ (TL x₀ (rows₇ j) (fsuc (fsuc fzero) , j′))) ≡ (κ j′)')
E('sum-eq κ j′ =')
E('  trans (sumFin-cong (λ j → trans (cong (λ q → (κ j) ⊗ q) (tl-eq j j′)) (⊗-comm (κ j) (δc j′ j))))')
E('        (sumFin-δ (λ j → κ j) j′)')
E('')
E('inj₇ : ∀ (κ : Fin 3 → Trit) → (∀ (x : Fin 1) (z : Out 3) → sumFin (λ j → (κ j) ⊗ (TL x (rows₇ j) z)) ≡ T₀) →')
E('  ∀ j′ → (κ j′) ≡ T₀')
E('inj₇ κ h j′ = trans (sym (sum-eq κ j′)) (h x₀ (fsuc (fsuc fzero) , j′))')
E('')
E('hyp₇ : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) TL r → 3 ≤ r')
E('hyp₇ ρ = rows-bound-y TL ρ rows₇ inj₇')
E('')
E('--------------------------------------------------------------------------------')
E('-- §4 树与主定理')
E('--------------------------------------------------------------------------------')
E('')
BT = 'BT 4 10 2 ω₁₁ (Pos 3) (Out 3) T₁₁'
E('-- 叶子（深度 7）')
E('nd₇ : %s 7 1 A₇ 1' % BT)
E('nd₇ = leaf 3 (%s) hyp₇ ≤-refl' % lt(7, 10))
for q in range(6, 0, -1):
    E('')
    E('-- 内部节点（深度 %d）: 唯一的孩子还是候选 0' % q)
    E('nd%s : %s %s 1 A%s 1' % (sub(q), BT, q, sub(q)))
    E('nd%s = node (%s) (λ { fzero _ → 1 , I₁ , (λ { fzero → refl }) , nd%s ; (fsuc i″) h → ⊥-elim (no-lt₁ i″ h) })' % (sub(q), lt(q + 1, 10), sub(q + 1)))
E('')
E('-- 根: 4 个孩子。孩子 0 是内部节点, 其余三个是叶子')
E('tree₁₁ : %s zero 2 (λ c k → δc c k) 4' % BT)
E('tree₁₁ =')
E('  node (%s)' % lt(1, 10))
E('    (λ { fzero _ → 1 , S₀ , (λ { fzero → refl }) , nd₁' % ())
for i in (1, 2, 3):
    E('     ; %s _ → 1 , S%s , (λ { fzero → refl }) , leaf 9 (%s) hyp%s ≤-refl' % (fin(i), sub(i), lt(1, 10), sub(i)))
E('     })')
E('')
E('-- ★★ 轨道 11 上的张量至少 10 项')
E('V₁₁-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₁) r → 10 ≤ r')
E('V₁₁-bound r ρ = bt-sound ω₁₁ (Pos 3) (Out 3) T₁₁ fzero cov₁₁ tree₁₁ r (rank-ix B₁₁ ρ)')
E('')
text = '\n'.join(O_)
if os.path.exists(OUT):
    old = open(OUT, encoding='utf-8').read()
    assert old != text or True
open(OUT, 'w', encoding='utf-8').write(text)
assert open(OUT, encoding='utf-8').read() == text
print('M48 → %d 行, %d 字节' % (text.count('\n'), len(text.encode('utf-8'))))
print('ω', W, 'h', H)
