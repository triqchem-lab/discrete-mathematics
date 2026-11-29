#!/usr/bin/env python3
# 生成 M46（证书叶子的实例: degenerate 轨道 19 / 22, 一级回溯轨道 28 / 63）。
# 用法: gen_m46.py <仓库根> <输出路径>。数据从证书与 GF(3) 线代算出; 表的正确性由内核的 refl 子句核对。
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = sys.argv[1]
OUT = sys.argv[2]
sys.path.insert(0, os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, 'engineering'))
import lin3                                     # noqa: E402
import wang_cert_check as base                  # noqa: E402
import wang_cert_check_fq as F                  # noqa: E402

F.P = 3
CERT = os.path.join(ROOT, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt')
cert = base.parse_certificate(CERT)
ORBITS = cert['orbits']
for o in ORBITS:
    o['rows9'] = [tuple(F.digit(v, k) for k in range(9)) for v in F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9)]
    o['bound'] = o['rank_lower_bound'] or 0


def fin(k):
    """Fin 上指标的构造子写法"""
    return 'fzero' if k == 0 else '(fsuc ' * k + 'fzero' + ')' * k


def finpat(k):
    return 'fzero' if k == 0 else fin(k)


def trit(v):
    return ('T₀', 'T₁', 'T₂')[v]


def mat_lit(digits):
    """9 位矩阵 → λ i j → Σ (v ⊗ (δc i r ⊗ δc j c))"""
    terms = []
    for r in range(3):
        for c in range(3):
            v = digits[3 * r + c]
            if v:
                terms.append('(%s ⊗ ((δc i %s) ⊗ (δc j %s)))' % (trit(v), fin(r), fin(c)))
    assert terms, digits
    out = terms[0]
    for t in terms[1:]:
        out = '(%s ⊕ %s)' % (out, t)
    return out


def vec_lit(w):
    return 'vec₃ %s %s %s' % tuple(trit(x) for x in w)


# ---------------------------------------------------------------- degenerate 实例
B5 = [(0, 0, 0, 0, 0, 1, 0, 2, 0), (0, 0, 0, 0, 0, 0, 0, 0, 1)]   # M41 的 B₅: E₁₂ + 2·E₂₁, E₂₂


def coords_in_basis(B, target):
    """解 Σ cₘ·B[m] = target（F₃³ 上的 3×9 方程, 直接枚举 27 个系数向量）"""
    sol = [c for c in itertools.product(range(3), repeat=len(B))
           if tuple(sum(c[m] * B[m][j] for m in range(len(B))) % 3 for j in range(9)) == target]
    assert len(sol) == 1, sol
    return sol[0]


def degen_section(idx, nm):
    o = ORBITS[idx]
    B = lin3.nullspace(o['rows9'], 9)
    assert o['kind'] == 'degenerate' and len(B) == 3, (idx, o['kind'], len(B))
    ext = o['rows9'] + [tuple((o['extra_constraint'] // 3 ** k) % 3 for k in range(9))]
    assert lin3.rank(ext, 9) == 7, lin3.rank(ext, 9)
    # V₅ 落在这个超平面里: B₅ 的两个生成元都是 ext 的零空间里的向量
    for b5 in B5:
        assert all(sum(r[k] * b5[k] for k in range(9)) % 3 == 0 for r in ext), (idx, b5)
    s_rows = [coords_in_basis(B, b5) for b5 in B5]
    rows_out = []
    rows_out.append('-- 轨道 %d（degenerate, 界 %d）: V = span{%s}（%d 条约束的零空间）, 证书的超平面包含 V₅ = span{B₅ 0, B₅ 1}。' % (
        idx, o['bound'], ', '.join(''.join(map(str, b)) for b in B), len(o['rows9'])))
    rows_out.append('--   证书里这一条由群作用的见证指到轨道 5; 这里直接把 V₅ 的基写在 V 的基上, 不需要搬运。')
    rows_out.append('B%s : Fin 3 → Mat₃' % nm)
    for k in range(3):
        rows_out.append('B%s %s i j = %s' % (nm, finpat(k), mat_lit(B[k])))
    rows_out.append('')
    rows_out.append('-- V₅ 的基在 V 的基上的坐标: B₅ k = Σₘ (s%s k m)·B%s m' % (nm, nm))
    rows_out.append('s%s : Fin 2 → Fin 3 → Trit' % nm)
    for k in range(2):
        rows_out.append('s%s %s = %s' % (nm, finpat(k), vec_lit(s_rows[k])))
    rows_out.append('')
    rows_out.append('-- 逐点读法（闭项, 由内核归约核对）')
    rows_out.append('eq%s : ∀ k i j → (par B%s (s%s k)) i j ≡ (B₅ k) i j' % (nm, nm, nm))
    for k in range(2):
        for i in range(3):
            for j in range(3):
                rows_out.append('eq%s %s %s %s = refl' % (nm, finpat(k), finpat(i), finpat(j)))
    rows_out.append('')
    rows_out.append('-- ★ 轨道 %d 上的张量至少 %d 项: 限制到 V₅（★ degen）, 用 M41 的 ★★ V₅-bound' % (idx, o['bound']))
    rows_out.append('V%s-bound′ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r' % (nm, nm, o['bound']))
    rows_out.append('V%s-bound′ r ρ = V₅-bound r (degen B%s B₅ s%s eq%s ρ)' % (nm, nm, nm, nm))
    rows_out.append('')
    return '\n'.join(rows_out), dict(B=B, s=s_rows)


# ---------------------------------------------------------------- 一级回溯实例
def bt_section(idx, nm):
    o = ORBITS[idx]
    B = lin3.nullspace(o['rows9'], 9)
    assert o['kind'] == 'backtracking' and len(B) == 3, (idx, o['kind'], len(B))
    H = lin3.hyperplanes(B)
    assert len(H) == 13
    # 每个超平面的基在 V 的基上的坐标
    A = []
    for w, hb in H:
        cs = lin3.nullspace([list(w)], 3)
        assert len(cs) == 2
        # 核对: 坐标映回去正是 hb
        for c, m in zip(cs, hb):
            assert tuple(sum(c[k] * B[k][j] for k in range(3)) % 3 for j in range(9)) == m
        A.append(cs)
    # 正交
    for (w, _), cs in zip(H, A):
        for c in cs:
            assert sum(c[k] * w[k] for k in range(3)) % 3 == 0
    # 证书: 对每个超平面, 选 3 行 (x, k′) 使 3×3 可逆, C = 逆
    def hval(i, x, kp, a):
        return sum(A[i][x][m] * B[m][3 * kp + a] for m in range(3)) % 3
    sel_rows, Cs, stacked_ranks = [], [], []
    for i in range(13):
        rows = [(x, kp) for x in range(2) for kp in range(3)]
        found = None
        rk = lin3.rank([[hval(i, x, kp, a) for a in range(3)] for (x, kp) in rows], 3)
        stacked_ranks.append(rk)
        for combo in itertools.combinations(range(6), 3):
            R = [[hval(i, *rows[t], a) for a in range(3)] for t in combo]
            Ci = lin3.inv3(R)
            if Ci is not None:
                found = (combo, Ci)
                break
        assert found is not None, (idx, i)
        combo, Ci = found
        sel_rows.append([rows[t] for t in combo])
        Cs.append(Ci)
        # 数值核对: C·R = I
        R = [[hval(i, *rows[t], a) for a in range(3)] for t in combo]
        assert lin3.mul3(Ci, R) == [[1 if a == b else 0 for b in range(3)] for a in range(3)]
    # 覆盖表: 非零向量 ∝ 哪条候选
    covtab = {}
    for a in itertools.product(range(3), repeat=3):
        if not any(a):
            continue
        w = lin3.canonical(a)
        i = [k for k, (ww, _) in enumerate(H) if ww == w]
        assert len(i) == 1, (a, w)
        fz = next(k for k in range(3) if a[k])
        covtab[a] = (i[0], a[fz])
    # 非零点
    # 非零点: T k₀ (a, b) (k′, k) = [b = k]·B[k₀](k′, a); 取 k₀ = 0, b = k = 0
    r, c = next((r, c) for r in range(3) for c in range(3) if B[0][3 * r + c])
    assert (1 if 0 == 0 else 0) * B[0][3 * r + c] % 3 != 0
    L = []
    L.append('-- 轨道 %d（backtracking, 深度 1 的树, 界 %d）: V = span{%s}（%d 条约束的零空间, 3 维）。' % (
        idx, o['bound'], ', '.join(''.join(map(str, b)) for b in B), len(o['rows9'])))
    L.append('--   证书里是 13 个叶子: 每个超平面（2 维）上的界都是 9（flatten）, 1 + 9 ≥ 10。')
    L.append('B%s : Fin 3 → Mat₃' % nm)
    for k in range(3):
        L.append('B%s %s i j = %s' % (nm, finpat(k), mat_lit(B[k])))
    L.append('')
    L.append('T%s : Fin 3 → Pos 3 → Out 3 → Trit' % nm)
    L.append('T%s = ix B%s' % (nm, nm))
    L.append('')
    L.append('-- 13 个候选超平面的坐标泛函（规范代表, 按字典序）')
    L.append('ω%s : Fin 13 → Fin 3 → Trit' % nm)
    for i, (w, _) in enumerate(H):
        L.append('ω%s %s = %s' % (nm, finpat(i), vec_lit(w)))
    L.append('')
    L.append('-- 每个超平面的基在 V 的基上的坐标（2 行）')
    L.append('A%s : Fin 13 → Fin 2 → Fin 3 → Trit' % nm)
    for i in range(13):
        for x in range(2):
            L.append('A%s %s %s = %s' % (nm, finpat(i), finpat(x), vec_lit(A[i][x])))
    L.append('')
    L.append('-- 基与泛函正交（闭项）')
    L.append('orth%s : ∀ (i : Fin 13) (j : Fin 2) → sumFin (λ k → (A%s i j k) ⊗ (ω%s i k)) ≡ T₀' % (nm, nm, nm))
    for i in range(13):
        for j in range(2):
            L.append('orth%s %s %s = refl' % (nm, finpat(i), finpat(j)))
    L.append('')
    L.append('-- 展平 9 的证书: 对每个超平面选 3 行 (x, k′) 与 3×3 矩阵 C, C·(选中的 3 行) = I')
    L.append('-- Fin 2 的两个元素（写明类型, 免得字面量被推成 Fin 1）')
    L.append('x₀%s x₁%s : Fin 2' % (nm, nm))
    L.append('x₀%s = fzero' % nm)
    L.append('x₁%s = fsuc fzero' % nm)
    L.append('y₀%s y₁%s y₂%s : Fin 3' % (nm, nm, nm))
    L.append('y₀%s = fzero' % nm)
    L.append('y₁%s = fsuc fzero' % nm)
    L.append('y₂%s = fsuc (fsuc fzero)' % nm)
    L.append('')
    L.append('sel₀%s : Fin 13 → Fin 3 → Fin 2 × Fin 3' % nm)
    for i in range(13):
        L.append('sel₀%s %s = pick₃ %s' % (nm, finpat(i), ' '.join('(%s%s , %s%s)' % (('x₀', 'x₁')[x], nm, ('y₀', 'y₁', 'y₂')[kp], nm) for (x, kp) in sel_rows[i])))
    L.append('')
    L.append('sel%s : Fin 13 → Fin 3 → Fin 3 → Fin 2 × Fin 3' % nm)
    for i in range(13):
        L.append('sel%s %s k₀ = sel₀%s %s' % (nm, finpat(i), nm, finpat(i)))
    L.append('')
    L.append('C₀%s : Fin 13 → Fin 3 → Fin 3 → Trit' % nm)
    for i in range(13):
        for q in range(3):
            L.append('C₀%s %s %s = %s' % (nm, finpat(i), finpat(q), vec_lit(Cs[i][q])))
    L.append('')
    L.append('Cm%s : Fin 13 → Fin 3 → Fin 3 → Fin 3 → Trit' % nm)
    for i in range(13):
        L.append('Cm%s %s k₀ = C₀%s %s' % (nm, finpat(i), nm, finpat(i)))
    L.append('')
    L.append('TH%s : Fin 13 → Fin 2 → Pos 3 → Out 3 → Trit' % nm)
    L.append('TH%s i x y z = sumFin (λ m → (A%s i x m) ⊗ (T%s m y z))' % (nm, nm, nm))
    L.append('')
    L.append('Hm%s : Fin 13 → Fin 2 → Fin 3 → Fin 3 → Trit' % nm)
    L.append('Hm%s i x k\' a = par B%s (A%s i x) k\' a' % (nm, nm, nm))
    L.append('')
    L.append('-- 读法（M45 的 ★ TB-ix + M36 的 SL-eval）')
    L.append('read%s : ∀ (i : Fin 13) (x : Fin 2) (a b k\' k : Fin 3) → (TH%s i x (a , b) (k\' , k)) ≡ ((δc b k) ⊗ (Hm%s i x k\' a))' % (nm, nm, nm))
    L.append('read%s i x a b k\' k =' % nm)
    L.append('  trans (sym (TB-ix B%s (A%s i x) (a , b) (k\' , k)))' % (nm, nm))
    L.append('        (trans (SL-eval (par B%s (A%s i x)) a b k\' k) (⊗-comm (Hm%s i x k\' a) (δc b k)))' % (nm, nm, nm))
    L.append('')
    L.append('-- 证书: C·(选中的 3 行) = I（闭项, 由内核归约核对）')
    L.append('cert%s : ∀ (i : Fin 13) (k₀ q a\' : Fin 3) →' % nm)
    L.append('  sumFin (λ r → (Cm%s i k₀ q r) ⊗ (Hm%s i (proj₁ (sel%s i k₀ r)) (proj₂ (sel%s i k₀ r)) a\')) ≡ (δc q a\')' % (nm, nm, nm, nm))
    for i in range(13):
        for k0 in range(3):
            for q in range(3):
                for a2 in range(3):
                    L.append('cert%s %s %s %s %s = refl' % (nm, finpat(i), finpat(k0), finpat(q), finpat(a2)))
    L.append('')
    L.append('module FR%s (i : Fin 13) = FlattenRows 2 (TH%s i) (Hm%s i) (read%s i) (sel%s i) (Cm%s i) (cert%s i)' % (nm, nm, nm, nm, nm, nm, nm))
    L.append('')
    L.append('-- 每个超平面上的张量至少 9 项')
    L.append('hyp%s : ∀ (i : Fin 13) {r} → RankLE (Fin 2) (Pos 3) (Out 3) (TH%s i) r → 9 ≤ r' % (nm, nm))
    L.append('hyp%s i = FR%s.bound i' % (nm, nm))
    L.append('')
    L.append('-- 覆盖表: 每个非零向量 a 都与某条候选 ω i 成比例（a 与它的第一个非零分量之比就是 μ）')
    L.append('go%s : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →' % nm)
    L.append('  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →')
    L.append('  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω%s i k))))' % nm)
    L.append('go%s T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))' % nm)
    for a in itertools.product(range(3), repeat=3):
        if not any(a):
            continue
        i, mu = covtab[a]
        L.append('go%s %s %s %s a e₀ e₁ e₂ _ = (%s , %s , λ k → trans (vec-ext a %s %s %s e₀ e₁ e₂ k) (tab-eq %s %s %s %s (ω%s %s) refl refl refl k))' % (
            nm, trit(a[0]), trit(a[1]), trit(a[2]), finpat(i), trit(mu),
            trit(a[0]), trit(a[1]), trit(a[2]), trit(a[0]), trit(a[1]), trit(a[2]), trit(mu), nm, finpat(i)))
    L.append('')
    L.append('cov%s : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω%s i k))))' % (nm, nm))
    L.append('cov%s a (k , hk) = go%s (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)' % (nm, nm))
    L.append('')
    L.append('-- ★ 轨道 %d 上的张量至少 %d 项: 一级回溯（★ bt₁）, 每个超平面至少 9 项' % (idx, o['bound']))
    L.append('V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r' % (nm, nm, o['bound']))
    L.append('V%s-bound r ρ =' % nm)
    L.append('  bt₁ T%s ω%s A%s 9 orth%s hyp%s cov%s fzero (%s , fzero) (%s , fzero) (λ ()) r (rank-ix B%s ρ)' % (
        nm, nm, nm, nm, nm, nm, finpat(c), finpat(r), nm))
    L.append('')
    return '\n'.join(L), dict(B=B, stacked=stacked_ranks, sel=sel_rows)


s19, d19 = degen_section(19, '₁₉')
s22, d22 = degen_section(22, '₂₂')
s28, d28 = bt_section(28, '₂₈')
s63, d63 = bt_section(63, '₆₃')

HEADER = r'''{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3GF3
-- M46: Wang 框架证书里 degenerate 与 backtracking（深度 1）两类叶子的前四个实例（2026-11-29 登记）。
--
-- 数学背景
--   工程证书（engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt, 736 个轨道）的条目按技术分
--   flatten 15 / forced 2 / degenerate 380 / backtracking 339。本件把后两类里不级联的最小实例做进内核:
--   · degenerate（§1、§2）: 轨道 19、22 的超平面逐字等于 V₅, 所以「限制单调 + M41 的 V₅-bound」就是全部证明。
--     380 条 degenerate 条目全部是这种继承（目标界 = 本条界）, 其中 10 条指向 forced 轨道 5 / 20, 其余指向
--     backtracking 或 degenerate 轨道（要级联）。
--   · backtracking 深度 1（§3、§4）: 轨道 28、63 是 3 维子空间, 13 个超平面都是 2 维、展平界都是 9。
--     框架的树是 13 个叶子（每个候选一个）, 可靠性由 M45 的 ★ bt₁ 一次给出。
--     339 条 backtracking 条目里有 32 条是深度 1 的树, 包括最顶上的 17 ≥ 1 + 16、16 ≥ 1 + 15、15 ≥ 1 + 14。
--   展平界 9 的叶子用 M45 的 ★ module FlattenRows: 对每个超平面给 3 行 (x, k′) 与 C·R = I 的证书。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 B₁₉、s₁₉、eq₁₉、V₁₉-bound′（轨道 19 上的张量至少 9 项）;
--   · §2 B₂₂、s₂₂、eq₂₂、V₂₂-bound′（轨道 22 上的张量至少 9 项）;
--   · §3 轨道 28: B₂₈、T₂₈、ω₂₈、A₂₈、orth₂₈、sel₀₂₈ / sel₂₈、C₀₂₈ / Cm₂₈、TH₂₈、Hm₂₈、read₂₈、cert₂₈、
--     module FR₂₈、hyp₂₈、go₂₈、cov₂₈、★ V₂₈-bound（至少 10 项）;
--   · §4 轨道 63: 同上（★ V₆₃-bound）。
--
-- 诚实边界
--   · 只是四片叶子, 不是证书的内核化: degenerate 380 条做了 2 条, backtracking 339 条做了 2 条（都是深度 1）。
--   · 一般深度的回溯树（339 条里的 307 条）不在本件; 指向 backtracking / degenerate 轨道的 degenerate 条目要级联。
--   · 这些界都是下界, 不是受限制张量的真实秩; 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt₁·FlattenRows·degen·ix·TB-ix·rank-ix·pick₃·vec-ext·all-zero·tab-eq(TensorRankLeafGF3, M45) /
--   vec₃(TensorRankLadermanPiecesGF3) /
--   B₅·V₅-bound(TensorRankForced3GF3, M41) / TB·par(Matrix3SubspaceGF3, M38) / SL-eval(Matrix3HyperplaneGF3, M36) /
--   RankLE(TensorRankIndexGF3, M22) / δc(GF3Dim) / ⊗-comm(Base.Trit)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3GF3 where

open import Data.Nat using (ℕ; _≤_; suc)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊗-comm)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL-eval)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (B₅; V₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)

--------------------------------------------------------------------------------
-- §1 degenerate: 轨道 19
--------------------------------------------------------------------------------

'''

FOOT = ''
TEXT = HEADER + s19 + '--------------------------------------------------------------------------------\n-- §2 degenerate: 轨道 22\n--------------------------------------------------------------------------------\n\n' + s22 \
    + '--------------------------------------------------------------------------------\n-- §3 backtracking（深度 1）: 轨道 28\n--------------------------------------------------------------------------------\n\n' + s28 \
    + '--------------------------------------------------------------------------------\n-- §4 backtracking（深度 1）: 轨道 63\n--------------------------------------------------------------------------------\n\n' + s63
open(OUT, 'w', encoding='utf-8').write(TEXT)
d = 0
for n, l in enumerate(TEXT.split('\n'), 1):
    c = l.split('--')[0]
    d += c.count('(') - c.count(')')
    assert d >= 0, (n, l[:80])
assert d == 0
print('M46 → %d 行, %d 字节; s19: %s, s22: %s; 堆叠秩 28: %s, 63: %s' % (
    TEXT.count('\n') + 1, len(TEXT.encode('utf-8')), d19['s'], d22['s'], d28['stacked'], d63['stacked']))
