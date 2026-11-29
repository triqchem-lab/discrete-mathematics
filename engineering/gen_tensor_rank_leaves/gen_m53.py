#!/usr/bin/env python3
# 生成 M53: 证书里 d = 1 的 3 条直线（flatten 3 / 6 / 9）与 d = 2 的 7 个展平平面（flatten 6 / 9）, 建在 M50 / M52 上。
# 用法: gen_m53.py <仓库根> <输出路径>。行、列与右逆由 GF(3) 线代算出; 闭项由内核归约核对。
import itertools
import os
import sys

ROOT = sys.argv[1]
OUT = sys.argv[2]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))     # lin3.py 与本文件同目录
sys.path.insert(0, os.path.join(ROOT, 'engineering'))
import lin3                                     # noqa: E402
import wang_cert_check as base                  # noqa: E402
import wang_cert_check_fq as F                  # noqa: E402

F.P = 3
CERT = os.path.join(ROOT, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt')
ORBITS = base.parse_certificate(CERT)['orbits']
for o in ORBITS:
    o['r9'] = [tuple(F.digit(v, k) for k in range(9)) for v in F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9)]
    if o['rank_lower_bound'] is None:
        o['rank_lower_bound'] = 0
ENTRIES = [o for o in ORBITS if 9 - len(o['r9']) in (1, 2) and o['kind'] == 'flatten']
assert [(o['index'], o['rank_lower_bound']) for o in ENTRIES] == [
    (1, 3), (2, 6), (3, 9), (4, 6), (6, 6), (7, 9), (9, 9), (10, 9), (12, 9), (15, 9)], [(o['index'], o['rank_lower_bound']) for o in ENTRIES]

SUB = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')


def sub(n):
    return str(n).translate(SUB)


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


def rank(rowsl, n):
    return lin3.rank([tuple(r) for r in rowsl], n)


def inverse(G):
    """GF(3) 上方阵的逆（Gauss–Jordan）; 不可逆返回 None"""
    b = len(G)
    A = [list(G[j]) + [1 if i == j else 0 for i in range(b)] for j in range(b)]
    for c in range(b):
        p = next((i for i in range(c, b) if A[i][c]), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        s = 1 if A[c][c] == 1 else 2
        A[c] = [(x * s) % 3 for x in A[c]]
        for i in range(b):
            if i != c and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % 3 for x, y in zip(A[i], A[c])]
    return [row[b:] for row in A]


def flat_tensor(B):
    """y-展平 F[y][(x, k′, k)] = [b = k]·B[x](k′, a)"""
    d = len(B)
    Fm = {}
    for x in range(d):
        for a in range(3):
            for b in range(3):
                for kp in range(3):
                    for k in range(3):
                        Fm[(3 * a + b, (x, kp, k))] = (B[x][3 * kp + a] if b == k else 0)
    return Fm


def choose(B, bound):
    """选 b 行、b 列与右逆。b = 9 时行全取（按 (a, b) 的字典序）; 否则按字典序贪心取无关的行; 列按字典序贪心取使子矩阵满秩。"""
    d = len(B)
    Fm = flat_tensor(B)
    cols_all = [(x, kp, k) for x in range(d) for kp in range(3) for k in range(3)]
    rows = list(range(9))
    if bound < 9:
        rows, cur = [], []
        for y in range(9):
            if rank([[Fm[(yy, c)] for c in cols_all] for yy in cur + [y]], len(cols_all)) > len(cur):
                cur = cur + [y]
                rows.append(y)
        assert len(rows) >= bound, (rows, bound)
        # 只保留恰好 b 行: 上面的贪心已经给出秩 = len(rows) 行, 取前 b 行时秩 = b
        rows = rows[:bound]
        assert rank([[Fm[(y, c)] for c in cols_all] for y in rows], len(cols_all)) == bound
    cols, G = [], []
    for c in cols_all:
        Gt = [[Fm[(y, cc)] for cc in cols + [c]] for y in rows]
        if rank(Gt, len(cols) + 1) > len(cols):
            cols.append(c)
            G = Gt
        if len(cols) == bound:
            break
    assert len(cols) == bound, (len(cols), bound)
    C = inverse(G)
    assert C is not None
    assert [[sum(G[j][q] * C[q][jp] for q in range(bound)) % 3 for jp in range(bound)] for j in range(bound)] == [
        [1 if j == jp else 0 for jp in range(bound)] for j in range(bound)]
    return rows, cols, C


def main():
    O = []
    Em = O.append
    info = {}
    for o in ENTRIES:
        B = lin3.nullspace(o['r9'], 9)
        d = 9 - len(o['r9'])
        assert len(B) == d
        rks = [lin3.rank([[B[k][3 * r + c] for c in range(3)] for r in range(3)], 3) for k in range(d)]
        if d == 1:
            assert 3 * rks[0] == o['rank_lower_bound']
            info[o['index']] = (d, o['rank_lower_bound'], rks, None, None, None)
        else:
            rows, cols, C = choose(B, o['rank_lower_bound'])
            Fm = flat_tensor(B)
            cyc = []
            cs = list(itertools.product(range(3), repeat=d))
            def T(c, y, z):
                return sum(c[k] * (1 if y[1] == z[1] else 0) * B[k][3 * z[0] + y[0]] for k in range(d)) % 3
            Tt = [[[T(c, y, z) for z in itertools.product(range(3), repeat=2)] for y in itertools.product(range(3), repeat=2)] for c in cs]
            cyc = [rank([[Tt[i][j][k] for j in range(9) for k in range(9)] for i in range(3 ** d)], 81),
                   rank([[Tt[i][j][k] for i in range(3 ** d) for k in range(9)] for j in range(9)], 9 * 3 ** d),
                   rank([[Tt[i][j][k] for i in range(3 ** d) for j in range(9)] for k in range(9)], 9 * 3 ** d)]
            assert cyc[1] == o['rank_lower_bound'] and max(cyc) == o['rank_lower_bound'], (o['index'], cyc)
            info[o['index']] = (d, o['rank_lower_bound'], rks, rows, cols, C, cyc)
    Em(r'''{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3
-- M53: 证书里 d = 1 的 3 条直线与 d = 2 的 7 个展平平面进内核（2026-11-29 登记; 立项书 F-T8a 收口）。
--
-- 数学背景
--   证书的条目里 flatten 类共 15 条: d = 0 一条（零空间, 界 0）、d = 1 三条（直线, 界 3 / 6 / 9）、d = 2 七条（平面, 界 6 / 9）、
--   d = 3 四条（界 9）。本件做 d = 1、2 的十条。
--   · 直线: 张量是 x ↦ SL (M x), 至少 3·rk(M) 项（M50 的 ★ line-bound≡）; 基矩阵的秩是 %s。
--   · 平面: 证书的界就是循环展平秩, 而且沿第二变元 Y 的展平秩已经等于界（三个循环展平秩见各条的注释）,
--     所以用 M52 的 ★ module SubMatrix: 选 b 行 (a, b) 与 b 列 (x, k′, k), 给出 b×b 子矩阵的右逆 C。
--     界 9 的五条取 Y 的全部 9 行; 界 6 的两条（轨道 4、6, 基矩阵都是秩 1）取 6 行。
--   加上 M41（forced 平面, 轨道 5）与 M51（6 条回溯平面）, 证书里 1 ≤ d ≤ 2 的 17 条全部有了内核下界。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 三条直线: ★★ V₁-bound / V₂-bound / V₃-bound（至少 3 / 6 / 9 项）;
--   · §2 七个平面: 每条的 B、Hm、read、row、col、C、cert（内核归约核对）、module SM、★★ V-bound。
--
-- 诚实边界
--   · 都是下界, 不是真实秩; 不改进全空间的内核下界（仍是 11, M37）。
--   · 行、列、右逆由生成器从约束行算出（/tmp 下的 gen_m53.py）, 闭项的正确性由内核归约核对。
--
-- 复用（先查后写）: line-bound≡(TensorRankLineGF3, M50) / ★ module SubMatrix(TensorRankSubmatrixGF3, M52) /
--   ix·rank-ix(TensorRankLeafGF3, M45) / rank-cong(TensorRankAlgebraGF3, M23) / ⊗-comm(Base.Trit) /
--   SL-eval(Matrix3HyperplaneGF3, M36) / TB·par(Matrix3SubspaceGF3, M38) / Mat₃(Matrix3DetGF3) /
--   RankLE(TensorRankIndexGF3, M22) / δc·sumFin-δ(GF3Dim) / sumFin(GF3LaplacianN) /
--   Pos·Out(TensorRankGF3) / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 where

open import Data.Nat using (ℕ; _≤_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊗-comm)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL-eval)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankSubmatrixGF3
''' % (', '.join('轨道 %d: %d' % (i, info[i][2][0]) for i in (1, 2, 3)),))
    Em('')
    Em('--------------------------------------------------------------------------------')
    Em('-- §1 三条直线')
    Em('--------------------------------------------------------------------------------')
    Em('')
    for idx in (1, 2, 3):
        o = [q for q in ENTRIES if q['index'] == idx][0]
        B = lin3.nullspace(o['r9'], 9)
        n = sub(idx)
        Em('-- 轨道 %d: V = span{%s}（%d 条约束的零空间）, 基矩阵的秩 %d, 界 %d = 3·秩' % (idx, ''.join(map(str, B[0])), len(o['r9']), info[idx][2][0], o['rank_lower_bound']))
        Em('B%s : Fin 1 → Mat₃' % n)
        Em('B%s %s i j = %s' % (n, fin(0), mat_lit(B[0])))
        Em('')
        Em('-- ★★ 直线上的张量至少 %d 项' % o['rank_lower_bound'])
        Em('V%s-bound : ∀ r → RankLE (Fin 1 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r' % (n, n, o['rank_lower_bound']))
        Em('V%s-bound r ρ =' % n)
        Em('  line-bound≡ B%s (λ c k → δc c k) %d refl (rank-cong (λ c y z → sym (sumFin-δ (λ k → ix B%s k y z) c)) (rank-ix B%s ρ))' % (
            n, o['rank_lower_bound'], n, n))
        Em('')
    Em('--------------------------------------------------------------------------------')
    Em('-- §2 七个展平平面')
    Em('--------------------------------------------------------------------------------')
    for idx in (4, 6, 7, 9, 10, 12, 15):
        o = [q for q in ENTRIES if q['index'] == idx][0]
        B = lin3.nullspace(o['r9'], 9)
        n = sub(idx)
        d, bound, rks, rows, cols, Cc, cyc = info[idx]
        Em('-- 轨道 %d: V = span{%s}（%d 条约束的零空间）, 基矩阵的秩 %s, 界 %d' % (
            idx, ', '.join(''.join(map(str, b)) for b in B), len(o['r9']), rks, bound))
        Em('--   三个循环展平秩 (x|yz, y|xz, z|xy) = %s: 沿 y 的展平秩 %d = 界' % (cyc, bound))
        Em('B%s : Fin 2 → Mat₃' % n)
        for k in range(2):
            Em('B%s %s i j = %s' % (n, fin(k), mat_lit(B[k])))
        Em('')
        Em('Hm%s : Fin 2 → Fin 3 → Fin 3 → Trit' % n)
        Em('Hm%s x k′ a = B%s x k′ a' % (n, n))
        Em('')
        Em('read%s : ∀ (x : Fin 2) (a b k′ k : Fin 3) → (ix B%s x (a , b) (k′ , k)) ≡ ((δc b k) ⊗ (Hm%s x k′ a))' % (n, n, n))
        Em('read%s x a b k′ k = trans (SL-eval (B%s x) a b k′ k) (⊗-comm (Hm%s x k′ a) (δc b k))' % (n, n, n))
        Em('')
        Em('-- 选中的 %d 行 (a, b): %s' % (bound, ', '.join('(%d, %d)' % divmod(y, 3) for y in rows)))
        Em('row%s : Fin %d → Fin 3 × Fin 3' % (n, bound))
        for j, y in enumerate(rows):
            a, b = divmod(y, 3)
            Em('row%s %s = (%s , %s)' % (n, fin(j), fin(a), fin(b)))
        Em('')
        Em('-- 选中的 %d 列 (x, k′, k): %s' % (bound, ', '.join(str(c) for c in cols)))
        Em('col%s : Fin %d → Fin 2 × Fin 3 × Fin 3' % (n, bound))
        for q, (x, kp, k) in enumerate(cols):
            Em('col%s %s = (%s , %s , %s)' % (n, fin(q), fin(x), fin(kp), fin(k)))
        Em('')
        Em('-- 子矩阵 G j q = [b_j = k_q]·B[x_q](k′_q, a_j) 的右逆: G·C = I（闭项, 由内核归约核对）')
        Em('C%s : Fin %d → Fin %d → Trit' % (n, bound, bound))
        for q in range(bound):
            for jp in range(bound):
                Em('C%s %s %s = %s' % (n, fin(q), fin(jp), trit(Cc[q][jp])))
        Em('')
        Em('cert%s : ∀ (j j′ : Fin %d) →' % (n, bound))
        Em('  sumFin (λ q → ((δc (proj₂ (row%s j)) (proj₂ (proj₂ (col%s q)))) ⊗ (Hm%s (proj₁ (col%s q)) (proj₁ (proj₂ (col%s q))) (proj₁ (row%s j)))) ⊗ (C%s q j′)) ≡ (δc j′ j)' % (
            n, n, n, n, n, n, n))
        for j in range(bound):
            for jp in range(bound):
                Em('cert%s %s %s = refl' % (n, fin(j), fin(jp)))
        Em('')
        Em('module SM%s = SubMatrix 2 %d (ix B%s) Hm%s read%s row%s col%s C%s cert%s' % (n, bound, n, n, n, n, n, n, n))
        Em('')
        Em('-- ★★ 平面上的张量至少 %d 项' % bound)
        Em('V%s-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r' % (n, n, bound))
        Em('V%s-bound r ρ = SM%s.bound (rank-ix B%s ρ)' % (n, n, n))
        Em('')
    text = '\n'.join(O) + '\n'
    open(OUT, 'w', encoding='utf-8').write(text)
    assert open(OUT, encoding='utf-8').read() == text
    print('M53 → %d 行, %d 字节' % (text.count('\n'), len(text.encode('utf-8'))))
    for idx in (4, 6, 7, 9, 10, 12, 15):
        print('轨道 %d: 界 %d, 秩 %s, 循环展平 %s, 行 %s, 列 %s' % (idx, info[idx][1], info[idx][2], info[idx][6], info[idx][3], info[idx][4]))


if __name__ == '__main__':
    main()
