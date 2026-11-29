#!/usr/bin/env python3
# 生成 M57: 证书里 d = 3 的 4 条 flatten 条目（轨道 18 / 21 / 26 / 42, 界 9）, 建在 M52 的 SubMatrix 上（e = 3）。
# 用法: gen_m57.py <仓库根> <输出路径>。行、列、右逆由 GF(3) 线代算出（同 gen_m53 的贪心选法）; 闭项由内核归约核对。
import itertools
import os
import sys

ROOT = sys.argv[1]
OUT = sys.argv[2]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_m53 as G                      # noqa: E402  复用它的读证书与选行、选列、求逆

lin3, sub, fin, trit, mat_lit = G.lin3, G.sub, G.fin, G.trit, G.mat_lit
IDX = (18, 21, 26, 42)
ENTRIES = [o for o in G.ORBITS if 9 - len(o['r9']) == 3 and o['kind'] == 'flatten']
assert [o['index'] for o in ENTRIES] == list(IDX), [o['index'] for o in ENTRIES]
assert all(o['rank_lower_bound'] == 9 for o in ENTRIES)


def main():
    O = []
    Em = O.append
    info = {}
    for o in ENTRIES:
        B = lin3.nullspace(o['r9'], 9)
        d = 3
        assert len(B) == d
        rks = [lin3.rank([[B[k][3 * r + c] for c in range(3)] for r in range(3)], 3) for k in range(d)]
        rows, cols, C = G.choose(B, o['rank_lower_bound'])
        cs = list(itertools.product(range(3), repeat=d))

        def T(c, y, z):
            return sum(c[k] * (1 if y[1] == z[1] else 0) * B[k][3 * z[0] + y[0]] for k in range(d)) % 3
        Tt = [[[T(c, y, z) for z in itertools.product(range(3), repeat=2)] for y in itertools.product(range(3), repeat=2)] for c in cs]
        cyc = [G.rank([[Tt[i][j][k] for j in range(9) for k in range(9)] for i in range(3 ** d)], 81),
               G.rank([[Tt[i][j][k] for i in range(3 ** d) for k in range(9)] for j in range(9)], 9 * 3 ** d),
               G.rank([[Tt[i][j][k] for i in range(3 ** d) for j in range(9)] for k in range(9)], 9 * 3 ** d)]
        # 沿 y 的展平秩 = 界 = 9; 其余两个循环位低于 9（所以这里的 9 只有沿 y 这一个读法给得出）
        assert cyc[1] == 9 and max(cyc) == 9, (o['index'], cyc)
        assert rows == list(range(9)), rows
        info[o['index']] = (o['rank_lower_bound'], rks, rows, cols, C, cyc)
    Em(r'''{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3FlatGF3
-- M57: 证书里 d = 3 的 4 条 flatten 条目进内核（2026-11-29 登记; 立项书 F-T8b 第二步）。
--
-- 数学背景
--   证书的 flatten 类里 d = 3 的有四条: 轨道 18 / 21 / 26 / 42, 界都是 9。V 是 6 条约束的零空间（3 维）, 三个基矩阵都是秩 1。
--   证书的界就是循环展平秩, 而且沿第二变元 Y 的展平秩已经等于 9（三个循环展平秩见各条的注释; 其余两个循环位都低于 9）,
--   所以与 M53 的平面一样用 M52 的 ★ module SubMatrix, 只是 e = 3: 取 Y 的全部 9 行 (a, b) 与 9 列 (x, k′, k)（x 是基向量的编号）,
--   给出 9×9 子矩阵的右逆 C（闭项, 由内核归约核对）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   四条各自: B、Hm、read、row、col、C、cert、module SM、★★ V-bound（至少 9 项）。
--
-- 诚实边界
--   · 都是下界, 不是真实秩; 不改进全空间的内核下界（仍是 11, M37）。
--   · 行、列、右逆由生成器从约束行算出（/tmp 下的 gen_m57.py, 选法同 gen_m53）, 闭项的正确性由内核归约核对。
--
-- 复用（先查后写）: ★ module SubMatrix(TensorRankSubmatrixGF3, M52) / ix·rank-ix(TensorRankLeafGF3, M45) /
--   ⊗-comm(Base.Trit) / SL-eval(Matrix3HyperplaneGF3, M36) / TB·par(Matrix3SubspaceGF3, M38) / Mat₃(Matrix3DetGF3) /
--   RankLE(TensorRankIndexGF3, M22) / δc·sumFin-δ(GF3Dim) / sumFin(GF3LaplacianN) / Pos·Out(TensorRankGF3) / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3FlatGF3 where

open import Data.Nat using (ℕ; _≤_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊗-comm)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL-eval)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankSubmatrixGF3
''')
    for n, idx in enumerate(IDX, 1):
        o = [q for q in ENTRIES if q['index'] == idx][0]
        B = lin3.nullspace(o['r9'], 9)
        nm = sub(idx)
        bound, rks, rows, cols, Cc, cyc = info[idx]
        Em('')
        Em('--------------------------------------------------------------------------------')
        Em('-- §%d 轨道 %d' % (n, idx))
        Em('--------------------------------------------------------------------------------')
        Em('-- 轨道 %d: V = span{%s}（%d 条约束的零空间）, 基矩阵的秩 %s, 界 %d' % (
            idx, ', '.join(''.join(map(str, b)) for b in B), len(o['r9']), rks, bound))
        Em('--   三个循环展平秩 (x|yz, y|xz, z|xy) = %s: 沿 y 的展平秩 %d = 界' % (cyc, bound))
        Em('B%s : Fin 3 → Mat₃' % nm)
        for k in range(3):
            Em('B%s %s i j = %s' % (nm, fin(k), mat_lit(B[k])))
        Em('')
        Em('Hm%s : Fin 3 → Fin 3 → Fin 3 → Trit' % nm)
        Em('Hm%s x k′ a = B%s x k′ a' % (nm, nm))
        Em('')
        Em('read%s : ∀ (x : Fin 3) (a b k′ k : Fin 3) → (ix B%s x (a , b) (k′ , k)) ≡ ((δc b k) ⊗ (Hm%s x k′ a))' % (nm, nm, nm))
        Em('read%s x a b k′ k = trans (SL-eval (B%s x) a b k′ k) (⊗-comm (Hm%s x k′ a) (δc b k))' % (nm, nm, nm))
        Em('')
        Em('-- 选中的 %d 行 (a, b): %s' % (bound, ', '.join('(%d, %d)' % divmod(y, 3) for y in rows)))
        Em('row%s : Fin %d → Fin 3 × Fin 3' % (nm, bound))
        for j, y in enumerate(rows):
            a, b = divmod(y, 3)
            Em('row%s %s = (%s , %s)' % (nm, fin(j), fin(a), fin(b)))
        Em('')
        Em('-- 选中的 %d 列 (x, k′, k): %s' % (bound, ', '.join(str(c) for c in cols)))
        Em('col%s : Fin %d → Fin 3 × Fin 3 × Fin 3' % (nm, bound))
        for q, (x, kp, k) in enumerate(cols):
            Em('col%s %s = (%s , %s , %s)' % (nm, fin(q), fin(x), fin(kp), fin(k)))
        Em('')
        Em('-- 子矩阵 G j q = [b_j = k_q]·B[x_q](k′_q, a_j) 的右逆: G·C = I（闭项, 由内核归约核对）')
        Em('C%s : Fin %d → Fin %d → Trit' % (nm, bound, bound))
        for q in range(bound):
            for jp in range(bound):
                Em('C%s %s %s = %s' % (nm, fin(q), fin(jp), trit(Cc[q][jp])))
        Em('')
        Em('cert%s : ∀ (j j′ : Fin %d) →' % (nm, bound))
        Em('  sumFin (λ q → ((δc (proj₂ (row%s j)) (proj₂ (proj₂ (col%s q)))) ⊗ (Hm%s (proj₁ (col%s q)) (proj₁ (proj₂ (col%s q))) (proj₁ (row%s j)))) ⊗ (C%s q j′)) ≡ (δc j′ j)' % (
            nm, nm, nm, nm, nm, nm, nm))
        for j in range(bound):
            for jp in range(bound):
                Em('cert%s %s %s = refl' % (nm, fin(j), fin(jp)))
        Em('')
        Em('module SM%s = SubMatrix 3 %d (ix B%s) Hm%s read%s row%s col%s C%s cert%s' % (nm, bound, nm, nm, nm, nm, nm, nm, nm))
        Em('')
        Em('-- ★★ 轨道 %d 上的张量至少 %d 项' % (idx, bound))
        Em('V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r' % (nm, nm, bound))
        Em('V%s-bound r ρ = SM%s.bound (rank-ix B%s ρ)' % (nm, nm, nm))
    text = '\n'.join(O) + '\n'
    open(OUT, 'w', encoding='utf-8').write(text)
    assert open(OUT, encoding='utf-8').read() == text
    print('M57 → %d 行, %d 字节' % (text.count('\n'), len(text.encode('utf-8'))))
    for idx in IDX:
        print('轨道 %d: 界 %d, 秩 %s, 循环展平 %s, 行 %s, 列 %s' % (idx, info[idx][0], info[idx][1], info[idx][5], info[idx][2], info[idx][3]))


if __name__ == '__main__':
    main()
