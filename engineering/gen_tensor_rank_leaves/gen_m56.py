#!/usr/bin/env python3
# 生成 M56: 证书里 d = 3 的 41 条 degenerate 条目里的 39 条（轨道 19、22 已在 M46, 不重做）。
# 每条: 加一条约束后 V 里剩一个超平面, 证书的见证把它搬到目标轨道（d = 2 的平面, 都已在内核）的规范平面上。
# 做法同 M55 的平面块（见证给出的四个矩阵 + 两条闭项矩阵等式, M54 的 ★★ transport-mat / transport-matᵀ）,
# 限制到超平面用 M54 的 ★ restrict-basis。
# 用法: gen_m56.py <仓库根> <输出路径> <模块名>   （前三个参数与 gen_m55 相同, 因为要 import 它）
import itertools
import os
import sys

ROOT, OUT, MOD = sys.argv[1], sys.argv[2], sys.argv[3]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_m55 as G                      # noqa: E402  证书、线代、见证的读法、M41 的 B₅ 与 X₅ / Y₅

lin3, F, md, mv, mul, tr = G.lin3, G.F, G.md, G.mv, G.mul, G.tr
sub, fin, trit, mat_lit, ip = G.sub, G.fin, G.trit, G.mat_lit, G.ip
ORBITS, INDEX_OF = G.ORBITS, G.INDEX_OF
DONE_ELSEWHERE = (19, 22)                                              # 已在 TensorRankLeaves3GF3（M46）
ENTRIES = sorted([o for o in ORBITS if 9 - len(o['r']) == 3 and o['kind'] == 'degenerate' and o['index'] not in DONE_ELSEWHERE],
                 key=lambda o: o['index'])
assert len(ENTRIES) == 39, len(ENTRIES)
LIB = {5: 'TensorRankForced3GF3', 13: 'TensorRankLeavesPlaneGF3', 16: 'TensorRankLeavesPlaneGF3', 17: 'TensorRankLeavesPlaneGF3'}
INV = (1, 2)


def mat3(v9):
    return [[v9[3 * r + c] for c in range(3)] for r in range(3)]


def vec9(M):
    return tuple(M[r][c] for r in range(3) for c in range(3))


def entry(o):
    idx = o['index']
    B = lin3.nullspace(o['r9'], 9)
    assert len(B) == 3
    ext = o['r'] + [o['extra_constraint']]
    ext9 = [tuple(F.digit(v, k) for k in range(9)) for v in ext]
    assert lin3.rank(ext9, 9) == 7                                      # 加的约束与原有约束独立
    tgt = INDEX_OF[tuple(F.canonical_from_witness_fq(ext, o['query_elem'], o['store_elem']))]
    assert 9 - len(tgt['r']) == 2 and tgt['rank_lower_bound'] == o['rank_lower_bound'], (idx, tgt['index'])
    assert tgt['index'] in LIB, (idx, tgt['index'])
    q_raw, s_raw = o['query_elem'], o['store_elem']
    q_l, q_t, s_r = q_raw & 0xFFFF, (q_raw >> 16) & 0xFFFF, s_raw
    L = tr(md(q_l))
    R = tr(md(F.mat_inv_fq(s_r)))
    Li = tr(md(F.mat_inv_fq(q_l)))
    Ri = tr(md(s_r))
    Bp = lin3.nullspace(tgt['r9'], 9)
    assert len(Bp) == 2
    Bm = [mat3(Bp[k]) for k in range(2)]
    C = []
    for k in range(2):
        Ck = mul(mul(L, Bm[k]), R)
        C.append(tr(Ck) if q_t else Ck)
    ns9 = lin3.nullspace(ext9, 9)
    assert len(ns9) == 2                                                 # 超平面 H = V ∩ {加的约束 = 0}
    assert lin3.rank([vec9(c) for c in C] + list(ns9), 9) == 2           # 搬过来的基张成 H
    A = []
    for k in range(2):
        hit = [a for a in itertools.product(range(3), repeat=3)
               if tuple(sum(a[l] * B[l][t] for l in range(3)) % 3 for t in range(9)) == vec9(C[k])]
        assert len(hit) == 1, (idx, k)
        A.append(hit[0])
    for k in range(2):                                                   # eqB
        assert mul(mul(Li, tr(C[k]) if q_t else C[k]), Ri) == Bm[k], (idx, k)
    if tgt['index'] == 5:                                                # 规范基 → M41 的 B₅
        for k in range(2):
            assert mul(mul(G.X5, Bm[k]), G.Y5) == [list(r) for r in G.LIB5[k]], (idx, k)
    return dict(o=o, idx=idx, B=B, tgt=tgt['index'], hb=tgt['rank_lower_bound'], kind=tgt['kind'], q_l=q_l, q_t=q_t, s_r=s_r,
                L=L, R=R, Li=Li, Ri=Ri, A=A, ext9=ext9)


def main():
    E = [entry(o) for o in ENTRIES]
    tgts = sorted({(e['tgt'], e['kind'], e['hb']) for e in E})
    nT = sum(1 for e in E if e['q_t'])
    O = []
    Em = O.append
    Em(r'''{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.%s
-- M56: 证书里 d = 3 的 degenerate 条目进内核（2026-11-29 登记; 立项书 F-T8b 第二步）。
--
-- 数学背景
--   degenerate 条目: 在 V（6 条约束的零空间, 3 维）上再加一条独立的约束, 剩下一个超平面 H; 证书存下这条约束与一个见证 (q_l, q_t, s_r),
--   见证把 H 搬到目标轨道的规范平面上（目标都是 d = 2 的条目, 界直接继承）。d = 3 的 degenerate 条目共 41 条:
--   轨道 19、22 已在 M46, 本件做其余 39 条, 界分别是目标的界。
--   做法: 与 M55 的平面块相同 —— 记 L = q_lᵀ、R = s_r⁻ᵀ, C_k = L·B′_k·R（有转置的取转置, %d 条）, A 是 C 在 V 的基上的坐标（eqA）,
--   L̂、R̂ 是逆（eqB: L̂·C_k·R̂ ≡ B′_k, 内核归约核对）。
--   V 上的分解先用 M54 的 ★ restrict-basis 限制到 H（基指标形式, 基 C）, 再经 ★★ transport-mat（有转置: transport-matᵀ）搬到规范平面,
--   用目标轨道的界。目标: %s。其中目标是轨道 5 的 %d 条（规范基 Bc₅ 再搬一次, X₅、Y₅ 取自 M55）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   每条: B、L / R / L̂ / R̂ / C / A / eqA / eqB、★★ V-bound（至少 hb 项）。
--
-- 诚实边界
--   · 界都继承自目标轨道; 都是下界, 不是真实秩。
--   · 见证来自证书, 本件只做闭项核对。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: transport-mat·transport-matᵀ·restrict-basis(TensorRankTransportGF3, M54) /
--   ix·rank-ix(TensorRankLeafGF3, M45) / TB·par(Matrix3SubspaceGF3, M38) / RankLE(TensorRankIndexGF3, M22) / δc(GF3Dim) /
--   sumFin(GF3LaplacianN) / Mat₃(Matrix3DetGF3) / Pos·Out(TensorRankGF3) /
--   %s。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.%s where

open import Data.Nat using (ℕ; _≤_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
@@IMPORTS@@
''' % (MOD, nT, '; '.join('轨道 %d（%s, %d）' % t for t in tgts), sum(1 for e in E if e['tgt'] == 5),
       ' / '.join(sorted({'B%s·V%s-bound(%s)' % (sub(t[0]), sub(t[0]), LIB[t[0]]) for t in tgts})), MOD))
    O[-1] = O[-1].replace('@@IMPORTS@@', '\n'.join(
        'open import Sovereign.Algebra.LinearAlgebra.%s using (%s)'
        % (LIB[t[0]], 'B₅; V₅-bound' if t[0] == 5 else 'B%s; V%s-bound' % (sub(t[0]), sub(t[0]))) for t in tgts)
        + ('\nopen import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3TreeGF3 using (Bc₅; X₅; Y₅; eqBc₅)'
           if any(e['tgt'] == 5 for e in E) else ''))
    for n, e in enumerate(E, 1):
        o, idx, B, tgt, hb = e['o'], e['idx'], e['B'], e['tgt'], e['hb']
        nm = sub(idx)
        tp = sub(tgt)
        bp = 'Bc₅' if tgt == 5 else 'B%s' % tp
        Em('')
        Em('--------------------------------------------------------------------------------')
        Em('-- §%d 轨道 %d' % (n, idx))
        Em('--------------------------------------------------------------------------------')
        Em('-- V = span{%s}（%d 条约束的零空间）, 界 %d; 加一条约束 %s 后的超平面是目标轨道 %d（%s, 界 %d）' % (
            '; '.join(''.join(map(str, b)) for b in B), len(o['r']), hb, ''.join(map(str, e['ext9'][6])), tgt, e['kind'], hb))
        Em('-- 见证 q_l = %s, q_t = %s, s_r = %s（%s）' % (
            ''.join(map(str, mv(md(e['q_l'])))), ''.join(map(str, mv(md(e['q_t'])))), ''.join(map(str, mv(md(e['s_r'])))),
            '有转置' if e['q_t'] else '无转置'))
        Em('B%s : Fin 3 → Mat₃' % nm)
        for k in range(3):
            Em('B%s %s i j = %s' % (nm, fin(k), mat_lit(B[k])))
        Em('')
        Em('L%s : Mat₃' % nm)
        Em('L%s i j = %s' % (nm, mat_lit(mv(e['L']))))
        Em('R%s : Mat₃' % nm)
        Em('R%s i j = %s' % (nm, mat_lit(mv(e['R']))))
        Em('L̂%s : Mat₃' % nm)
        Em('L̂%s i j = %s' % (nm, mat_lit(mv(e['Li']))))
        Em('R̂%s : Mat₃' % nm)
        Em('R̂%s i j = %s' % (nm, mat_lit(mv(e['Ri']))))
        Em('C%s : Fin 2 → Mat₃' % nm)
        Em('C%s k = %s' % (nm, ('(tr₃ (mm₃ L%s (mm₃ (%s k) R%s)))' if e['q_t'] else '(mm₃ L%s (mm₃ (%s k) R%s))') % (nm, bp, nm)))
        Em('A%s : Fin 2 → Fin 3 → Trit' % nm)
        for k in range(2):
            Em('A%s %s = vec₃ %s %s %s' % (nm, fin(k), trit(e['A'][k][0]), trit(e['A'][k][1]), trit(e['A'][k][2])))
        Em('')
        Em('eqA%s : ∀ k i j → sumFin (λ l → (A%s k l) ⊗ (B%s l i j)) ≡ (C%s k i j)' % (nm, nm, nm, nm))
        for k in range(2):
            for i in range(3):
                for j in range(3):
                    Em('eqA%s %s %s %s = refl' % (nm, fin(k), fin(i), fin(j)))
        inner = '(tr₃ (C%s k))' % nm if e['q_t'] else '(C%s k)' % nm
        Em('eqB%s : ∀ k i j → (mm₃ (mm₃ L̂%s %s) R̂%s) i j ≡ (%s k i j)' % (nm, nm, inner, nm, bp))
        for k in range(2):
            for i in range(3):
                for j in range(3):
                    Em('eqB%s %s %s %s = refl' % (nm, fin(k), fin(i), fin(j)))
        Em('')
        thm = 'transport-matᵀ' if e['q_t'] else 'transport-mat'
        src = '(%s C%s L̂%s R̂%s %s eqB%s (restrict-basis B%s A%s C%s eqA%s ρ))' % (thm, nm, nm, nm, bp, nm, nm, nm, nm, nm)
        if tgt == 5:
            src = '(transport-mat Bc₅ X₅ Y₅ B₅ eqBc₅ (to-basis Bc₅ %s))' % src
        Em('-- ★★ 轨道 %d 上的张量至少 %d 项' % (idx, hb))
        Em('V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r' % (nm, nm, hb))
        Em('V%s-bound r ρ = V%s-bound r %s' % (nm, tp, src))
    text = '\n'.join(O) + '\n'
    open(OUT, 'w', encoding='utf-8').write(text)
    assert open(OUT, encoding='utf-8').read() == text
    print('M56(%s) → %d 行, %d 字节; 条目 %d（有转置 %d; 目标 5 / 13 / 16 / 17 各 %s）' % (
        MOD, text.count('\n'), len(text.encode('utf-8')), len(E), nT,
        [sum(1 for e in E if e['tgt'] == t) for t in (5, 13, 16, 17)]))


if __name__ == '__main__':
    main()
