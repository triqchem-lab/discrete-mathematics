#!/usr/bin/env python3
# 生成 M55: 证书里 d = 3 的 backtracking 条目（38 条）的回溯树, 建在 M49 的一般树上。
# 叶子是直线的走 M50（与坐标无关）; 叶子是平面的经 M54 搬运到证书见证所指的规范平面（flatten / forced / backtracking 平面, 都已在内核）。
# 用法: gen_m55.py <仓库根> <输出路径> <模块名> <轨道号> [<轨道号> ...]
# 行、坐标、见证给出的两个矩阵与逐点等式都由 GF(3) 线代与证书重放算出, 并先在数值上逐点核对; 闭项由内核归约再核一遍。
import itertools
import os
import sys

ROOT = sys.argv[1]
OUT = sys.argv[2]
MOD = sys.argv[3]
IDX = [int(x) for x in sys.argv[4:]]
sys.path.insert(0, '/tmp/hk2/probe-rank3/m45')
sys.path.insert(0, os.path.join(ROOT, 'engineering'))
import lin3                                     # noqa: E402
import wang_cert_check as base                  # noqa: E402
import wang_cert_check_fq as F                  # noqa: E402

F.P = 3
CERT = os.path.join(ROOT, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt')
ORBITS = base.parse_certificate(CERT)['orbits']
ARCHIVE = base.load_btp(CERT[:-7] + '.btp')
for o in ORBITS:
    o['r'] = list(F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9))
    o['r9'] = [tuple(F.digit(v, k) for k in range(9)) for v in o['r']]
    if o['rank_lower_bound'] is None:
        o['rank_lower_bound'] = 0
BY = {o['index']: o for o in ORBITS}
INDEX_OF = {tuple(o['r']): o for o in ORBITS}
ALL_D3_BT = sorted(o['index'] for o in ORBITS if 9 - len(o['r']) == 3 and o['kind'] == 'backtracking')
assert len(ALL_D3_BT) == 38, ALL_D3_BT
# 目标平面的规范基在内核里的名字
PLANE = {4: 'TensorRankPlaneFlatGF3', 6: 'TensorRankPlaneFlatGF3', 7: 'TensorRankPlaneFlatGF3', 9: 'TensorRankPlaneFlatGF3',
         10: 'TensorRankPlaneFlatGF3', 12: 'TensorRankPlaneFlatGF3', 15: 'TensorRankPlaneFlatGF3', 5: 'TensorRankForced3GF3',
         8: 'TensorRankLeavesPlaneGF3', 11: 'TensorRankLeavesPlaneGF3', 13: 'TensorRankLeavesPlaneGF3',
         14: 'TensorRankLeavesPlaneGF3', 16: 'TensorRankLeavesPlaneGF3', 17: 'TensorRankLeavesPlaneGF3'}
assert set(PLANE) == set(range(4, 18))

SUB = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')


def sub(n):
    return str(n).translate(SUB)


def fin(k):
    return 'fzero' if k == 0 else '(fsuc ' * k + 'fzero' + ')' * k


def trit(v):
    return ('T₀', 'T₁', 'T₂')[v]


def ip(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


def md(m):
    """证书里的 3×3 矩阵（打包数字）→ 3×3 表"""
    return [[F.mdigit(m, i, j) for j in range(3)] for i in range(3)]


def mv(M):
    """3×3 表 → 9 元组 (3i + j)"""
    return tuple(M[i][j] for i in range(3) for j in range(3))


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % 3 for j in range(3)] for i in range(3)]


def tr(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


def sl(M, y, z):
    """SL(M) (a, b) (k′, k) = [b = k]·M(k′, a)"""
    (a, b), (k1, k) = y, z
    return M[k1][a] if b == k else 0


def alpha_tab(kind, M):
    """αR / βT / γL 的数值表: 第一指标是原点（9 元组下标）, 第二指标是像的基元素。
    读法按库里的约定: SL M (a,b) (k′,k) = [b = k]·M(k′,a) = tr(M·E_ab·E_kk′), 第三因子的点读作 E_kk′。"""
    T = [[0] * 9 for _ in range(9)]
    for i in range(9):
        a, b = divmod(i, 3)
        for ip_ in range(9):
            r, c = divmod(ip_, 3)
            if kind == 'αR':
                T[i][ip_] = M[r][a] if c == b else 0            # 右乘: E_ab ↦ R·E_ab
            elif kind == 'βT':
                T[i][ip_] = M[a][r] if c == b else 0            # E_kk′ ↦ E_kk′·L, 即 (k′, k) ↦ (c, k)
            else:
                T[i][ip_] = M[a][r] if b == c else 0            # E_ba·L, 即 (a, b) ↦ (c, b)
    return T


def pointwise(al, be, C, Bp, sw):
    """逐点等式 SL(B′_k) y z = Σ_i α y i ⊗ Σ_j β z j ⊗ SL(C_k) (…) 的不成立点数"""
    bad = 0
    for kk in range(2):
        Bm = [[Bp[kk][3 * r + c] for c in range(3)] for r in range(3)]
        for y in range(9):
            for z in range(9):
                rhs = 0
                for i in range(9):
                    if al[y][i] == 0:
                        continue
                    for j in range(9):
                        if be[z][j]:
                            rhs += al[y][i] * be[z][j] * sl(C[kk], divmod(j, 3), divmod(i, 3)) if sw else \
                                al[y][i] * be[z][j] * sl(C[kk], divmod(i, 3), divmod(j, 3))
                bad += rhs % 3 != sl(Bm, divmod(y, 3), divmod(z, 3))
    return bad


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


def le(a):
    """a ≤ i′（i′ ≥ a）的证明: a 层 s≤s 套在 z≤n 上"""
    return '(s≤s ' * a + 'z≤n' + ')' * a


def lt(a, b):
    """a < b 的证明: suc a ≤ b"""
    assert a < b
    t = 'z≤n'
    for _ in range(a + 1):
        t = '(s≤s %s)' % t
    return t


def path_lit(path):
    t = 'ε'
    for i in path:
        t = '(%s ▷ %s)' % (t, fin(i))
    return t


def entry(idx):
    o = BY[idx]
    assert idx in ALL_D3_BT
    B = lin3.nullspace(o['r9'], 9)
    assert len(B) == 3
    minimal = F.build_minimal_fq(o['r'])
    assert len(minimal) == 13
    M9 = [tuple(F.digit(v, k) for k in range(9)) for v in minimal]
    W = [tuple(ip(b, m) for b in B) for m in M9]            # 候选限制到 V 上的泛函
    assert all(any(w) for w in W) and len({lin3.canonical(w) for w in W}) == 13
    cov = {}
    for a in itertools.product(range(3), repeat=3):
        if not any(a):
            continue
        hit = [i for i, w in enumerate(W) if lin3.canonical(w) == lin3.canonical(a)]
        assert len(hit) == 1
        fz = next(k for k in range(3) if a[k])
        mu = a[fz] * lin3.INV[W[hit[0]][fz]] % 3
        assert tuple(mu * W[hit[0]][k] % 3 for k in range(3)) == a
        cov[a] = (hit[0], mu)
    pr = base.decode_proof(ARCHIVE[idx])
    sizes, masks = pr['sizes'], pr['masks']
    rows = list(o['r'])
    leaves = []
    nodes = 0
    state = {'pi': 0}

    def dfs(max_idx, path):
        nonlocal nodes
        p = state['pi']
        if len(path) == sizes[p]:
            mask = masks[p]
            pos = [q for q in range(len(path)) if (mask >> q) & 1]
            ext9 = o['r9'] + [M9[path[q]] for q in pos]
            q_raw, s_raw = pr['queries'][p], pr['stores'][p]
            tgt = INDEX_OF[tuple(F.canonical_from_witness_fq(rows + [minimal[path[q]] for q in pos], q_raw, s_raw))]
            leaves.append(dict(path=tuple(path), mask=mask, pos=pos, tgt=tgt['index'], kind=tgt['kind'], hb=tgt['rank_lower_bound'],
                               ext9=ext9, q_l=q_raw & 0xFFFF, q_t=(q_raw >> 16) & 0xFFFF, s_r=s_raw))
            state['pi'] += 1
            return
        nodes += 1
        assert len(path) < o['rank_lower_bound'] - 1
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(12, [])
    assert state['pi'] == len(sizes)
    blocks = {}
    for k, lf in enumerate(leaves):
        assert lf['pos'] and lf['pos'][-1] == len(lf['path']) - 1
        rowsN = [W[lf['path'][q]] for q in lf['pos']]
        ns = lin3.nullspace(rowsN, 3)
        assert len(ns) in (1, 2) and 3 - len(ns) == lin3.rank(rowsN, 3), (idx, k, ns)
        ns9 = lin3.nullspace(lf['ext9'], 9)
        assert len(ns9) == len(ns), (idx, k)
        span = [tuple(sum(h[j] * B[j][t] for j in range(3)) % 3 for t in range(9)) for h in ns]
        assert lin3.rank(span, 9) == lin3.rank(span + ns9, 9) == len(ns), (idx, k)
        lf['dim'] = len(ns)
        if len(ns) == 1:
            h = ns[0]
            Mx = [[span[0][3 * r + c] for c in range(3)] for r in range(3)]
            rk = lin3.rank(Mx, 3)
            assert 3 * rk == lf['hb'], (idx, k, lf['tgt'], lf['kind'], lf['hb'], rk)
            lf['A'] = [h]
            continue
        assert lf['tgt'] in PLANE and lf['hb'] == BY[lf['tgt']]['rank_lower_bound'], (idx, k, lf)
        key = tuple(tuple(r) for r in lin3.rref(lf['ext9'], 9)[0][:lin3.rank(lf['ext9'], 9)])
        if key not in blocks:
            blocks[key] = dict(id=len(blocks), tgt=lf['tgt'], kind=lf['kind'], hb=lf['hb'], q_l=lf['q_l'], q_t=lf['q_t'], s_r=lf['s_r'])
            bk = blocks[key]
            Bp = lin3.nullspace(BY[bk['tgt']]['r9'], 9)
            assert len(Bp) == 2
            L = tr(md(bk['q_l']))                              # q_lᵀ
            Rt = tr(md(F.mat_inv_fq(bk['s_r'])))               # s_r⁻ᵀ
            Linv = tr(md(F.mat_inv_fq(bk['q_l'])))              # L⁻¹ = q_l⁻ᵀ
            Rinv = tr(md(bk['s_r']))                            # R⁻¹ = s_rᵀ
            C = []
            for kk in range(2):
                Nm = [[Bp[kk][3 * i + j] for j in range(3)] for i in range(3)]
                Ck = mul(mul(L, Nm), Rt)
                if bk['q_t']:
                    Ck = tr(Ck)
                C.append(Ck)
            # 坐标: C_k = Σ_l A k l ⊗ B l
            A = []
            for kk in range(2):
                hit = [a for a in itertools.product(range(3), repeat=3)
                       if tuple(sum(a[l] * B[l][t] for l in range(3)) % 3 for t in range(9)) == mv(C[kk])]
                assert len(hit) == 1, (idx, k, kk)
                A.append(hit[0])
            assert lin3.rank([tuple(a) for a in A], 3) == 2
            # α、β 与逐点等式的数值核对（无转置: αR R̂、βT L̂, 不对换; 有转置: αR R̂、γL L̂, 源张量对换）
            al, be = alpha_tab('αR', Rinv), alpha_tab('γL' if bk['q_t'] else 'βT', Linv)
            assert pointwise(al, be, C, Bp, bk['q_t']) == 0, (idx, k)
            # 区分力: 第一版公式（第三因子按 E_k′k 读: αT / βL）在这块上必须被否掉, 除非两个矩阵对角（那时几张表重合）
            al_old, be_old = (alpha_tab('αT', Linv), alpha_tab('βL', Rinv)) if bk['q_t'] else (alpha_tab('αR', Rinv), alpha_tab('βL', Linv))
            old_bad = pointwise(al_old, be_old, C, Bp, False)
            assert (old_bad == 0) == (al_old == al and be_old == be), (idx, k, old_bad)
            bk['old-fails'] = old_bad
            # 搬过去的基张成叶子子空间
            assert lin3.rank([mv(c) for c in C] + ns9, 9) == 2
            bk.update(A=A, C=C, Linv=Linv, Rinv=Rinv)
        lf['blk'] = blocks[key]['id']
    for lf in leaves:
        if lf['dim'] == 2:
            assert lf['blk'] is not None
    return dict(o=o, B=B, W=W, cov=cov, leaves=leaves, nodes=nodes, L=o['rank_lower_bound'], blocks=[blocks[k] for k in sorted(blocks, key=lambda k: blocks[k]['id'])])


def main():
    O = []
    Em = O.append
    entries = {idx: entry(idx) for idx in IDX}
    nleaf = sum(len(E['leaves']) for E in entries.values())
    nline = sum(1 for E in entries.values() for lf in E['leaves'] if lf['dim'] == 1)
    nblk = sum(len(E['blocks']) for E in entries.values())
    nnode = sum(E['nodes'] for E in entries.values())
    npart = sum(1 for E in entries.values() if any(bin(lf['mask']).count('1') != len(lf['path']) for lf in E['leaves']))
    tgts = sorted({(b['tgt'], b['kind'], b['hb']) for E in entries.values() for b in E['blocks']})
    Em(r'''{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.%s
-- M55: 证书里 d = 3 的 backtracking 条目进内核 —— 回溯树建在 M49 上, 平面叶子经 M54 搬运（2026-11-29 登记; 立项书 F-T8b）。
--
-- 数学背景
--   d = 3（6 条约束的零空间）的 backtracking 条目共 38 条; 本件做其中 %d 条: 轨道 %s, 界分别是 %s。
--   合计 %d 片叶子（直线 %d、平面 %d）、%d 个内部节点、%d 个平面块（按叶子子空间去重）; %d 条的树有叶子只选路径的一部分（一般 mask）。
--   · 候选 13 条 = V 的 13 个类。证书的「极小约束」是 V^⊥ 的陪集代表, 起作用的是它限制到 V 上的泛函 ⟨B_k, m_i⟩。
--   · 树的形状（哪些节点是叶子、每片叶子的 mask）取自 .btp 轨迹的重放, 与验证端的 DFS 逐条一致。
--   · 直线叶子: 不搬运, 界由 M50 的 ★ line-bound≡ 给出（任何直线上都成立）。
--   · 平面叶子: 证书给每片叶子存了见证 (q_l, q_t, s_r), 满足叶子子空间 W = {(q_lᵀ·N·s_r⁻ᵀ)^(ᵀ) : N ∈ V′}（V′ 是目标轨道的规范子空间）。
--     叶子的基在 V 的基上的坐标是 A, 同一个子空间在原坐标下的基是 C_k = q_lᵀ·B′_k·s_r⁻ᵀ（有转置时取转置）。记 R̂ = s_rᵀ、L̂ = q_l⁻ᵀ。
--     读法按 M36: SL M (a, b) (k′, k) = [b = k]·M(k′, a), 第三因子的点读作 E_kk′。于是
--     · 无转置的块（%d 个）: SL(B′_k) y z = Σ_i αR R̂ y i ⊗ Σ_j βT L̂ z j ⊗ SL(C_k) (unpos i) (unpos j);
--     · 有转置的块（%d 个）: SL(B′_k) y z = Σ_i αR R̂ y i ⊗ Σ_j γL L̂ z j ⊗ SL(C_k) (unpos j) (unpos i), 即 S k y z = SL (C_k) z y。
--     逐点等式由内核归约核对, 再由 M54 的 ★★ transport 搬到规范平面（有转置的先 swap-yz）。
--     目标平面: %s。同一个叶子子空间的多片叶子共用一个块（见证取第一片的）。
--     ⚠ 第一版把第三因子的点按 E_k′k 读, β 用了「左乘」的矩阵: 数值上只在两个矩阵对角的块上成立（全量 14,806 片平面叶子里 8,185 片）,
--     试点轨道 27 的见证恰好全是 q_l = I, 没有区分力。本件 %d 个块里有 %d 个块上旧公式被数值核对否掉。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   每个轨道: B、ω、cov、平面块的 A / C / eqA / 逆矩阵 / S / eq / hyp, 每片叶子的 M / M-inj / orth, tree, ★★ V-bound（至少 L 项）。
--
-- 诚实边界
--   · 只是 %d 条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / line-bound≡(TensorRankLineGF3, M50) /
--   transport·swap-yz·leaf-coef·to-basis·pos₉·unpos·αR·βT·γL(TensorRankTransportGF3, M54) / ix·rank-ix·vec-ext·all-zero·tab-eq(TensorRankLeafGF3, M45) /
--   vec₃(TensorRankLadermanPiecesGF3) / TB·par(Matrix3SubspaceGF3, M38) / RankLE(TensorRankIndexGF3, M22) /
--   δc(GF3Dim) / sumFin(GF3LaplacianN) / SL(Matrix3HyperplaneGF3, M36) / Mat₃(Matrix3DetGF3) / Pos·Out(TensorRankGF3) /
--   %s / TB(Matrix3SubspaceGF3, M38) / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.%s where

open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (Σ; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
@@TARGETS@@
''' % (MOD, len(IDX), ', '.join(str(i) for i in IDX), ', '.join(str(entries[i]['L']) for i in IDX),
       nleaf, nline, nleaf - nline, nnode, nblk, npart,
       sum(1 for E in entries.values() for b in E['blocks'] if not b['q_t']), sum(1 for E in entries.values() for b in E['blocks'] if b['q_t']),
       '; '.join(sorted({'B%s / V%s-bound(%s)' % (sub(t[0]), sub(t[0]), PLANE[t[0]]) for t in tgts})),
       nblk, sum(1 for E in entries.values() for b in E['blocks'] if b['old-fails']),
       len(IDX),
       ' / '.join(sorted({'B%s·V%s-bound(%s, M%s)' % (sub(t[0]), sub(t[0]), PLANE[t[0]], {5: '41', 8: '51', 11: '51', 13: '51', 14: '51', 16: '51', 17: '51'}.get(t[0], '53')) for t in tgts})),
       MOD))
    O[-1] = O[-1].replace('@@TARGETS@@', '\n'.join(
        'open import Sovereign.Algebra.LinearAlgebra.%s using (B%s; V%s-bound)' % (PLANE[t[0]], sub(t[0]), sub(t[0])) for t in tgts))
    for n, idx in enumerate(IDX, 2):
        E = entries[idx]
        nm = sub(idx)
        B, L = E['B'], E['L']
        leaves = E['leaves']
        blocks = E['blocks']
        Em('')
        Em('--------------------------------------------------------------------------------')
        Em('-- §%d 轨道 %d: %s, 界 %d' % (n, idx, '; '.join(''.join(map(str, b)) for b in B), L))
        Em('--------------------------------------------------------------------------------')
        Em('')
        Em('B%s : Fin 3 → Mat₃' % nm)
        for k in range(3):
            Em('B%s %s i j = %s' % (nm, fin(k), mat_lit(B[k])))
        Em('')
        Em('T%s : Fin 3 → Pos 3 → Out 3 → Trit' % nm)
        Em('T%s = ix B%s' % (nm, nm))
        Em('')
        Em('-- 十三条候选限制到 V 上的泛函')
        Em('ω%s : Fin 13 → Fin 3 → Trit' % nm)
        for i in range(13):
            Em('ω%s %s = vec₃ %s %s %s' % (nm, fin(i), trit(E['W'][i][0]), trit(E['W'][i][1]), trit(E['W'][i][2])))
        Em('')
        Em('-- 覆盖表: 26 个非零向量各自与哪条候选成比例')
        Em('go%s : (a₀ a₁ a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →' % nm)
        Em('  (a (fsuc (fsuc fzero))) ≡ a₂ → Σ (Fin 3) (λ k → (a k) ≢ T₀) →')
        Em('  Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω%s i k))))' % nm)
        Em('go%s T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (all-zero a e₀ e₁ e₂ k))' % nm)
        for a in itertools.product(range(3), repeat=3):
            if not any(a):
                continue
            i, mu = E['cov'][a]
            Em('go%s %s %s %s a e₀ e₁ e₂ _ = (%s , %s , λ k → trans (vec-ext a %s %s %s e₀ e₁ e₂ k) (tab-eq %s %s %s %s (ω%s %s) refl refl refl k))' % (
                nm, trit(a[0]), trit(a[1]), trit(a[2]), fin(i), trit(mu), trit(a[0]), trit(a[1]), trit(a[2]),
                trit(a[0]), trit(a[1]), trit(a[2]), trit(mu), nm, fin(i)))
        Em('')
        Em('cov%s : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω%s i k))))' % (nm, nm))
        Em('cov%s a (k , hk) = go%s (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)' % (nm, nm))
        Em('')
        # 平面块
        Em('-- 平面块（%d 个; 叶子子空间去重后）: A 是叶子基在 V 的基上的坐标, C 是它在原坐标下的基' % len(blocks))
        for bk in blocks:
            bn = '%sₚ%d' % (nm, bk['id'])
            tp = sub(bk['tgt'])
            Em('--   块 %d: 目标轨道 %d（%s, 界 %d）, 见证 q_l = %s, q_t = %s, s_r = %s%s' % (
                bk['id'], bk['tgt'], bk['kind'], bk['hb'], ''.join(map(str, mv(md(bk['q_l'])))), ''.join(map(str, mv(md(bk['q_t'])))),
                ''.join(map(str, mv(md(bk['s_r'])))), '（有转置）' if bk['q_t'] else '（无转置）'))
            Em('A%s : Fin 2 → Fin 3 → Trit' % bn)
            for k in range(2):
                Em('A%s %s = vec₃ %s %s %s' % (bn, fin(k), trit(bk['A'][k][0]), trit(bk['A'][k][1]), trit(bk['A'][k][2])))
            Em('C%s : Fin 2 → Mat₃' % bn)
            for k in range(2):
                Em('C%s %s i j = %s' % (bn, fin(k), mat_lit(mv(bk['C'][k]))))
            Em('eqA%s : ∀ k i j → sumFin (λ l → (A%s k l) ⊗ (B%s l i j)) ≡ (C%s k i j)' % (bn, bn, nm, bn))
            for k in range(2):
                for i in range(3):
                    for j in range(3):
                        Em('eqA%s %s %s %s = refl' % (bn, fin(k), fin(i), fin(j)))
            Em('L̂%s : Mat₃' % bn)
            Em('L̂%s i j = %s' % (bn, mat_lit(mv(bk['Linv']))))
            Em('R̂%s : Mat₃' % bn)
            Em('R̂%s i j = %s' % (bn, mat_lit(mv(bk['Rinv']))))
            al = '(αR R̂%s)' % bn
            be = '(γL L̂%s)' % bn if bk['q_t'] else '(βT L̂%s)' % bn
            Em('S%s : Fin 2 → Pos 3 → Out 3 → Trit' % bn)
            Em('S%s k y z = %s' % (bn, ('SL (C%s k) z y' % bn) if bk['q_t'] else ('SL (C%s k) y z' % bn)))
            Em('eq%s : ∀ k y z → (SL (B%s k) y z) ≡ sumFin (λ i → (%s (pos₉ y) i) ⊗ sumFin (λ j → (%s (pos₉ z) j) ⊗ (S%s k (unpos i) (unpos j))))' % (
                bn, tp, al, be, bn))
            for k in range(2):
                for y in range(9):
                    ya, yb = divmod(y, 3)
                    for z in range(9):
                        za, zb = divmod(z, 3)
                        Em('eq%s %s (%s , %s) (%s , %s) = refl' % (bn, fin(k), fin(ya), fin(yb), fin(za), fin(zb)))
            Em('hyp%s : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A%s c k) ⊗ (T%s k y z))) r → %d ≤ r' % (bn, bn, nm, bk['hb']))
            src = 'to-basis C%s (leaf-coef B%s A%s C%s eqA%s ρ)' % (bn, nm, bn, bn, bn)
            if bk['q_t']:
                src = 'swap-yz (λ k y z → SL (C%s k) y z) (%s)' % (bn, src)
            Em('hyp%s {r} ρ = V%s-bound r (transport S%s %s %s B%s eq%s (%s))' % (bn, tp, bn, al, be, tp, bn, src))
            Em('')
        Em('-- 叶子（%d 片: 直线 %d、平面 %d）: 路径、mask 选中的格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 n−1−格）' % (
            len(leaves), sum(1 for lf in leaves if lf['dim'] == 1), sum(1 for lf in leaves if lf['dim'] == 2)))
        leaf_terms = []
        for k, lf in enumerate(leaves):
            p, pos, dim = lf['path'], lf['pos'], lf['dim']
            m = len(p)
            lnm = '%sₗ%d' % (nm, k)
            Em('--   叶子 %d: 路径 %s, mask 选第 %s 格, popcount %d; %s; 证书: 轨道 %d（%s, %d）' % (
                k, p, pos, len(pos), ('直线, h = %s' % (lf['A'][0],)) if dim == 1 else ('平面, 块 %d' % lf['blk']),
                lf['tgt'], lf['kind'], lf['hb']))
            if dim == 1:
                anm = lnm
                e = 1
                hyp = 'hyp' + lnm
                Em('A%s : Fin 1 → Fin 3 → Trit' % lnm)
                Em('A%s fzero = vec₃ %s %s %s' % (lnm, trit(lf['A'][0][0]), trit(lf['A'][0][1]), trit(lf['A'][0][2])))
            else:
                anm = '%sₚ%d' % (nm, lf['blk'])
                e = 2
                hyp = 'hyp' + anm
            Em('M%s : Fin %d → Fin %d' % (lnm, len(pos), m))
            for q, posq in enumerate(pos):
                Em('M%s %s = %s' % (lnm, fin(q), fin(m - 1 - posq)))
            Em('M%s-inj : ∀ q q′ → M%s q ≡ M%s q′ → q ≡ q′' % (lnm, lnm, lnm))
            for q in range(len(pos)):
                for q2 in range(len(pos)):
                    Em('M%s-inj %s %s %s' % (lnm, fin(q), fin(q2), 'refl = refl' if q == q2 else '()'))
            Em("orth%s : ∀ (c : Fin %d) (q : Fin %d) → sumFin (λ k → (A%s c k) ⊗ (ω%s (path-nth %s (M%s q)) k)) ≡ T₀" % (
                lnm, e, len(pos), anm, nm, path_lit(p), lnm))
            for c in range(e):
                for q in range(len(pos)):
                    Em("orth%s %s %s = refl" % (lnm, fin(c), fin(q)))
            if dim == 1:
                Em('hyp%s : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A%s c k) ⊗ (T%s k y z))) r → %d ≤ r' % (lnm, lnm, nm, lf['hb']))
                Em('hyp%s = line-bound≡ B%s A%s %d refl' % (lnm, nm, lnm, lf['hb']))
            Em('')
            leaf_terms.append('leaf %d %d A%s M%s M%s-inj orth%s %d %s ≤-refl' % (e, len(pos), anm, lnm, lnm, lnm, lf['hb'], hyp))
        Em('-- 树（与验证端的 DFS 逐条一致）')
        Em('tree%s : BT 13 %d 3 ω%s (Pos 3) (Out 3) T%s zero ε 13' % (nm, L, nm, nm))

        def build(path, max_idx):
            for k, lf in enumerate(leaves):
                if lf['path'] == tuple(path):
                    return '⟨leaf %d⟩' % k
            cases = []
            for i in range(13):
                if i <= max_idx:
                    cases.append('%s h → %s' % (fin(i), build(path + [i], i)))
                else:
                    cases.append('%s h → ⊥-elim (idx-absurd %d %d %s h)' % (fin(i), max_idx + 1, i, le(max_idx + 1)))
            ind = ' ' * (2 * len(path))
            return 'node (%s)\n%s  (λ {\n%s    %s\n%s   })' % (
                lt(len(path) + 1, L), ind, ind, ('\n%s    ; ' % ind).join(cases), ind)

        text = build([], 12)
        for k in range(len(leaves)):
            text = text.replace('⟨leaf %d⟩' % k, leaf_terms[k])
        Em('tree%s = %s' % (nm, text))
        Em('')
        Em('-- ★★ 轨道 %d 上的张量至少 %d 项' % (idx, L))
        Em('V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r' % (nm, nm, L))
        Em('V%s-bound r ρ = bt-sound ω%s (Pos 3) (Out 3) T%s fzero cov%s tree%s r (rank-ix B%s ρ)' % (nm, nm, nm, nm, nm, nm))
    text = '\n'.join(O) + '\n'
    open(OUT, 'w', encoding='utf-8').write(text)
    assert open(OUT, encoding='utf-8').read() == text
    print('M55(%s) → %d 行, %d 字节; 条目 %d, 叶子 %d（直线 %d, 平面 %d）, 内部节点 %d, 平面块 %d, 部分 mask 的条目 %d' % (
        MOD, text.count('\n'), len(text.encode('utf-8')), len(IDX), nleaf, nline, nleaf - nline, nnode, nblk, npart))
    for idx in IDX:
        E = entries[idx]
        pop = {}
        for lf in E['leaves']:
            pop[len(lf['pos'])] = pop.get(len(lf['pos']), 0) + 1
        print('轨道 %d: 界 %d, 叶子 %d（直线 %d）, 内部节点 %d, 平面块 %d, 最大深度 %d, popcount 分布 %s, 平面目标 %s' % (
            idx, E['L'], len(E['leaves']), sum(1 for lf in E['leaves'] if lf['dim'] == 1), E['nodes'], len(E['blocks']),
            max(len(lf['path']) for lf in E['leaves']), dict(sorted(pop.items())), sorted({b['tgt'] for b in E['blocks']})))


if __name__ == '__main__':
    main()
