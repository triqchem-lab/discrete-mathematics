#!/usr/bin/env python3
# 生成 M51: 证书里 d = 2 的 6 条 backtracking 条目（轨道 8 / 11 / 13 / 14 / 16 / 17）的回溯树, 建在 M49 的一般树上。
# 用法: gen_m51.py <仓库根> <输出路径>。数据由 GF(3) 线代与证书重放算出; 闭项由内核归约核对。
import itertools
import os
import sys

ROOT = sys.argv[1]
OUT = sys.argv[2]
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
D2 = sorted(o['index'] for o in ORBITS if 9 - len(o['r']) == 2 and o['kind'] == 'backtracking')
assert D2 == [8, 11, 13, 14, 16, 17], D2

SUB = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')


def sub(n):
    return str(n).translate(SUB)


def fin(k):
    return 'fzero' if k == 0 else '(fsuc ' * k + 'fzero' + ')' * k


def trit(v):
    return ('T₀', 'T₁', 'T₂')[v]


def ip(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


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


def entry(idx):
    o = BY[idx]
    B = lin3.nullspace(o['r9'], 9)
    assert len(B) == 2
    minimal = F.build_minimal_fq(o['r'])
    assert len(minimal) == 4
    M9 = [tuple(F.digit(v, k) for k in range(9)) for v in minimal]
    W = [tuple(ip(b, m) for b in B) for m in M9]            # 候选限制到 V 上的泛函
    assert all(any(w) for w in W) and len({lin3.canonical(w) for w in W}) == 4
    # 覆盖表
    cov = {}
    for a in itertools.product(range(3), repeat=2):
        if not any(a):
            continue
        hit = [i for i, w in enumerate(W) if lin3.canonical(w) == lin3.canonical(a)]
        assert len(hit) == 1
        fz = next(k for k in range(2) if a[k])
        mu = a[fz] * lin3.INV[W[hit[0]][fz]] % 3
        assert tuple(mu * W[hit[0]][k] % 3 for k in range(2)) == a
        cov[a] = (hit[0], mu)
    # 重放树
    pr = base.decode_proof(ARCHIVE[idx])
    sizes, masks = pr['sizes'], pr['masks']
    rows = list(o['r'])
    leaves = []
    nodes = 0
    state = {'pi': 0}

    def dfs(max_idx, path):
        nonlocal nodes
        p = state['pi']
        size = sizes[p]
        if len(path) == size:
            mask = masks[p]
            ext = rows + [minimal[path[i]] for i in range(len(path)) if (mask >> i) & 1]
            tgt = INDEX_OF[tuple(F.canonical_from_witness_fq(ext, pr['queries'][p], pr['stores'][p]))]
            leaves.append((tuple(path), mask, tgt['index'], tgt['kind'], tgt['rank_lower_bound']))
            state['pi'] += 1
            return
        nodes += 1
        assert len(path) < o['rank_lower_bound'] - 1
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(3, [])
    assert state['pi'] == len(sizes)
    return dict(o=o, B=B, W=W, cov=cov, leaves=leaves, nodes=nodes, L=o['rank_lower_bound'], M9=M9)


def path_lit(path):
    t = 'ε'
    for i in path:
        t = '(%s ▷ %s)' % (t, fin(i))
    return t


def main():
    O = []
    Em = O.append
    entries = {idx: entry(idx) for idx in D2}
    nleaf = sum(len(E['leaves']) for E in entries.values())
    nnodes = sum(E['nodes'] for E in entries.values())
    npart = sum(1 for E in entries.values() if any(bin(m).count('1') != len(p) for (p, m, _, _, _) in E['leaves']))
    bounds = {idx: entries[idx]['L'] for idx in D2}
    Em(r'''{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3
-- M51: 证书里 d = 2 的 6 条 backtracking 条目进内核 —— 建在 M49 的一般回溯树上（2026-11-29 登记; 立项书 F-T8a）。
--
-- 数学背景
--   d = 2（7 条约束的零空间, 平面）共有 14 条: flatten 7、forced 1（轨道 5, M41）、backtracking 6。本件做这 6 条:
--   轨道 %s, 界分别是 %s。合计 %d 片叶子、%d 个内部节点; 其中 %d 条的树有叶子只选路径的一部分（一般 mask）。
--   · 每条的 V 是 2 维, 候选 4 条 = V 的 4 个类。证书的「极小约束」是 V^⊥ 的陪集代表, 起作用的是它限制到 V 上的泛函
--     ⟨B_k, m_i⟩（M48 / PROVEN §三十三 的纠正）。
--   · 叶子全是指向直线的: 证书里是三个直线轨道（界 3、6、9 = 3·rk）。内核里不搬运: 叶子的直线子空间直接写成根坐标下的
--     基 A（1 × 2）, 界由 M50 的 ★ line-bound≡ 给出（任何直线上都成立, 与坐标无关）。
--   · 树的形状（哪些节点是叶子、每片叶子的 mask）取自 .btp 轨迹的重放, 与验证端的 DFS 逐条一致（oracle 壬）。
--   · 轨道 11 就是上一轮 M48 的那棵深度 7 的树; 这里改用 M49 的一般树重做, M47 / M48 随之退役。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 vec₂ / vec-ext₂ / all-zero₂ / tab-eq₂（两点查表小引理）;
--   · §2–§7 六个轨道: B、ω、cov、每片叶子的 A / M / M-inj / orth / hyp, tree, ★★ V-bound（至少 L 项）。
--
-- 诚实边界
--   · 只是 6 条条目; 叶子的界都是下界, 不是真实秩。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·suc≤-absurd·idx-absurd(TensorRankBacktrackGF3, M49) / line-bound≡(TensorRankLineGF3, M50) /
--   ix·rank-ix·pick₃(TensorRankLeafGF3, M45) / TB·par(Matrix3SubspaceGF3, M38) / RankLE(TensorRankIndexGF3, M22) /
--   δc(GF3Dim) / sumFin(GF3LaplacianN) / Mat₃(Matrix3DetGF3) / Pos·Out(TensorRankGF3) / ≤-refl·≤-pred(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 where

open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-pred; ≤-trans)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (Σ; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3

--------------------------------------------------------------------------------
-- §1 两点查表小引理
--------------------------------------------------------------------------------

vec₂ : Trit → Trit → Fin 2 → Trit
vec₂ x₀ x₁ fzero = x₀
vec₂ x₀ x₁ (fsuc fzero) = x₁

vec-ext₂ : ∀ (a : Fin 2 → Trit) (a₀ a₁ : Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ → ∀ (k : Fin 2) → (a k) ≡ (vec₂ a₀ a₁ k)
vec-ext₂ a a₀ a₁ e₀ e₁ fzero = e₀
vec-ext₂ a a₀ a₁ e₀ e₁ (fsuc fzero) = e₁

all-zero₂ : ∀ (a : Fin 2 → Trit) → (a fzero) ≡ T₀ → (a (fsuc fzero)) ≡ T₀ → ∀ (k : Fin 2) → (a k) ≡ T₀
all-zero₂ a e₀ e₁ fzero = e₀
all-zero₂ a e₀ e₁ (fsuc fzero) = e₁

tab-eq₂ : ∀ (a₀ a₁ μ : Trit) (w : Fin 2 → Trit) → (a₀ ≡ (μ ⊗ (w fzero))) → (a₁ ≡ (μ ⊗ (w (fsuc fzero)))) →
  ∀ (k : Fin 2) → (vec₂ a₀ a₁ k) ≡ (μ ⊗ (w k))
tab-eq₂ a₀ a₁ μ w e₀ e₁ fzero = e₀
tab-eq₂ a₀ a₁ μ w e₀ e₁ (fsuc fzero) = e₁
''' % (', '.join(str(i) for i in D2), ', '.join(str(bounds[i]) for i in D2), nleaf, nnodes, npart))
    for n, idx in enumerate(D2, 2):
        E = entries[idx]
        nm = sub(idx)
        B, W, L = E['B'], E['W'], E['L']
        leaves = E['leaves']
        leaf_terms = []
        Em('')
        Em('--------------------------------------------------------------------------------')
        Em('-- §%d 轨道 %d: %s, 界 %d' % (n, idx, ', '.join(''.join(map(str, b)) for b in B), L))
        Em('--------------------------------------------------------------------------------')
        Em('')
        Em('B%s : Fin 2 → Mat₃' % nm)
        for k in range(2):
            Em('B%s %s i j = %s' % (nm, fin(k), mat_lit(B[k])))
        Em('')
        Em('T%s : Fin 2 → Pos 3 → Out 3 → Trit' % nm)
        Em('T%s = ix B%s' % (nm, nm))
        Em('')
        Em('-- 四条候选限制到 V 上的泛函: %s' % ', '.join(str(tuple(w)) for w in W))
        Em('ω%s : Fin 4 → Fin 2 → Trit' % nm)
        for i in range(4):
            Em('ω%s %s = vec₂ %s %s' % (nm, fin(i), trit(W[i][0]), trit(W[i][1])))
        Em('')
        Em('-- 覆盖表: 8 个非零向量各自与哪条候选成比例')
        Em('go%s : (a₀ a₁ : Trit) → ∀ (a : Fin 2 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →' % nm)
        Em('  Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω%s i k))))' % nm)
        Em('go%s T₀ T₀ a e₀ e₁ (k , hk) = ⊥-elim (hk (all-zero₂ a e₀ e₁ k))' % nm)
        for a in itertools.product(range(3), repeat=2):
            if not any(a):
                continue
            i, mu = E['cov'][a]
            Em('go%s %s %s a e₀ e₁ _ = (%s , %s , λ k → trans (vec-ext₂ a %s %s e₀ e₁ k) (tab-eq₂ %s %s %s (ω%s %s) refl refl k))' % (
                nm, trit(a[0]), trit(a[1]), fin(i), trit(mu), trit(a[0]), trit(a[1]), trit(a[0]), trit(a[1]), trit(mu), nm, fin(i)))
        Em('')
        Em('cov%s : ∀ (a : Fin 2 → Trit) → Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω%s i k))))' % (nm, nm))
        Em('cov%s a (k , hk) = go%s (a fzero) (a (fsuc fzero)) a refl refl (k , hk)' % (nm, nm))
        Em('')
        Em('-- 叶子（%d 片）: 路径、mask 选中的格、直线在 V 的基上的坐标 h、直线上的矩阵 M = h₀·B₀ + h₁·B₁ 的秩、界 = 3·秩' % len(leaves))
        Em('-- （证书里叶子的目标轨道与界一并写在注释里; 内核只用到 A 与 hyp）')
        for k, (p, mask, tgt, kind, hb) in enumerate(leaves):
            pos = [q for q in range(len(p)) if (mask >> q) & 1]
            assert pos and pos[-1] == len(p) - 1
            rowsN = [W[p[q]] for q in pos]
            ns = lin3.nullspace(rowsN, 2)
            assert len(ns) == 1, (idx, k, pos, ns)
            h = ns[0]
            vec9 = tuple(sum(h[j] * B[j][t] for j in range(2)) % 3 for t in range(9))
            M = [[vec9[3 * r + c] for c in range(3)] for r in range(3)]
            rk = lin3.rank(M, 3)
            assert 3 * rk == hb, (idx, k, tgt, kind, hb, rk)
            # 与证书的叶子子空间比较
            ext9 = E['o']['r9'] + [E['M9'][p[q]] for q in pos]
            ns9 = lin3.nullspace(ext9, 9)
            assert len(ns9) == 1 and lin3.canonical(ns9[0]) == lin3.canonical(vec9), (idx, k)
            lnm = '%sₗ%d' % (nm, k)
            Em('--   叶子 %d: 路径 %s, mask 选第 %s 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 %s; popcount %d）, h = %s, rk(M) = %d → 界 %d; 证书: 轨道 %d（%s, %d）' % (
                k, p, pos, [len(p) - 1 - q for q in pos], len(pos), tuple(h), rk, hb, tgt, kind, hb))
            Em('A%s : Fin 1 → Fin 2 → Trit' % lnm)
            Em('A%s fzero %s = %s' % (lnm, 'fzero', trit(h[0])))
            Em('A%s fzero (fsuc fzero) = %s' % (lnm, trit(h[1])))
            Em('')
            Em('M%s : Fin %d → Fin %d' % (lnm, len(pos), len(p)))
            for q, posq in enumerate(pos):
                # 内核里 path-nth 从最新的一格数起（0 = 最新）, 证书的 mask 从最早的一格数起
                Em('M%s %s = %s' % (lnm, fin(q), fin(len(p) - 1 - posq)))
            Em('')
            Em('M%s-inj : ∀ q q′ → M%s q ≡ M%s q′ → q ≡ q′' % (lnm, lnm, lnm))
            for q in range(len(pos)):
                for q2 in range(len(pos)):
                    if q == q2:
                        Em('M%s-inj %s %s refl = refl' % (lnm, fin(q), fin(q2)))
                    else:
                        Em('M%s-inj %s %s ()' % (lnm, fin(q), fin(q2)))
            Em('')
            Em("orth%s : ∀ (c : Fin 1) (q : Fin %d) → sumFin (λ k → (A%s c k) ⊗ (ω%s (path-nth %s (M%s q)) k)) ≡ T₀" % (
                lnm, len(pos), lnm, nm, path_lit(p), lnm))
            for q in range(len(pos)):
                Em("orth%s fzero %s = refl" % (lnm, fin(q)))
            Em('')
            Em('hyp%s : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A%s c k) ⊗ (T%s k y z))) r → %d ≤ r' % (lnm, lnm, nm, hb))
            Em('hyp%s = line-bound≡ B%s A%s %d refl' % (lnm, nm, lnm, hb))
            Em('')
            leaf_terms.append('leaf 1 %d A%s M%s M%s-inj orth%s %d hyp%s ≤-refl' % (len(pos), lnm, lnm, lnm, lnm, hb, lnm))
        Em('-- 树（与验证端的 DFS 逐条一致）')
        Em('tree%s : BT 4 %d 2 ω%s (Pos 3) (Out 3) T%s zero ε 4' % (nm, L, nm, nm))
        # 生成树
        def build(path, max_idx):
            for k, (pp, mask, tgt, kind, hb) in enumerate(leaves):
                if pp == tuple(path):
                    return '⟨leaf %d⟩' % k
            cases = []
            for i in range(4):
                if i <= max_idx:
                    cases.append('%s h → %s' % (fin(i), build(path + [i], i)))
                else:
                    cases.append('%s h → ⊥-elim (idx-absurd %d %d %s h)' % (fin(i), max_idx + 1, i, le(max_idx + 1)))
            ind = ' ' * (2 * len(path))
            return 'node (%s)\n%s  (λ {\n%s    %s\n%s   })' % (
                lt(len(path) + 1, L), ind, ind, ('\n%s    ; ' % ind).join(cases), ind)
        text = build([], 3)
        for k in range(len(leaves)):
            text = text.replace('⟨leaf %d⟩' % k, leaf_terms[k])
        Em('tree%s = %s' % (nm, text))
        Em('')
        Em('-- ★★ 轨道 %d 上的张量至少 %d 项' % (idx, L))
        Em('V%s-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r' % (nm, nm, L))
        Em('V%s-bound r ρ = bt-sound ω%s (Pos 3) (Out 3) T%s fzero cov%s tree%s r (rank-ix B%s ρ)' % (nm, nm, nm, nm, nm, nm))
    text = '\n'.join(O) + '\n'
    open(OUT, 'w', encoding='utf-8').write(text)
    assert open(OUT, encoding='utf-8').read() == text
    print('M51 → %d 行, %d 字节; 叶子 %d, 内部节点 %d, 部分 mask 的条目 %d' % (text.count('\n'), len(text.encode('utf-8')), nleaf, nnodes, npart))
    for idx in D2:
        E = entries[idx]
        print('轨道 %d: 界 %d, 约束 %d, 候选泛函 %s, 叶子 %d, 内部节点 %d, 最大深度 %d, 最大 popcount %d' % (
            idx, E['L'], len(E['o']['r']), [tuple(w) for w in E['W']], len(E['leaves']), E['nodes'],
            max(len(p) for (p, _, _, _, _) in E['leaves']), max(bin(m).count('1') for (_, m, _, _, _) in E['leaves'])))


if __name__ == '__main__':
    main()
