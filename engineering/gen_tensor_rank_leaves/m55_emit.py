#!/usr/bin/env python3
# M55 的输出部分（数据来自 gen_m55.py）。
import itertools
import os


DONE_ELSEWHERE = {28: 'M46', 63: 'M46'}      # 已在 TensorRankLeaves3GF3 里（深度 1 的树）


LIGHT_MOD = 'TensorRankLeaves3TreeGF3'      # 轻条目模块（M55）; 重条目一条一个分册: TensorRankLeaves3Heavy<轨道>GF3
DONE_ELSEWHERE = {28: 'M46', 63: 'M46'}      # 已在 TensorRankLeaves3GF3 里（深度 1 的树）
LIGHT_LIMIT = 61                             # 「轻条目」= 叶子数 ≤ 61（程序数的, 不凭印象: 第一版凭印象列清单漏了 3 条）
HEAVY_CAP = 1000                             # 重条目分册里一个模块最多装多少片叶子（编译峰值内存 ≈ 2.4 MB/片 + 底数）


def nat(k):
    """ℕ 的字面量, 写成带括号的 suc 嵌套"""
    return 'zero' if k == 0 else '(suc %s)' % nat(k - 1)
LIGHT_IDX = (23, 24, 25, 27, 29, 30, 31, 64, 67, 100, 101, 33, 37, 38, 51, 71, 73, 79)
HEAVY_IDX = (32, 35, 36, 39, 40, 41, 43, 44, 45, 49, 50, 55, 58, 60, 65, 69, 70, 88)
_ALL = set(LIGHT_IDX) | set(HEAVY_IDX) | set(DONE_ELSEWHERE)
assert len(LIGHT_IDX) == 18 and len(HEAVY_IDX) == 18 and not (set(LIGHT_IDX) & set(HEAVY_IDX)) \
    and not ((set(LIGHT_IDX) | set(HEAVY_IDX)) & set(DONE_ELSEWHERE)) and len(_ALL) == 38


def emit(entries, OUT, MOD, IDX, PLANE, sub, fin, trit, md, mv, mat_lit, lt, path_lit, X5, Y5, canon5):
    O = []
    Em = O.append
    mode = 'heavy' if MOD.startswith('TensorRankLeaves3Heavy') else 'light'
    # 预先决定每个块用哪种写法: 逐片写 orth 子句, 还是共用一张按候选编号查的表（M49 的 ★ leaf′）; 两种写法的字节数都估一下, 取小的
    for E in entries.values():
        for bk in E['blocks']:
            ms = [len(lf['pos']) for lf in E['leaves'] if lf['dim'] == 2 and lf['blk'] == bk['id']]
            bk['cands'] = sorted({lf['path'][q] for lf in E['leaves'] if lf['dim'] == 2 and lf['blk'] == bk['id'] for q in lf['pos']})
            bk['ms'] = ms
            bk['use_table'] = (170 * len(bk['cands']) + 560 + sum(280 + 25 * m for m in ms)
                               < sum(260 + 100 * m for m in ms))
    nleaf = sum(len(E['leaves']) for E in entries.values())
    nline = sum(1 for E in entries.values() for lf in E['leaves'] if lf['dim'] == 1)
    nblk = sum(len(E['blocks']) for E in entries.values())
    nnode = sum(E['nodes'] for E in entries.values())
    npart = sum(1 for E in entries.values() if any(bin(lf['mask']).count('1') != len(lf['path']) for lf in E['leaves']))
    tgts = sorted({(b['tgt'], b['kind'], b['hb']) for E in entries.values() for b in E['blocks']})
    nT = sum(1 for E in entries.values() for b in E['blocks'] if b['q_t'])
    nold = sum(1 for E in entries.values() for b in E['blocks'] if b['old-fails'])
    ntab = {m: sum(1 for E in entries.values() for lf in E['leaves'] if len(lf['pos']) == m) for m in range(1, 13)}
    nbig = max(len(E['leaves']) for E in entries.values())
    assert not (set(IDX) & set(DONE_ELSEWHERE)), '这些轨道已在别的模块里'
    # 轻条目模块的清单必须恰是 LIGHT_IDX（2026-11-29 由程序按叶子数数出: 叶子数 ≤ 61 的 20 条去掉 M46 的 2 条）;
    # 测试 test_d3_coverage 逐条核对 38 条里的每一条恰在 M46 / 轻条目 / 重条目之一
    if mode == 'light':
        assert sorted(IDX) == sorted(LIGHT_IDX), (sorted(IDX), LIGHT_IDX)
        assert all(len(entries[i]['leaves']) <= LIGHT_LIMIT for i in IDX)
    else:
        assert IDX[0] in HEAVY_IDX and len(entries[IDX[0]]['leaves']) > LIGHT_LIMIT
    tgt_names = ' / '.join(sorted({'B%s·V%s-bound(%s)' % (sub(t[0]), sub(t[0]), PLANE[t[0]]) for t in tgts}))
    tgt_list = '; '.join('轨道 %d（%s, %d）' % t for t in tgts)
    if mode == 'light':
        Em(r'''{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.%s
-- M55: 证书里 d = 3 的 backtracking 轻条目进内核 —— 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b）。
--
-- 数学背景
--   d = 3（6 条约束的零空间）的 backtracking 条目共 38 条: 轨道 28、63 已在 M46（深度 1 的树）;
--   叶子数 ≤ %d 的一共 20 条, 去掉那 2 条是 18 条, 全在本件: 轨道 %s, 界分别是 %s。
--   （更正 2026-11-29: 本件第一版只有 15 条, 漏了轨道 31 / 64 / 67——候选清单是凭印象列的; 现在清单由程序按叶子数给出。）
--   合计 %d 片叶子（直线 %d、平面 %d）、%d 个内部节点、%d 个平面块（每条恰 13 个 = V 的 13 个超平面, 按叶子子空间去重）;
--   %d 条的树有叶子只选路径的一部分（一般 mask）; mask 的格数分布 %s。
--   · 候选 13 条 = V 的 13 个类。证书的「极小约束」是 V^⊥ 的陪集代表, 起作用的是它限制到 V 上的泛函 ⟨B_k, m_i⟩。
--   · 树的形状（哪些节点是叶子、每片叶子的 mask）取自 .btp 轨迹的重放, 与验证端的 DFS 逐条一致。
--     节点用 M49 的 ★ upto: 只写真实的孩子; mask 用 M49 的 tab₁ / tab₂ / tab₃ 与它们的单射引理（格数 ≥ 4 的叶子逐片写）;
--     平面叶子用 M49 的 ★ leaf′: 同一块的叶子共用一张按候选编号查的正交性表, 每片叶子只给「格 → 候选编号」（按块择短）。
--   · 直线叶子: 不搬运, 界由 M50 的 ★ line-bound≡ 给出（任何直线上都成立）。
--   · 平面叶子: 证书给每片叶子存了见证 (q_l, q_t, s_r), 满足叶子子空间 W = {(q_lᵀ·N·s_r⁻ᵀ)^(ᵀ) : N ∈ V′}（V′ 是目标轨道的规范子空间）。
--     每块给出 L = q_lᵀ、R = s_r⁻ᵀ 与它们的逆 L̂、R̂, 令 C_k = L·B′_k·R（有转置的 %d 个块取转置）, A 是 C 在 V 的基上的坐标;
--     两条闭项矩阵等式 eqA（Σ_l A k l ⊗ B l ≡ C k）与 eqB（L̂·C_k·R̂ ≡ B′_k, 同时核对 L̂、R̂ 确是逆）由内核归约核对,
--     再由 M54 的 ★★ transport-mat（有转置: transport-matᵀ）搬到规范平面。同一个叶子子空间的多片叶子共用一个块（见证取第一片的）。
--     目标平面: %s。其中 %d 个块上第一版的错误公式（见 M54 头部）被数值核对否掉。
--   · 目标轨道 5 在库里的基（M41 的 B₅）不是证书规范代表的零空间基: 落到规范基 Bc₅ 之后再搬一次（§1 的 X₅、Y₅）才得到 B₅。
--     轨道 5 的那几件（Bc₅、X₅、Y₅、eqBc₅）定义在本件, 重条目分册从这里 import。
--   · 其余 18 条（叶子数 133–2663）做法完全相同, 一条一个模块: TensorRankLeaves3Heavy<轨道>GF3（同一个生成器）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   每个轨道: B、ω、cov、平面块的 L / R / L̂ / R̂ / C / A / eqA / eqB / hyp, 每片叶子的 A / M / orth（/ hyp）, tree, ★★ V-bound（至少 L 项）。
--
-- 诚实边界
--   · 只是 %d 条轻条目: 38 条里 2 条在 M46、18 条在此、18 条在重条目分册; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd·upto·leaf′·tab₁·tab₂·tab₃·tab₁-inj·tab₂-inj·tab₃-inj(TensorRankBacktrackGF3, M49) /
--   line-bound≡(TensorRankLineGF3, M50) /
--   transport-mat·transport-matᵀ·leaf-coef·to-basis·mm₃·tr₃(TensorRankTransportGF3, M54) /
--   ix·rank-ix·vec-ext·all-zero·tab-eq(TensorRankLeafGF3, M45) / vec₃(TensorRankLadermanPiecesGF3) / TB·par(Matrix3SubspaceGF3, M38) /
--   RankLE(TensorRankIndexGF3, M22) / δc(GF3Dim) / sumFin(GF3LaplacianN) / Pos·Out(TensorRankGF3) / ≤-refl(stdlib) /
--   %s。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.%s where

open import Data.Nat using (ℕ; zero; suc; _≤_; _+_; z≤n; s≤s)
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
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
@@TARGETS@@
''' % (MOD, LIGHT_LIMIT, ', '.join(str(i) for i in IDX), ', '.join(str(entries[i]['L']) for i in IDX),
       nleaf, nline, nleaf - nline, nnode, nblk, npart, {m: v for m, v in ntab.items() if v}, nT,
       tgt_list, nold, len(IDX), tgt_names, MOD))
    else:
        assert len(IDX) == 1, '重条目分册一条一个模块'
        idx0 = IDX[0]
        E0 = entries[idx0]
        nshared = sum(1 for E in entries.values() for b in E['blocks'] if b.get('use_table'))
        base = 'TensorRankLeaves3Heavy%d' % idx0
        if nleaf <= HEAVY_CAP:
            STRUCT = ('%d 片叶子, 不超过 %d, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V%s-bound 都在这里。'
                      % (nleaf, HEAVY_CAP, sub(idx0)))
            MEMTXT = '叶子少的条目一个模块就够了, 峰值不大（读数见 PROVEN §三十九）。'
        else:
            STRUCT = ('%d 片叶子, 超过 %d, 拆成三类模块 —— 共享数据（%sDataGF3: 基、候选、覆盖表、平面块的四个矩阵、矩阵等式、'
                      '正交性表与引理 hyp）, 树（%sPart<k>GF3: 每个模块不超过 %d 片叶子, 这片子树的叶子的定义也在这里）, '
                      '主模块（本件: 把各部分接回去, 给出 V%s-bound）。' % (nleaf, HEAVY_CAP, base, base, HEAVY_CAP, sub(idx0)))
            MEMTXT = '不拆的话这一条的峰值太大; 全库门禁默认 8 路并行, 拆开后每个模块的峰值才降得下来（读数见 PROVEN §三十九）。'
        Em(r'''{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.%s
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 %d, 界 %d）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: %d 片叶子（直线 %d、平面 %d）、%d 个内部节点、%d 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 %d 个）;
--   树里%s叶子只选路径的一部分（一般 mask）; mask 的格数分布 %s; %d 个块用共用的正交性表, 其余逐片写。
--   目标平面: %s。
--   模块的组织: %s
--   理由是编译的峰值内存: %s
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V%s-bound: 轨道 %d 上的张量至少 %d 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（@@NLINES@@ 行）, 不打算手读; 要读的话从 V%s-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.%s where

open import Data.Nat using (ℕ; zero; suc; _≤_; _+_; z≤n; s≤s)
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
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3TreeGF3 using (Bc₅; X₅; Y₅; eqBc₅)
@@TARGETS@@
''' % (MOD, idx0, E0['L'], nleaf, nline, nleaf - nline, nnode, nblk, nT, '有' if npart else '没有',
       {m: v for m, v in ntab.items() if v}, nshared, tgt_list, STRUCT, MEMTXT, sub(idx0), idx0, E0['L'], sub(idx0), MOD))
    O[-1] = O[-1].replace('@@TARGETS@@', '\n'.join(
        'open import Sovereign.Algebra.LinearAlgebra.%s using (B%s; V%s-bound)' % (PLANE[t[0]], sub(t[0]), sub(t[0])) for t in tgts))

    def mask_term(pos, n):
        """mask M 与单射证明的 Agda 项。格数 ≤ 3: tab₁ / tab₂ / tab₃ + 通用引理; ≥ 4: 返回 (None, None), 由调用方逐片写子句。"""
        cells = [fin(n - 1 - q) for q in pos]
        if len(pos) == 1:
            return 'tab₁ %s' % cells[0], 'tab₁-inj %s' % cells[0]
        if len(pos) == 2:
            return 'tab₂ %s %s' % tuple(cells), 'tab₂-inj %s %s (λ ())' % tuple(cells)
        if len(pos) == 3:
            return 'tab₃ %s %s %s' % tuple(cells), 'tab₃-inj %s %s %s (λ ()) (λ ()) (λ ())' % tuple(cells)
        return None, None

    use5 = mode == 'light' and any(b['tgt'] == 5 for E in entries.values() for b in E['blocks'])
    if use5:
        Em('')
        Em('--------------------------------------------------------------------------------')
        Em('-- §1 轨道 5 的规范基与库基')
        Em('--------------------------------------------------------------------------------')
        Em('')
        Em('-- 证书里轨道 5 的规范代表（约束的零空间基）: %s' % '; '.join(''.join(map(str, b)) for b in canon5))
        Em('Bc₅ : Fin 2 → Mat₃')
        for k in range(2):
            Em('Bc₅ %s i j = %s' % (fin(k), mat_lit(canon5[k])))
        Em('')
        Em('-- M41 的 B₅ = span{E₁₂ + 2E₂₁, E₂₂} 与规范基 span{2E₁₂ + E₂₁, E₂₂} 是同一个平面的两组基: 左乘、右乘 diag(1, 2, 1) 就得到它')
        Em('X₅ : Mat₃')
        Em('X₅ i j = %s' % mat_lit(tuple(X5[i][j] for i in range(3) for j in range(3))))
        Em('Y₅ : Mat₃')
        Em('Y₅ i j = %s' % mat_lit(tuple(Y5[i][j] for i in range(3) for j in range(3))))
        Em('eqBc₅ : ∀ k i j → (mm₃ (mm₃ X₅ (Bc₅ k)) Y₅) i j ≡ (B₅ k i j)')
        for k in range(2):
            for i in range(3):
                for j in range(3):
                    Em('eqBc₅ %s %s %s = refl' % (fin(k), fin(i), fin(j)))
        Em('')
    atoms = {}                                               # 重条目: 被拆出去的子树的根路径 → 它在子树模块里的名字
    parts_plan = []                                          # 重条目: 每个树模块装哪些子树
    for n, idx in enumerate(IDX, 1 if mode == 'heavy' else 2 + use5):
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
        Em('-- 平面块（%d 个; 叶子子空间去重后）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B′_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标' % len(blocks))
        for bk in blocks:
            bn = '%sₚ%d' % (nm, bk['id'])
            tp = sub(bk['tgt'])
            bp = 'Bc₅' if bk['tgt'] == 5 else 'B%s' % tp          # 搬运落点的基: 证书规范基（轨道 5 用 Bc₅）
            Em('--   块 %d: 目标轨道 %d（%s, 界 %d）, 见证 q_l = %s, q_t = %s, s_r = %s（%s）' % (
                bk['id'], bk['tgt'], bk['kind'], bk['hb'], ''.join(map(str, mv(md(bk['q_l'])))), ''.join(map(str, mv(md(bk['q_t'])))),
                ''.join(map(str, mv(md(bk['s_r'])))), '有转置' if bk['q_t'] else '无转置'))
            Em('L%s : Mat₃' % bn)
            Em('L%s i j = %s' % (bn, mat_lit(mv(bk['Lf']))))
            Em('R%s : Mat₃' % bn)
            Em('R%s i j = %s' % (bn, mat_lit(mv(bk['Rf']))))
            Em('L̂%s : Mat₃' % bn)
            Em('L̂%s i j = %s' % (bn, mat_lit(mv(bk['Li']))))
            Em('R̂%s : Mat₃' % bn)
            Em('R̂%s i j = %s' % (bn, mat_lit(mv(bk['Ri']))))
            Em('C%s : Fin 2 → Mat₃' % bn)
            Em('C%s k = %s' % (bn, ('(tr₃ (mm₃ L%s (mm₃ (%s k) R%s)))' if bk['q_t'] else '(mm₃ L%s (mm₃ (%s k) R%s))') % (bn, bp, bn)))
            Em('A%s : Fin 2 → Fin 3 → Trit' % bn)
            for k in range(2):
                Em('A%s %s = vec₃ %s %s %s' % (bn, fin(k), trit(bk['A'][k][0]), trit(bk['A'][k][1]), trit(bk['A'][k][2])))
            Em('eqA%s : ∀ k i j → sumFin (λ l → (A%s k l) ⊗ (B%s l i j)) ≡ (C%s k i j)' % (bn, bn, nm, bn))
            for k in range(2):
                for i in range(3):
                    for j in range(3):
                        Em('eqA%s %s %s %s = refl' % (bn, fin(k), fin(i), fin(j)))
            inner = '(tr₃ (C%s k))' % bn if bk['q_t'] else '(C%s k)' % bn
            Em('eqB%s : ∀ k i j → (mm₃ (mm₃ L̂%s %s) R̂%s) i j ≡ (%s k i j)' % (bn, bn, inner, bn, bp))
            for k in range(2):
                for i in range(3):
                    for j in range(3):
                        Em('eqB%s %s %s %s = refl' % (bn, fin(k), fin(i), fin(j)))
            thm = 'transport-matᵀ' if bk['q_t'] else 'transport-mat'
            Em('hyp%s : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A%s c k) ⊗ (T%s k y z))) r → %d ≤ r' % (bn, bn, nm, bk['hb']))
            src = '(to-basis C%s (leaf-coef B%s A%s C%s eqA%s ρ))' % (bn, nm, bn, bn, bn)
            src = '(%s C%s L̂%s R̂%s %s eqB%s %s)' % (thm, bn, bn, bn, bp, bn, src)
            if bk['tgt'] == 5:                                    # 再搬一次: 规范基 → M41 的基
                src = '(transport-mat Bc₅ X₅ Y₅ B₅ eqBc₅ (to-basis Bc₅ %s))' % src
            Em('hyp%s {r} ρ = V%s-bound r %s' % (bn, tp, src))
            Em('')
            # 同一块的叶子共用 A, 正交性只依赖候选编号: 一张按候选编号查的表（M49 的 ★ leaf′）, 不必逐片叶子写
            cands, ms = bk['cands'], bk['ms']
            assert cands
            if not bk['use_table']:
                Em('')
                continue
            Em('--   这一块的叶子用到的候选编号（升序）%s, 叶子 %d 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」' % (
                cands, len(ms)))
            Em('Sel%s : Fin %d → Fin 13' % (bn, len(cands)))
            for i, c in enumerate(cands):
                Em('Sel%s %s = %s' % (bn, fin(i), fin(c)))
            Em('o%s : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin %d) (λ q → Sel%s q ≡ i)) → sumFin (λ k → (A%s c k) ⊗ (ω%s i k)) ≡ T₀' % (
                bn, len(cands), bn, bn, nm))
            for c in range(2):
                for i in range(len(cands)):
                    Em('o%s %s .(Sel%s %s) (%s , refl) = refl' % (bn, fin(c), bn, fin(i), fin(i)))
            Em('')
            Em('-- 这一块的叶子构造器: 位置表 pos 与「格 → 编号」s 由叶子给, 其余（A、表、界、hyp）固定')
            Em('lf%s : ∀ {j : ℕ} {p : BPath 13 (suc j)} {b m : ℕ} (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) →' % bn)
            Em('  (s : Fin m → Fin %d) → (∀ q → path-nth p (pos q) ≡ Sel%s (s q)) → %d ≤ m + %d → BT 13 %d 3 ω%s (Pos 3) (Out 3) T%s (suc j) p b' % (
                len(cands), bn, L, bk['hb'], L, nm, nm))
            Em('lf%s pos pos-inj s pick h =' % bn)
            Em('  leaf′ A%s pos pos-inj (λ q → Sel%s (s q)) pick (λ c q → o%s c (Sel%s (s q)) (s q , refl)) %d hyp%s h' % (
                bn, bn, bn, bn, bk['hb'], bn))
            Em('')
        Em('-- 叶子（%d 片: 直线 %d、平面 %d）: 路径、mask 选中的格（证书从最早的一格数起; 内核的 path-nth 从最新数起, 所以格取 n−1−格）' % (
            len(leaves), sum(1 for lf in leaves if lf['dim'] == 1), sum(1 for lf in leaves if lf['dim'] == 2)))
        leaf_terms = []
        leaf_span = []                                          # 重条目: 第 k 片叶子的定义在 O 里的区间（拆模块时按子树归并）
        for k, lf in enumerate(leaves):
            sp0 = len(O)
            p, pos, dim = lf['path'], lf['pos'], lf['dim']
            m = len(p)
            lnm = '%sₗ%d' % (nm, k)
            Em('--   叶 %d: 路径 %s, 选格 %s, %s; 证书: 轨道 %d（%s, %d）' % (
                k, '(' + ', '.join(map(str, p)) + ')' if p else 'ε', '[' + ', '.join(map(str, pos)) + ']',
                '直线, 基 A' if dim == 1 else '平面, 块 %d' % lf['blk'], lf['tgt'], lf['kind'], lf['hb']))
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
            mterm, inj = mask_term(pos, m)
            need = mterm is None
            if need:
                Em('M%s : Fin %d → Fin %d' % (lnm, len(pos), m))
                for q, posq in enumerate(pos):
                    Em('M%s %s = %s' % (lnm, fin(q), fin(m - 1 - posq)))
                mterm = 'M' + lnm
            if dim == 1 or not blocks[lf['blk']]['use_table']:
                Em("orth%s : ∀ (c : Fin %d) (q : Fin %d) → sumFin (λ k → (A%s c k) ⊗ (ω%s (path-nth %s (%s q)) k)) ≡ T₀" % (
                    lnm, e, len(pos), anm, nm, path_lit(p), mterm))
                for c in range(e):
                    for q in range(len(pos)):
                        Em("orth%s %s %s = refl" % (lnm, fin(c), fin(q)))
            else:
                cands = blocks[lf['blk']]['cands']
                snm = 's' + lnm
                selidx = [cands.index(p[posq]) for posq in pos]          # 第 q 个格（从最早数起）上的候选编号在表里的位置
                Em('--   格 → 编号: %s' % selidx)
                Em('%s : Fin %d → Fin %d' % (snm, len(pos), len(cands)))
                Em('%s = (λ { %s })' % (snm, ' ; '.join('%s → %s' % (fin(q), fin(c)) for q, c in enumerate(selidx))))
            if need:
                Em('M%s-inj : ∀ q q′ → M%s q ≡ M%s q′ → q ≡ q′' % (lnm, lnm, lnm))
                for q in range(len(pos)):
                    for q2 in range(len(pos)):
                        Em('M%s-inj %s %s %s' % (lnm, fin(q), fin(q2), 'refl = refl' if q == q2 else '()'))
                inj = 'M%s-inj' % lnm
            if dim == 1:
                Em('hyp%s : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A%s c k) ⊗ (T%s k y z))) r → %d ≤ r' % (lnm, lnm, nm, lf['hb']))
                Em('hyp%s = line-bound≡ B%s A%s %d refl' % (lnm, nm, lnm, lf['hb']))
            Em('')
            if dim == 1 or not blocks[lf['blk']]['use_table']:
                leaf_terms.append('leaf %d %d A%s (%s) (%s) orth%s %d %s ≤-refl' % (e, len(pos), anm, mterm, inj, lnm, lf['hb'], hyp))
            else:
                bn = '%sₚ%d' % (nm, lf['blk'])
                pick = '(λ { %s })' % ' ; '.join('%s → refl' % fin(q) for q in range(len(pos)))
                leaf_terms.append('(lf%s (%s) (%s) s%s %s ≤-refl)' % (bn, mterm, inj, lnm, pick))
            leaf_span.append((sp0, len(O)))
        Em('-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）')
        Em('tree%s : BT 13 %d 3 ω%s (Pos 3) (Out 3) T%s zero ε 13' % (nm, L, nm, nm))

        def node_term(path, ind):
            """路径 path（长度 ≥ 1）处的节点: 孩子表, 下标从大到小写（kids 的约定）"""
            m = path[-1]
            inner = ' ' * (ind + 3)
            kids_txt = ('\n' + inner + ', ').join(child_term(path + [i], ind + 3) for i in range(m, -1, -1))
            return 'upto %s\n%s  (%s\n%s  )' % (lt(len(path) + 1, L), ' ' * ind, kids_txt, ' ' * ind)

        def child_term(path, ind):
            if tuple(path) in atoms:                          # 重条目: 这棵子树在别的模块里
                return atoms[tuple(path)]
            for k, lf in enumerate(leaves):
                if lf['path'] == tuple(path):
                    return '⟨leaf %d⟩' % k
            return node_term(path, ind)

        def term_at(path, ind):
            for k, lf in enumerate(leaves):
                if lf['path'] == tuple(path):
                    return '⟨leaf %d⟩' % k
            return node_term(path, ind)

        if mode == 'heavy' and len(leaves) > HEAVY_CAP:
            # 拆树（只在叶子数超过 HEAVY_CAP 时）: 子树的叶子数 > HEAVY_CAP 就继续往下拆; 拆出来的子树按深度优先的次序贪心装进模块（每个模块 ≤ HEAVY_CAP 片）
            allp = [lf['path'] for lf in leaves]

            def cnt(prefix):
                return sum(1 for q in allp if q[:len(prefix)] == prefix)

            def split(prefix):
                if cnt(prefix) <= HEAVY_CAP:
                    return [prefix]
                out = []
                for i in range(prefix[-1] + 1):
                    if cnt(prefix + (i,)):
                        out += split(prefix + (i,))
                return out

            cand = [a for i in range(13) if cnt((i,)) for a in split((i,))]
            assert all(cnt(a) <= HEAVY_CAP for a in cand) and sum(cnt(a) for a in cand) == len(leaves)
            cur, load = [], 0
            for a in cand:
                if cur and load + cnt(a) > HEAVY_CAP:
                    parts_plan.append(cur)
                    cur, load = [], 0
                cur.append(a)
                load += cnt(a)
            if cur:
                parts_plan.append(cur)
            for k, grp in enumerate(parts_plan):
                for t, a in enumerate(grp):
                    atoms[a] = 'sub%sk%st%s' % (sub(idx), sub(k), sub(t))
        root_cases = ['%s h → %s' % (fin(i), child_term([i], 4)) for i in range(13)]
        text = 'node %s\n  (λ {\n    %s\n  })' % (lt(1, L), '\n  ; '.join(root_cases))
        for k in range(len(leaves)):
            text = text.replace('⟨leaf %d⟩' % k, leaf_terms[k])
        Em('tree%s = %s' % (nm, text))
        Em('')
        Em('-- ★★ 轨道 %d 上的张量至少 %d 项' % (idx, L))
        Em('V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r' % (nm, nm, L))
        Em('V%s-bound r ρ = bt-sound ω%s (Pos 3) (Out 3) T%s fzero cov%s tree%s r (rank-ix B%s ρ)' % (nm, nm, nm, nm, nm, nm))
    def write(path, text):
        open(path, 'w', encoding='utf-8').write(text)
        assert open(path, encoding='utf-8').read() == text

    if mode == 'heavy':
        comment, rest = O[0].split('\nmodule ', 1)
        imports = rest.split('\n')[1:]
        i0 = next(i for i, x in enumerate(O) if i > 1 and x.startswith('-- 树（与验证端的 DFS 逐条一致）'))
        iL = next(i for i, x in enumerate(O) if i > 1 and x.startswith('-- 叶子（'))
        assert iL < i0

        def module_text(head, mod, extra, body):
            return (head + 'module Sovereign.Algebra.LinearAlgebra.%s where\n' % mod + '\n'.join(imports) + '\n'
                    + ''.join('open import Sovereign.Algebra.LinearAlgebra.%s\n' % m for m in extra) + '\n' + '\n'.join(body) + '\n')

        nlines = lambda xs: sum(x.count('\n') for x in xs) + len(xs)      # noqa: E731
        if nleaf <= HEAVY_CAP:
            # 不拆: 一个模块, 写法与轻条目相同
            text = comment.replace('@@NLINES@@', str(nlines(O[2:]) + len(imports) + 3)) + '\nmodule Sovereign.Algebra.LinearAlgebra.%s where\n' % MOD \
                + '\n'.join(imports) + '\n' + '\n'.join(O[2:]) + '\n'
            assert '@@' not in text
            write(OUT, text)
            print('M55 重条目分册 %d: 单模块 %s（%d 行, %d 片叶子, %.2f MB）' % (idx0, MOD, text.count('\n'), nleaf, len(text.encode('utf-8')) / 1e6))
            return
        # 拆: 共享数据（没有叶子的定义）+ 树模块（各带自己那片叶子的定义）+ 主模块
        data_mod = base + 'DataGF3'
        data_head = ('{-# OPTIONS --rewriting --guardedness #-}\n\n'
                     '-- | Sovereign.Algebra.LinearAlgebra.%s\n'
                     '-- M55 重条目分册 %d 的共享数据: 基、候选、覆盖表、平面块（搬运的四个矩阵与两条矩阵等式、正交性表与叶子构造器、引理 hyp）。\n'
                     '-- 做法见 TensorRankLeaves3TreeGF3（M55, 轻条目）; 生成器也是同一个。这里没有叶子的定义, 也没有树:\n'
                     '-- 树在 TensorRankLeaves3Heavy%dPart<k>GF3 的几个模块里（每片叶子的定义跟着它的子树走）,\n'
                     '-- 主模块 TensorRankLeaves3Heavy%dGF3 把它们接起来并给出 V%s-bound。拆开的理由是编译的峰值内存（PROVEN §三十九）。\n'
                     '--\n-- 0 postulate / 0 REWRITE 规则 / 0 洞\n' % (data_mod, idx0, idx0, idx0, sub(idx0)))
        write(OUT.replace(MOD + '.agda', data_mod + '.agda'), module_text(data_head, data_mod, [], O[2:iL]))
        sizes = []
        for k, grp in enumerate(parts_plan):
            lines = ['--------------------------------------------------------------------------------',
                     '-- 树的第 %d 部分: %d 片叶子, %d 棵子树。每片叶子的定义（A / M / orth / s）写在它所在的子树前面。' % (
                         k, sum(cnt(a) for a in grp), len(grp)),
                     '--------------------------------------------------------------------------------', '']
            for t, a in enumerate(grp):
                lines.append('-- 子树 %d: 路径 %s, %d 片叶子' % (t, '(' + ', '.join(map(str, a)) + ')', cnt(a)))
                for j, lf in enumerate(leaves):
                    if lf['path'][:len(a)] == tuple(a):
                        lines += O[leaf_span[j][0]:leaf_span[j][1]]
                nm_a = atoms[a]
                term = term_at(list(a), 2)
                for j in range(len(leaves)):
                    term = term.replace('⟨leaf %d⟩' % j, leaf_terms[j])
                assert '⟨leaf' not in term
                lines.append('%s : BT 13 %d 3 ω%s (Pos 3) (Out 3) T%s %s %s %s' % (
                    nm_a, L, sub(idx0), sub(idx0), nat(len(a)), path_lit(list(a)), nat(a[-1] + 1)))
                lines.append('%s = %s' % (nm_a, term))
                lines.append('')
            pmod = base + 'Part%dGF3' % k
            phead = ('{-# OPTIONS --rewriting --guardedness #-}\n\n'
                     '-- | Sovereign.Algebra.LinearAlgebra.%s\n'
                     '-- M55 重条目分册 %d 的树的第 %d 部分（%d 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。\n'
                     '-- 共享数据在 %s; 主模块 TensorRankLeaves3Heavy%dGF3 把各部分接回去并给出 V%s-bound。\n'
                     '-- 这里只有这片子树的叶子的定义与子树本身（M49 的 ★ upto / leaf′ / leaf）。\n'
                     '--\n-- 0 postulate / 0 REWRITE 规则 / 0 洞\n'
                     % (pmod, idx0, k, sum(cnt(a) for a in grp), data_mod, idx0, sub(idx0)))
            write(OUT.replace(MOD + '.agda', pmod + '.agda'), module_text(phead, pmod, [data_mod], lines))
            sizes.append((pmod, sum(cnt(a) for a in grp)))
        text = comment.replace('@@NLINES@@', str(nlines(O[i0:]) + len(imports) + len(sizes) + 4)) \
            + '\nmodule Sovereign.Algebra.LinearAlgebra.%s where\n' % MOD \
            + '\n'.join(imports) + '\nopen import Sovereign.Algebra.LinearAlgebra.%s\n' % data_mod \
            + '\n'.join('open import Sovereign.Algebra.LinearAlgebra.%s' % pm for pm, _ in sizes) \
            + '\n' + '\n'.join(O[i0:]) + '\n'
        assert '@@' not in text
        write(OUT, text)
        allb = [os.path.getsize(OUT)] + [os.path.getsize(OUT.replace(MOD + '.agda', m + '.agda')) for m in [data_mod] + [pm for pm, _ in sizes]]
        print('M55 重条目分册 %d: 共享数据 %s（%d 行）+ 树 %d 个模块（叶子 %s）+ 主模块 %s（%d 行）; 合计 %.2f MB' % (
            idx0, data_mod, nlines(O[2:iL]) + len(imports) + 10, len(sizes), [n for _, n in sizes], MOD, text.count('\n'), sum(allb) / 1e6))
        return
    text = '\n'.join(O) + '\n'
    text = text.replace('@@NLINES@@', str(text.count('\n') - text.count('\n', 0, text.index('\n') + 1) + 1))
    assert '@@' not in text
    write(OUT, text)
    nb = len(text.encode('utf-8'))
    print('M55(%s) → %d 行, %d 字节 (%.2f MB); 条目 %d, 叶子 %d（直线 %d, 平面 %d）, 内部节点 %d, 平面块 %d（有转置 %d, 旧公式被否 %d）, 部分 mask 的条目 %d' % (
        MOD, text.count('\n'), nb, nb / 1e6, len(IDX), nleaf, nline, nleaf - nline, nnode, nblk, nT, nold, npart))
    for idx in IDX:
        E = entries[idx]
        pop = {}
        for lf in E['leaves']:
            pop[len(lf['pos'])] = pop.get(len(lf['pos']), 0) + 1
        print('轨道 %d: 界 %d, 叶子 %d（直线 %d）, 内部节点 %d, 最大深度 %d, popcount %s, 平面目标 %s' % (
            idx, E['L'], len(E['leaves']), sum(1 for lf in E['leaves'] if lf['dim'] == 1), E['nodes'],
            max(len(lf['path']) for lf in E['leaves']), dict(sorted(pop.items())), sorted({b['tgt'] for b in E['blocks']})))
