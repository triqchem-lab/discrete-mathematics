#!/usr/bin/env python3
# 生成 M44（forced 两片叶子的真实秩: 12 与 9）。长的项由函数构造; 每个求解器调用先当整系数多项式对账; 逐行深度追踪。
import random
import re
import sys

OUT = sys.argv[1]


def tree(op, *xs):
    out = xs[0]
    for x in xs[1:]:
        out = '(' + out + op + x + ')'
    return out


def TA(*xs):
    return tree(' ⊗ ', *xs)


def TP(*xs):
    return tree(' ⊕ ', *xs)


def TR(*ps):
    out = ps[-1]
    for p in reversed(ps[:-1]):
        out = '(trans ' + p + ' ' + out + ')'
    return out


def CG(f, p):
    return '(cong ' + f + ' ' + p + ')'


def L(binders, body):
    return '(λ ' + binders + ' → ' + body + ')'


def R(*xs):
    return tree(' :* ', *xs)


def P(*xs):
    return tree(' :+ ', *xs)


def _py(e, names):
    e = e.replace('(conₜ T₀)', '(0)').replace('(conₜ T₁)', '(1)').replace('(conₜ T₂)', '(2)')
    e = e.replace(' :* ', '*').replace(' :+ ', '+').replace(':- ', '-')
    tok = re.compile(r"[A-Za-z0-9₀-₉′']+")
    return tok.sub(lambda m: ('x%d' % names.index(m.group(0))) if m.group(0) in names else m.group(0), e)


def SOLVE(binders, lhs, rhs, args):
    names = binders.split()
    rnd = random.Random(20261129)
    pl, pr = _py(lhs, names), _py(rhs, names)
    used = set()
    for _ in range(12):
        env = {'x%d' % i: rnd.randint(3, 40) for i in range(len(names))}
        vl, vr = eval(pl, {}, dict(env)), eval(pr, {}, dict(env))
        assert vl == vr, (lhs, rhs, env, vl, vr)
        used.add(vl)
    assert len(used) > 1, (lhs, rhs)
    return '(TritSolver.solve %d (λ %s → %s := %s) refl %s)' % (len(names), binders, lhs, rhs, args)


C1, C2 = '(conₜ T₁)', '(conₜ T₂)'
F = ['fzero', '(fsuc fzero)', '(fsuc (fsuc fzero))', '(fsuc (fsuc (fsuc fzero)))']
# ---- 通用模块里的两条求解器 ----
# 一项（块 p、列 j）: (cf ⊗ ct) ⊗ ((dv ⊗ bj) ⊗ (du ⊗ kj)) = ((cf ⊗ ct) ⊗ (dv ⊗ du)) ⊗ (bj ⊗ kj)
TERM = SOLVE('cf ct dv bj du kj',
             R(R('cf', 'ct'), R(R('dv', 'bj'), R('du', 'kj'))),
             R(R(R('cf', 'ct'), R('dv', 'du')), R('bj', 'kj')),
             "(coef p) (c (t p)) (δc a (v p)) (δc b j) (δc k' (u p)) (δc k j)")
# 块的核心与 H 的求和项只差 δc a (v p)、δc k′ (u p) 的次序
CORE = SOLVE('cf ct dv du',
             R(R('cf', 'ct'), R('dv', 'du')),
             R(R('cf', 'ct'), R('du', 'dv')),
             "(coef p) (c (t p)) (δc a (v p)) (δc k' (u p))")


def PIECES(rows, n):
    """rows: [(系数, 行, 列, 基矩阵编号)]: par B c k′ a 的读法。n = 2 用 sumFin-sum₂, n = 3 用 sumFin-sum₃。
    LHS 镜像 sum₃ / sum₂ 的结合顺序与 B 的定义; RHS 镜像 sumFin 在 Fin P 上的右嵌顺序。"""
    basis = {}
    for s, u, v, t in rows:
        basis.setdefault(t, []).append((s, u, v))
    assert sorted(basis) == list(range(n)), basis
    cN = ['c₀', 'c₁', 'c₂'][:n]
    cA = ['(c fzero)', '(c (fsuc fzero))', '(c (fsuc (fsuc fzero)))'][:n]
    dk = ['dk0', 'dk1', 'dk2']
    dkA = ['(δc k\' fzero)', '(δc k\' (fsuc fzero))', '(δc k\' (fsuc (fsuc fzero)))']
    da = ['da0', 'da1', 'da2']
    daA = ['(δc a fzero)', '(δc a (fsuc fzero))', '(δc a (fsuc (fsuc fzero)))']
    cons = {1: C1, 2: C2}
    # 基矩阵 t 在 (k′, a) 处的值: 各块之和（块之间右嵌, 与 B 的定义一致: 两个块时 (x ⊕ y)）
    def bval(t):
        ps = basis[t]
        out = R(dk[ps[-1][1]], da[ps[-1][2]])
        if len(ps) == 2 and ps[0][0] == 2:
            # B₂₀ 0 = (δc k′ 1 ⊗ δc a 2) ⊕ (T₂ ⊗ (δc k′ 2 ⊗ δc a 0)): 第二个块带系数 2, 写成 (T₂ ⊗ (…))
            first, second = ps
            assert second[0] == 2, ps
            return P(R(dk[first[1]], da[first[2]]), R(C2, R(dk[second[1]], da[second[2]])))
        for (s, u, v) in ps[:-1]:
            assert s == 1, ps
        for (s, u, v) in ps[1:]:
            out = P(R(dk[u], da[v]), out)
        return out
    lhs = R(cN[n - 1], bval(n - 1))
    for j in range(n - 2, -1, -1):
        lhs = P(R(cN[j], bval(j)), lhs)
    lhsA = '(' + cA[n - 1] + ' ⊗ ' + 'BITS%d' % (n - 1) + ')'
    terms = ['((%s ⊗ %s) ⊗ (%s ⊗ %s))' % ('COEF%d' % i, 'CT%d' % i, 'DU%d' % i, 'DV%d' % i) for i in range(len(rows))]
    rhs = terms[-1]
    for x in reversed(terms[:-1]):
        rhs = P(x, rhs)
    # 求解器的参数: c 的分量, δc k′ i, δc a i（基矩阵里出现的那些; 全部传入, 多余的原子无妨）
    args = ' '.join(cA + dkA + daA)
    return SOLVE(' '.join(cN + dk + da), lhs, rhs, args), n


ROWS20 = [(1, 1, 2, 0), (2, 2, 0, 0), (1, 2, 1, 1), (1, 2, 2, 2)]
ROWS5 = [(1, 1, 2, 0), (2, 2, 1, 0), (1, 2, 2, 1)]
# RHS 里要代入表的具体值: 按行生成环表达式
def rhs_for(rows):
    terms = []
    for (s, u, v, t) in rows:
        cs = '(conₜ T₁)' if s == 1 else '(conₜ T₂)'
        terms.append('((%s :* c%d) :* (dk%d :* da%d))' % (cs, t, u, v))
    # sumFin 在 Fin P 上展开是右嵌的, 末尾带零尾 ⊕ T₀（x ⊕ T₀ 不归约, 要照实镜像）
    out = P(terms[-1], '(conₜ T₀)')
    for x in reversed(terms[:-1]):
        out = P(x, out)
    return out


def PIECES_CALL(rows, n):
    cN = ['c0', 'c1', 'c2'][:n]
    dk = ['dk0', 'dk1', 'dk2']
    da = ['da0', 'da1', 'da2']
    basis = {}
    for s, u, v, t in rows:
        basis.setdefault(t, []).append((s, u, v))
    assert sorted(basis) == list(range(n)), basis

    def bval(t):
        ps = basis[t]
        if len(ps) == 2:
            first, second = ps
            assert ps[0][0] == 1 and second[0] == 2, ps
            return P(R(dk[first[1]], da[first[2]]), R(C2, R(dk[second[1]], da[second[2]])))
        assert len(ps) == 1 and ps[0][0] == 1, ps
        return R(dk[ps[0][1]], da[ps[0][2]])
    lhs = R(cN[n - 1], bval(n - 1))
    for j in range(n - 2, -1, -1):
        lhs = P(R(cN[j], bval(j)), lhs)
    cA = ['(c fzero)', '(c (fsuc fzero))', '(c (fsuc (fsuc fzero)))'][:n]
    dkA = ['(δc k\' fzero)', '(δc k\' (fsuc fzero))', '(δc k\' (fsuc (fsuc fzero)))']
    daA = ['(δc a fzero)', '(δc a (fsuc fzero))', '(δc a (fsuc (fsuc fzero)))']
    return SOLVE(' '.join(cN + dk + da), lhs, rhs_for(rows), ' '.join(cA + dkA + daA))


P20 = PIECES_CALL(ROWS20, 3)
P5 = PIECES_CALL(ROWS5, 2)


def TABLE(name, ty, vals):
    out = ['%s : Fin %d → %s' % (name, len(vals), ty)]
    for i, val in enumerate(vals):
        out.append('%s %s = %s' % (name, F[i], val))
    return '\n'.join(out)



# ---- DiagBlock 的具名引理（签名与函数体的括号全部由构造器生成）----
FA = "(fa (combine p j) c)"
FB = "(fb (combine p j) (a , b))"
FC = "(fc (combine p j) (k' , k))"
CP = "((coef p) ⊗ (c (t p)))"
DVA, DBJ, DKU, DKJ = "(δc a (v p))", "(δc b j)", "(δc k' (u p))", "(δc k j)"
COREP, BK = "(core c a b k' p)", "(δc b k)"
TR_LHS = TA(FA, TA(FB, FC))
TR_RHS = TA(CP, TA(TA(DVA, DBJ), TA(DKU, DKJ)))
TE_RHS = TA(COREP, TA(DBJ, DKJ))
X_P = TA(CP, TA(DKU, DVA))
BINDER = "c a b k' k p"
ST1 = CG(L("q", TA("q", TA(FB, FC))), "(read-a p j c)")
ST2 = CG(L("q", TA(CP, TA("q", FC))), "(read-b p j a b)")
ST3 = CG(L("q", TA(CP, TA(TA(DVA, DBJ), "q"))), "(read-c p j k' k)")
READCHAIN = TR(ST1, ST2, ST3)
# 环表达式（镜像上面的项）
CFCT = R('(coef p)', '(c (t p))')
TERM_RING = SOLVE('cf ct dv bj du kj', R('cf', 'ct'), R('cf', 'ct'), '') if False else None
BLOCKBODY = ("(trans (sumFin-cong (λ j → term-read " + BINDER + " j))\n"
             + " " * 10 + "(trans (sumFin-cong (λ j → term-eq " + BINDER + " j)) (inner " + COREP + " b k)))")
RANKEQ = ("(trans (sumFin-combine P 3 (λ i → (fa i c) ⊗ ((fb i (a , b)) ⊗ (fc i (k' , k)))))\n"
          + " " * 8 + "(trans (sumFin-cong (block c a b k' k))\n"
          + " " * 16 + "(trans (sumFin-⊗ʳ (λ p → " + COREP + ") " + BK + ")\n"
          + " " * 24 + "(trans (cong (λ q → q ⊗ " + BK + ") (sumFin-cong (λ p → core-eq c a b k' p)))\n"
          + " " * 32 + "(trans (cong (λ q → q ⊗ " + BK + ") (sym (H c k' a)))\n"
          + " " * 40 + "(sym (SL-eval (par B c) a b k' k)))))))")
for _t in (ST1, ST2, ST3, READCHAIN, BLOCKBODY, RANKEQ):
    assert _t.count('(') == _t.count(')'), _t[:80]

T20 = TABLE('bas₂₀', 'Fin 3', [F[t] for (_, _, _, t) in ROWS20])
S20 = TABLE('sgn₂₀', 'Trit', ['T₁' if s == 1 else 'T₂' for (s, _, _, _) in ROWS20])
U20 = TABLE('rw₂₀', 'Fin 3', [F[u] for (_, u, _, _) in ROWS20])
V20 = TABLE('cl₂₀', 'Fin 3', [F[v] for (_, _, v, _) in ROWS20])
T5 = TABLE('bas₅', 'Fin 2', [F[t] for (_, _, _, t) in ROWS5])
S5 = TABLE('sgn₅', 'Trit', ['T₁' if s == 1 else 'T₂' for (s, _, _, _) in ROWS5])
U5 = TABLE('rw₅', 'Fin 3', [F[u] for (_, u, _, _) in ROWS5])
V5 = TABLE('cl₅', 'Fin 3', [F[v] for (_, _, v, _) in ROWS5])

FILE = r'''{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankForcedExactGF3
-- M44: forced product 两片叶子的真实秩 —— 轨道 20 上的张量秩恰为 12, 轨道 5 上的恰为 9（2026-11-29 登记）。
--
-- 数学背景
--   M41 / M43 证明了下界（≥ 9、≥ 12）, 但没有给出分解, 所以当时只能写「真实秩 [直觉·未验证]」。这里把上界补上。
--   结构: 把 ⟨3,3,3⟩ 的三线性型限制到一个由基矩阵 B 张成的子空间 V 上, 得到张量 TB B。按 Y、Z 的列切开:
--     TB B c (a, b) (k′, k) = [b = k]·(par B c)(k′, a),
--   所以每一个列 k 上是同一个 3×3×3 小张量 𝒯(c; u; v) = Σ_{k′, a} (par B c)(k′, a)·u(a)·v(k′)。
--   若每个基矩阵都是若干秩 1 矩阵 (系数·e_u·e_vᵀ) 之和, 共 P 块, 则 𝒯 有 P 项分解, TB B 有 P·3 项分解:
--     项 = (系数 ⊗ c_t) ⊗ ([a = v][b = k]) ⊗ ([k′ = u][k = k]), 指标是 (块, 列)。
--   · 轨道 20: V₂₀ = span{E₁₂ + 2·E₂₀, E₂₁, E₂₂} 的 4 个秩 1 块 ⟹ 12 项分解, 与 M43 的下界 12 相合 ⟹ 秩恰为 12。
--   · 轨道 5:  V₅ = span{E₁₂ + 2·E₂₁, E₂₂} 的 3 个秩 1 块 ⟹ 9 项分解, 与 M41 的下界 9 相合 ⟹ 秩恰为 9。
--   也就是说, 工程证书这两片 forced product 叶子的界都是紧的。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · ★ module DiagBlock（dec: 基矩阵都是秩 1 块的线性组合 ⟹ TB B 有 P·3 项分解）;
--   · 轨道 20 的表 bas₂₀ sgn₂₀ rw₂₀ cl₂₀、★ pieces₂₀、dec₂₀、★★ T₂₀-min（12 项分解存在, 且任何分解至少 12 项）;
--   · 轨道 5 的表 bas₅ sgn₅ rw₅ cl₅、★ pieces₅、dec₅、★★ T₅-min（9 项分解存在, 且任何分解至少 9 项）。
--
-- 诚实边界
--   · 只对这两片叶子给出了精确秩; 别的子空间上的界是否紧 [未验证·路线推测]。
--   · 「限制到 V 上的张量 ≥ 3·(张成 V 所需秩 1 矩阵的最少个数)」在一般情形下是否成立 [直觉·未验证]
--     （这里两片是由 forced product 的下界另外保证的, 本件只给了上界方向）。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: sumFin-combine·sumFin-⊗ʳ(TensorRankPowGF3) / SL-eval(M36) / par·TB(M38) / sumFin-sum₂·sumFin-sum₃(M39) /
--   RankLE(TensorRankIndexGF3, M22) / sumFin-scale(TensorRankAlgebraGF3, M23) / δc·sumFin-δ(GF3Dim) / δc-sym(TensorRankFlattenGF3) /
--   B₅·T₅·V₅-bound(TensorRankForced3GF3, M41) / B₂₀·T₂₀·V₂₀-bound(TensorRankForced3bGF3, M43) /
--   remQuot·combine(Data.Fin) / remQuot-combine(Data.Fin.Properties) / TritSolver(RingTheory/TritStdlibRing)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankForcedExactGF3 where

open import Data.Nat using (ℕ; _≤_; _*_)
open import Data.Fin using (Fin; combine; remQuot) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (δc-sym)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL-eval)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3 using (sumFin-sum₂; sumFin-sum₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-combine; sumFin-⊗ʳ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (B₅; T₅; V₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3bGF3 using (B₂₀; T₂₀; V₂₀-bound)
open RankLE using (ra; rb; rc; rank-eq)

--------------------------------------------------------------------------------
-- §1 ★ 通用件: 秩 1 块 ⟹ P·3 项分解
--------------------------------------------------------------------------------

-- 基矩阵 B (t p) 含有秩 1 块 (系数 coef p)·e_{u p}·e_{v p}ᵀ; 前提 H 是 par B 的读法。
--   结论: TB B 有 P·3 项分解, 指标 Fin (P·3) 经 combine 读成 (块 p, 列 k)。
module DiagBlock (n : ℕ) (B : Fin n → Mat₃) (P : ℕ)
                 (t : Fin P → Fin n) (coef : Fin P → Trit) (u v : Fin P → Fin 3)
                 (H : ∀ c k' a → (par B c k' a) ≡ sumFin (λ p → ((coef p) ⊗ (c (t p))) ⊗ ((δc k' (u p)) ⊗ (δc a (v p))))) where

  -- 指标的读法: p 是块的编号, k 是 Y、Z 的列
  π₁ : Fin (P * 3) → Fin P
  π₁ i = proj₁ (remQuot {P} 3 i)

  π₂ : Fin (P * 3) → Fin 3
  π₂ i = proj₂ (remQuot {P} 3 i)

  fa : Fin (P * 3) → (Fin n → Trit) → Trit
  fa i c = (coef (π₁ i)) ⊗ (c (t (π₁ i)))

  fb : Fin (P * 3) → Pos 3 → Trit
  fb i (a , b) = (δc a (v (π₁ i))) ⊗ (δc b (π₂ i))

  fc : Fin (P * 3) → Out 3 → Trit
  fc i (k' , k) = (δc k' (u (π₁ i))) ⊗ (δc k (π₂ i))

  -- 读法: 在 combine p k 处就是第 p 块、第 k 列
  read-a : ∀ p k c → (fa (combine p k) c) ≡ ((coef p) ⊗ (c (t p)))
  read-a p k c = cong (λ q → (coef (proj₁ q)) ⊗ (c (t (proj₁ q)))) (remQuot-combine p k)

  read-b : ∀ p k a b → (fb (combine p k) (a , b)) ≡ ((δc a (v p)) ⊗ (δc b k))
  read-b p k a b = cong (λ q → (δc a (v (proj₁ q))) ⊗ (δc b (proj₂ q))) (remQuot-combine p k)

  read-c : ∀ p j k' k → (fc (combine p j) (k' , k)) ≡ ((δc k' (u p)) ⊗ (δc k j))
  read-c p j k' k = cong (λ q → (δc k' (u (proj₁ q))) ⊗ (δc k (proj₂ q))) (remQuot-combine p j)

  -- 一个块之内、与 j 无关的那部分
  core : (Fin n → Trit) → Fin 3 → Fin 3 → Fin 3 → Fin P → Trit
  core c a b k' p = @CP@ ⊗ (@DVA@ ⊗ @DKU@)

  -- 一个块之内、列 j 上: [b = j] 与 [k = j] 同时成立只有 j = b = k, 所以 Σ_j C ⊗ ([b = j] ⊗ [k = j]) = C ⊗ [b = k]
  inner : ∀ (C : Trit) (b k : Fin 3) → sumFin (λ j → C ⊗ ((δc b j) ⊗ (δc k j))) ≡ (C ⊗ (δc b k))
  inner C b k =
    trans (sumFin-scale C (λ j → (δc b j) ⊗ (δc k j)))
          (cong (λ q → C ⊗ q) (trans (sumFin-δ (λ j → δc k j) b) (δc-sym k b)))

  -- 一项: 把 combine 处的三个因子读出来
  term-read : ∀ c a b k' k p j → @TR_LHS@ ≡ @TR_RHS@
  term-read c a b k' k p j = @READCHAIN@

  -- 一项: 提出与 j 无关的部分
  term-eq : ∀ c a b k' k p j → @TR_RHS@ ≡ @TE_RHS@
  term-eq c a b k' k p j = @TERM@

  -- 一个块: 属于块 p 的那一行加起来, 等于 core ⊗ [b = k]
  block : ∀ c a b k' k p →
    sumFin (λ j → @FA@ ⊗ (@FB@ ⊗ @FC@)) ≡ (@COREP@ ⊗ @BK@)
  block @BINDER@ = @BLOCKBODY@

  -- 块的核心就是 H 的求和项（两个 δ 换了次序）
  core-eq : ∀ c a b k' p → @COREP@ ≡ @X_P@
  core-eq c a b k' p = @CORE@

  -- ★ P·3 项分解
  dec : RankLE (Fin n → Trit) (Pos 3) (Out 3) (TB B) (P * 3)
  dec = record { ra = fa ; rb = fb ; rc = fc ; rank-eq = rank-eq′ }
    where
    rank-eq′ : ∀ c y z → sumFin (λ i → (fa i c) ⊗ ((fb i y) ⊗ (fc i z))) ≡ (TB B c y z)
    rank-eq′ c (a , b) (k' , k) = @RANKEQ@

--------------------------------------------------------------------------------
-- §2 轨道 20: 12 项分解
--------------------------------------------------------------------------------

-- V₂₀ 的四个秩 1 块: (所属基矩阵, 系数, 行, 列) = (0, 1, 1, 2) (0, 2, 2, 0) (1, 1, 2, 1) (2, 1, 2, 2)
@T20@

@S20@

@U20@

@V20@

-- ★ 参数化的读法: par B₂₀ c 在 (k′, a) 处就是这四块之和
pieces₂₀ : ∀ c k' a → (par B₂₀ c k' a) ≡ sumFin (λ p → ((sgn₂₀ p) ⊗ (c (bas₂₀ p))) ⊗ ((δc k' (rw₂₀ p)) ⊗ (δc a (cl₂₀ p))))
pieces₂₀ c k' a = trans (sumFin-sum₃ (λ j → (c j) ⊗ (B₂₀ j k' a))) @P20@

-- ★ 12 项分解
dec₂₀ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ 12
dec₂₀ = DiagBlock.dec 3 B₂₀ 4 bas₂₀ sgn₂₀ rw₂₀ cl₂₀ pieces₂₀

-- ★★ T₂₀ 的秩恰为 12: 有 12 项分解, 且任何分解至少 12 项（下界是 M43 的 ★★ V₂₀-bound）
T₂₀-min : Σ ℕ (λ r → (RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ r) × (∀ s → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ s → r ≤ s))
T₂₀-min = 12 , (dec₂₀ , V₂₀-bound)

--------------------------------------------------------------------------------
-- §3 轨道 5: 9 项分解
--------------------------------------------------------------------------------

-- V₅ 的三个秩 1 块: (所属基矩阵, 系数, 行, 列) = (0, 1, 1, 2) (0, 2, 2, 1) (1, 1, 2, 2)
@T5@

@S5@

@U5@

@V5@

-- ★ 参数化的读法: par B₅ c 在 (k′, a) 处就是这三块之和
pieces₅ : ∀ c k' a → (par B₅ c k' a) ≡ sumFin (λ p → ((sgn₅ p) ⊗ (c (bas₅ p))) ⊗ ((δc k' (rw₅ p)) ⊗ (δc a (cl₅ p))))
pieces₅ c k' a = trans (sumFin-sum₂ (λ j → (c j) ⊗ (B₅ j k' a))) @P5@

-- ★ 9 项分解
dec₅ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ 9
dec₅ = DiagBlock.dec 2 B₅ 3 bas₅ sgn₅ rw₅ cl₅ pieces₅

-- ★★ T₅ 的秩恰为 9: 有 9 项分解, 且任何分解至少 9 项（下界是 M41 的 ★★ V₅-bound）
T₅-min : Σ ℕ (λ r → (RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ r) × (∀ s → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ s → r ≤ s))
T₅-min = 9 , (dec₅ , V₅-bound)
'''

REP = {'@TERM@': TERM, '@CORE@': CORE, '@P20@': P20, '@P5@': P5, '@BLOCKBODY@': BLOCKBODY, '@RANKEQ@': RANKEQ, '@READCHAIN@': READCHAIN,
       '@CP@': CP, '@DVA@': DVA, '@DKU@': DKU, '@TR_LHS@': TR_LHS, '@TR_RHS@': TR_RHS, '@TE_RHS@': TE_RHS, '@COREP@': COREP, '@BK@': BK,
       '@FA@': FA, '@FB@': FB, '@FC@': FC, '@X_P@': X_P, '@BINDER@': BINDER,
       '@T20@': T20, '@S20@': S20, '@U20@': U20, '@V20@': V20,
       '@T5@': T5, '@S5@': S5, '@U5@': U5, '@V5@': V5}
for k in sorted(REP, key=len, reverse=True):
    assert FILE.count(k) >= 1, k
    FILE = FILE.replace(k, REP[k])
assert not [l for l in FILE.split('\n') if '@' in l and not l.lstrip().startswith('--')], [l for l in FILE.split('\n') if '@' in l][:2]
# Trit 层语句 / λ 体里不许出现环层算符（求解器调用行除外）
for l in FILE.split('\n'):
    if l.lstrip().startswith('--') or 'TritSolver.solve' in l:
        continue
    assert ' :* ' not in l and ' :+ ' not in l and ':- ' not in l, l
d = 0
for n, l in enumerate(FILE.split('\n'), 1):
    c = l.split('--')[0]
    d += c.count('(') - c.count(')')
    assert d >= 0, (n, l)
assert d == 0, d
open(OUT, 'w', encoding='utf-8').write(FILE)
print('M44 → %d 行, %d 字节; 深度 %d OK' % (FILE.count('\n'), len(FILE.encode('utf-8')), d))
