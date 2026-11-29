#!/usr/bin/env python3
# 生成 M43（轨道 20 的 forced product, 建在 M42 上）。长的 Agda 项由函数构造并断言括号平衡; 逐行深度追踪。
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


def NG(x):
    return '(negate ' + x + ')'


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


def SOLVE(binders, lhs, rhs, args, expand=None):
    n = len(binders.split())
    ring_check(binders.split(), lhs, rhs, expand or {})
    return '(TritSolver.solve %d (λ %s → %s := %s) refl %s)' % (n, binders, lhs, rhs, args)


def _py(e, names, expand):
    # expand: 原子 → 它的归约形（环表达式）。闭项（如 f₂₀ (δc fzero) = 1）必须写进 expand, 否则自检会把 1 当成自由变量。
    import re
    e = e.replace('(conₜ T₀)', '(0)').replace('(conₜ T₁)', '(1)').replace('(conₜ T₂)', '(2)')
    e = e.replace(' :* ', '*').replace(' :+ ', '+').replace(':- ', '-')
    tok = re.compile(r"[A-Za-z0-9₀-₉′']+")

    def sub(m):
        t = m.group(0)
        if t in expand:
            return '(' + _py(expand[t], names, expand) + ')'
        return ('x%d' % names.index(t)) if t in names else t
    return tok.sub(sub, e)


def ring_check(names, lhs, rhs, expand):
    # 左右式是同一组原子上的整系数多项式时才成立; 取多组随机整数对账, 并检查式子不是常数（有区分力）
    import random
    rnd = random.Random(20261129)
    pl, pr = _py(lhs, names, expand), _py(rhs, names, expand)
    used = set()
    for _ in range(12):
        env = {'x%d' % i: rnd.randint(3, 40) for i in range(len(names))}
        vl, vr = eval(pl, {}, dict(env)), eval(pr, {}, dict(env))
        assert vl == vr, (lhs, rhs, env, vl, vr)
        used.add(vl)
    assert len(used) > 1, (lhs, rhs)


C1, C0, C2 = '(conₜ T₁)', '(conₜ T₀)', '(conₜ T₂)'
S1, S2 = '(fsuc fzero)', '(fsuc (fsuc fzero)'
S2 = '(fsuc (fsuc fzero))'

# ======================= §1 读法 =======================
# par B₂₀ c 1 a = c₀ ⊗ [a = 2]
PB1 = SOLVE('c₀ c₁ c₂ d0 d1 d2',
            P(R('c₀', P(R(C1, 'd2'), R(C2, R(C0, 'd0')))), P(R('c₁', R(C0, 'd1')), R('c₂', R(C0, 'd2')))),
            R('c₀', 'd2'),
            '(f₂₀ c) (f₂₀¹ c) (f₂₀² c) (δc a fzero) (δc a (fsuc fzero)) (δc a (fsuc (fsuc fzero)))')
# par B₂₀ c 2 a = 2c₀[a=0] + c₁[a=1] + c₂[a=2]
PB2 = SOLVE('c₀ c₁ c₂ d0 d1 d2',
            P(R('c₀', P(R(C0, 'd2'), R(C2, R(C1, 'd0')))), P(R('c₁', R(C1, 'd1')), R('c₂', R(C1, 'd2')))),
            P(P(R(R(C2, 'c₀'), 'd0'), R('c₁', 'd1')), R('c₂', 'd2')),
            '(f₂₀ c) (f₂₀¹ c) (f₂₀² c) (δc a fzero) (δc a (fsuc fzero)) (δc a (fsuc (fsuc fzero)))')
# slice: (c₀ ⊗ [a=2]) ⊗ [b=k] = c₀ ⊗ ([a=2] ⊗ [b=k])
SL = SOLVE('fc d r', R(R('fc', 'd'), 'r'), R('fc', R('d', 'r')), '(f₂₀ c) (δc a (fsuc (fsuc fzero))) (δc b k)')
GW = TR(CG(L('q', TA('T₁', 'q')), '(δc-sym k\' k)'), SOLVE('d', R(C1, 'd'), R('d', C1), '(δc k k\')'))

# ======================= §3 余项的显式形状 =======================
D2A, DBK = '(δc a (fsuc (fsuc fzero)))', '(δc b k)'
FX = '(f₂₀ (δc x))'
U, V, W = '(u (χ₂₀ k))', '(v (χ₂₀ k))', '(w (χ₂₀ k))'
G0Y, G1Y, G2Y = '(g₂₀ fzero (a , b))', '(G¹ g₂₀ ζ₂₀ u (a , b))', '(G² g₂₀ ζ₂₀ u v (a , b))'


def BODY(tp, g0, g1, g2):
    return TP(tp, NG(TA(FX, TA(g0, U))), NG(TA(FX, TA(g1, V))), NG(TA(FX, TA(g2, W))))


STEPT = CG(L('t', BODY('t', G0Y, G1Y, G2Y)), '(T₂₀-eval (δc x) a b (fsuc (fsuc fzero)) k)')
STEPP = CG(L('q', BODY(TA('q', DBK), G0Y, G1Y, G2Y)), '(par-B₂₀₂ (δc x) a)')
rw, r, fx, d, l0, uu, l1, u1, vv, l2, u2, v2, ww, e = 'rw', 'r', 'fx', 'd', 'l0', 'uu', 'l1', 'u1', 'vv', 'l2', 'u2', 'v2', 'ww', 'e'
G1S = P(R(d, l1), ':- ' + R(u1, R(d, l0)))
G2S = P(P(R(d, l2), ':- ' + R(u2, R(d, l0))), ':- ' + R(v2, G1S))
# E₂₀ 的展开（在 ω₂₀ b 处没有因子 [a = 2]; g₂₀ k (ω₂₀ b) = T₁ ⊗ [b = k]）
G1W = P(R(C1, l1), ':- ' + R(u1, R(C1, l0)))
G2W = P(P(R(C1, l2), ':- ' + R(u2, R(C1, l0))), ':- ' + R(v2, G1W))
SEVAL = TR(STEPT, STEPP,
           SOLVE('rw r fx d l0 uu l1 u1 vv l2 u2 v2 ww',
                 P(P(P(R(rw, r), ':- ' + R(fx, R(R(d, l0), uu))), ':- ' + R(fx, R(G1S, vv))), ':- ' + R(fx, R(G2S, ww))),
                 P(R(r, rw), ':- ' + R(R(d, fx), P(R(R(C1, l0), uu), R(G1W, vv), R(G2W, ww)))),
                 '(row₂₀ (δc x) a) (δc b k) (f₂₀ (δc x)) (δc a (fsuc (fsuc fzero))) (δc b fzero) (u (χ₂₀ k)) '
                 '(δc b (fsuc fzero)) (u (ζ₂₀ (fsuc fzero))) (v (χ₂₀ k)) (δc b (fsuc (fsuc fzero))) '
                 '(u (ζ₂₀ (fsuc (fsuc fzero)))) (v (ζ₂₀ (fsuc (fsuc fzero)))) (w (χ₂₀ k))'))

# ======================= §3b 行和 =======================
RF0, RF1, RF2 = '(row₂₀ (δc fzero) a)', '(row₂₀ (δc (fsuc fzero)) a)', '(row₂₀ (δc (fsuc (fsuc fzero))) a)'
Ebk = '(E₂₀ u v w b k)'
DA2 = '(δc a (fsuc (fsuc fzero)))'


def EMB(side, x):      # 单积切片读法代入后的显式形状, x = 0 / 1 / 2
    return '((' + DBK + ' ⊗ (' + RF[side] + ')) ⊕ negate (((' + DA2 + ') ⊗ (f₂₀ (δc ' + X[side] + '))) ⊗ ' + Ebk + '))'


RF = [RF0, RF1, RF2]
X = ['fzero', '(fsuc fzero)', '(fsuc (fsuc fzero))']
COEF = ['(α κ k)', '(β κ k)', '((γ κ k) ⊕ (ΣE κ k))']
# emb κ x k 的三项在 x = 0/1/2 处的常数因子
EMBC = [[C1, C0, C0], [C0, C1, C0], [C0, C0, C1]]
# f₂₀ (δc x)
FXC = [C1, C0, C0]


def TM(side):
    lhs = P(P(R(EMBC[side][0], 'a\''), R(EMBC[side][1], 'be')), R(EMBC[side][2], P('ge', 'se')))
    rhs = R("a'", P(R('r', 'rw'), ':- ' + R(R('d', FXC[0]), 'e'))) if side == 0 else R(COEFV[side], R('r', 'rw'))
    return SOLVE("a' be ge se r rw d e", R(lhs, P(R('r', 'rw'), ':- ' + R(R('d', FXC[side]), 'e'))), rhs,
                 '(α κ k) (β κ k) (γ κ k) (ΣE κ k) (δc b k) ' + RF[side] + ' (δc a (fsuc (fsuc fzero))) ' + Ebk)


COEFV = ['a\'', 'be', 'ge']
# x = 1、2 两行: 强制项带因子 f₂₀ (δc x) = 0, 语句里直接不写
EMB_CLEAN = ['((' + DBK + ' ⊗ (' + RF[0] + ')) ⊕ negate (((' + DA2 + ') ⊗ (f₂₀ (δc ' + X[0] + '))) ⊗ ' + Ebk + '))',
             '((' + DBK + ' ⊗ (' + RF[1] + ')))', '((' + DBK + ' ⊗ (' + RF[2] + ')))']
TM_STMT = ['((α κ k) ⊗ ' + EMB_CLEAN[0] + ')', '((β κ k) ⊗ ' + EMB_CLEAN[1] + ')', '(((γ κ k) ⊕ (ΣE κ k)) ⊗ ' + EMB_CLEAN[2] + ')']
ST_STMT = [TP(TA('(δc b k)', TA(RF0, '(α κ k)')), TA(DA2, NG(TA('(α κ k)', Ebk)))),
           TA('(δc b k)', TA(RF1, '(β κ k)')),
           TA('(δc b k)', TA(RF2, TP('(γ κ k)', '(ΣE κ k)')))]
ST_COEF = ['(α κ k)', '(β κ k)', '((γ κ k) ⊕ (ΣE κ k))']
TM0 = TM(0)
TM2 = SOLVE("a' be ge se r rw d e",
            R(P(P(R(C0, "a'"), R(C0, 'be')), R(C1, P('ge', 'se'))), P(R('r', 'rw'), ':- ' + R(R('d', C0), 'e'))),
            R(P('ge', 'se'), R('r', 'rw')),
            "(α κ k) (β κ k) (γ κ k) (ΣE κ k) (δc b k) " + RF2 + ' (δc a (fsuc (fsuc fzero))) ' + Ebk)
ST0 = SOLVE("a' r rw d e",
         R("a'", P(R('r', 'rw'), ':- ' + R(R('d', C1), 'e'))),
         P(R('r', R('rw', "a'")), R('d', ':- ' + R("a'", 'e'))),
         "(α κ k) (δc b k) " + RF0 + ' ' + DA2 + ' ' + Ebk)
ST1 = SOLVE('be r rw', R('be', R('r', 'rw')), R('r', R('rw', 'be')), '(β κ k) (δc b k) ' + RF1)
ST2 = SOLVE('ge se r rw', R(P('ge', 'se'), R('r', 'rw')), R('r', R('rw', P('ge', 'se'))),
            '(γ κ k) (ΣE κ k) (δc b k) ' + RF2)

FILE = r'''{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankForced3bGF3
-- M43（F-T7s 续）: 证书轨道 20 上的 forced product —— 张量至少 12 项; 兼作 M42 骨架的复用检验（2026-11-29 登记）。
--
-- 数学背景
--   工程证书（engineering/wang_f3ext, 736 个轨道）里 forced product 条目只有两条, M41 做了第一条（轨道 5）, 这里做第二条:
--   轨道 20, 余维 6, 即 V₂₀ = span{E₁₂ + 2·E₂₀, E₂₁, E₂₂}
--   （= {a : 第 0 行为 0}）。
--   V₂₀ 的 26 个非零元全部奇异: 8 个秩 1、18 个秩 2; 初等机制（M38 + M39）在它上面只到 6（秩 2 的直线: 1 + 5）, 证书给 12。
--   证明树（切片轴已经在第三位, 不用换位; 三次规范化与最后的计数都取自 M42）:
--     ① 沿 z 有三个单积切片: z = (1, k) 处 T₂₀ c y = f₂₀ c ⊗ g₂₀ k y, f₂₀ c = c₀, g₂₀ k (a, b) = [a = 2][b = k];
--        另有三个秩 3 的切片 z = (2, k), 三个零切片 z = (0, k)。
--     ② ★ normalize₂₀ = M42 的 Normalize3: 三次 ★★ slice-normalize, 余项只剩 r ∸ 3 项, 留下三个任意函数 u、v、w。
--     ③ 余项限制到 c = 基向量、z = (2, k): 显式形状 = [b = k]·m(a, x) − [a = 2][x = 0]·E₂₀ u v w b k,
--        m(a, x) = 2[a = 0][x = 0] + [a = 1][x = 1] + [a = 2][x = 2], 未知量只通过 E₂₀ 进入（★ S₂₀-eval, 一条 13 原子的环恒等式）。
--        取 (x, k) 的线性组合把 E₂₀ 消掉: 得到 9 个线性独立的 y-切片 [a = 0]·2α(b) + [a = 1]·β(b) + [a = 2]·γ(b),
--        用 M42 的 ★ span-bound（= M23 的 SpanGen + M38 的 lin-dim）得 9 ≤ r ∸ 3（★★ res-bound₂₀）。
--     合起来 12 ≤ r（M42 的 arith₃）。
--   与轨道 5（M41）结构同构, 只是三行而不是两行: T₂₀ 那一部分在 x = 0、1、2 处分别是 2[a = 0]、[a = 1]、[a = 2]（各带 [b = k]）,
--   未知量只进入 x = 0 那一行; 在 x = 2 那一行加上修正项 ΣE 把它消掉, 得到 9 个线性独立的组合（轨道 5 是两行、6 个, 同样的消法）。
--   单靠不含未知量的切片不够: 这里是 x = 1、2 两行, 作为 z 的函数还是同一个, 只得 1。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 B₂₀、T₂₀、★ T₂₀-eval、f₂₀ / f₂₀¹ / f₂₀²、row₂₀、par-B₂₀₁、par-B₂₀₂、ζ₂₀、ω₂₀、g₂₀、★ slice₂₀、g₂₀-w;
--   · §2 module N₃（Normalize3 的实例）、Res₂₀、★ normalize₂₀;
--   · §3 χ₂₀、E₂₀、★ S₂₀-eval、S₂₀、module ResSpan₂₀（ρX、ρZ、ρz、ρS、SG、α、β、γ、ΣE、emb₂₀、val、tm₀–tm₂、st₀–st₂、
--     row₀–row₂、★ Wemb、val-readα/β/γ）、★★ res-bound₂₀;
--   · §4 ★★ V₂₀-bound。
--
-- 诚实边界
--   · 不改进全空间的内核下界（仍是 11, M37）。只把这一个余维 6 子空间的叶子从 6 提到 12。
--   · 12 恰是 T₂₀ 的真实秩: 本件只给下界; 12 项分解与精确性见 M44 的 ★★ T₂₀-min（TensorRankForcedExactGF3, 2026-11-29 补）。
--   · 「骨架可复用」只在这两条 forced product 条目上检验过; flatten / backtracking / degenerate 叶子能否用 [未验证·路线推测]。
--
-- 复用（先查后写）: normalize·Res·G¹·G²(TensorRankForcedGenGF3, M42) / span-bound·arith₃(M42) /
--   neg-sum(TensorRankForced3GF3, M41) / slice 读法同 M41: SL-eval(M36)、par·TB(M38)、sumFin-sum₃(M39) /
--   rank-swap·rank-rot·rank-pull·RankLE(TensorRankIndexGF3, M22) / module SpanGen·sumFin-scale(TensorRankAlgebraGF3, M23) /
--   δc·sumFin-δ·⊗-cancel(GF3Dim) / δc-sym(TensorRankFlattenGF3) / sumFin-add(GF3RankNullity) / T₂≢T₀·T₀≢T₁(NumberTheory/DiscreteFibonacci) /
--   combine·combine-surjective(Data.Fin / Data.Fin.Properties) / TritSolver(RingTheory/TritStdlibRing)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankForced3bGF3 where

open import Data.Nat using (ℕ; suc; pred; _≤_)
open import Data.Fin using (Fin; combine) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (combine-surjective)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.NumberTheory.DiscreteFibonacci using (T₂≢T₀; T₀≢T₁)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ; ⊗-cancel)
open import Sovereign.Algebra.LinearAlgebra.GF3RankNullity using (sumFin-add)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (δc-sym)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rank-swap; rank-rot; rank-pull)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale; module SpanGen)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL-eval)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3 using (sumFin-sum₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (neg-sum)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForcedGenGF3

--------------------------------------------------------------------------------
-- §1 轨道 20 的子空间与它的张量
--------------------------------------------------------------------------------

-- V₂₀ = span{E₁₂ + 2·E₂₀, E₂₁, E₂₂}: 第 0 行为 0 的矩阵
B₂₀ : Fin 3 → Mat₃
B₂₀ fzero i j = ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))
B₂₀ (fsuc fzero) i j = (δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))
B₂₀ (fsuc (fsuc fzero)) i j = (δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))

-- V₂₀ 上的张量: 第一变元限制到 V₂₀, 自变量是系数向量 c
T₂₀ : (Fin 3 → Trit) → Pos 3 → Out 3 → Trit
T₂₀ = TB B₂₀

-- ★ 求值: T₂₀ c (a,b) (k′,k) = [b = k]·(par B₂₀ c)(k′, a)
T₂₀-eval : ∀ c a b k' k → (T₂₀ c (a , b) (k' , k)) ≡ ((par B₂₀ c k' a) ⊗ (δc b k))
T₂₀-eval c a b k' k = SL-eval (par B₂₀ c) a b k' k

-- 三个坐标泛函
f₂₀ f₂₀¹ f₂₀² : (Fin 3 → Trit) → Trit
f₂₀ c = c fzero
f₂₀¹ c = c (fsuc fzero)
f₂₀² c = c (fsuc (fsuc fzero))

-- 参数化在第 2 行上的读法: 2c₀ 在第 0 列, c₁ 在第 1 列, c₂ 在第 2 列
row₂₀ : (Fin 3 → Trit) → Fin 3 → Trit
row₂₀ c a = (((T₂ ⊗ (f₂₀ c)) ⊗ (δc a fzero)) ⊕ ((f₂₀¹ c) ⊗ (δc a (fsuc fzero)))) ⊕ ((f₂₀² c) ⊗ (δc a (fsuc (fsuc fzero))))

-- 参数化在第 1 行上的读法: 只有 E₁₂ + 2·E₂₀ 在这一行有非零元（第 2 列上的 1）
par-B₂₀₁ : ∀ c a → (par B₂₀ c (fsuc fzero) a) ≡ ((f₂₀ c) ⊗ (δc a (fsuc (fsuc fzero))))
par-B₂₀₁ c a = trans (sumFin-sum₃ (λ j → (c j) ⊗ (B₂₀ j (fsuc fzero) a))) @PB1@

par-B₂₀₂ : ∀ c a → (par B₂₀ c (fsuc (fsuc fzero)) a) ≡ (row₂₀ c a)
par-B₂₀₂ c a = trans (sumFin-sum₃ (λ j → (c j) ⊗ (B₂₀ j (fsuc (fsuc fzero)) a))) @PB2@

-- 单积切片的位置 z = (1, k), 以及见证点 y = (2, k′)（g₂₀ k 在 [k = k′] 处是 1, 其余是 0）
ζ₂₀ : Fin 3 → Out 3
ζ₂₀ k = (fsuc fzero , k)

ω₂₀ : Fin 3 → Pos 3
ω₂₀ k = (fsuc (fsuc fzero) , k)

-- 单积切片的第二因子: g₂₀ k (a, b) = [a = 2][b = k]
g₂₀ : Fin 3 → Pos 3 → Trit
g₂₀ k (a , b) = (δc a (fsuc (fsuc fzero))) ⊗ (δc b k)

-- ★ 单积切片: z = ζ₂₀ k 处 T₂₀ c y = f₂₀ c ⊗ g₂₀ k y（三个, 各强制一项）
slice₂₀ : ∀ k c (y : Pos 3) → (T₂₀ c y (ζ₂₀ k)) ≡ ((f₂₀ c) ⊗ (g₂₀ k y))
slice₂₀ k c (a , b) =
  trans (T₂₀-eval c a b (fsuc fzero) k) (trans (cong (λ q → (q ⊗ (δc b k))) (par-B₂₀₁ c a)) @SL@)

g₂₀-w : ∀ k k' → (g₂₀ k (ω₂₀ k')) ≡ ((δc k k') ⊗ T₁)
g₂₀-w k k' = @GW@

--------------------------------------------------------------------------------
-- §2 三次切片规范化（取自 M42）
--------------------------------------------------------------------------------

-- M42 的通用模块在轨道 20 上的实例: 切片读法 slice₂₀, 见证值 t = 1（t ≠ 0 取自 DiscreteFibonacci 的 T₀≢T₁）
module N₃ = Normalize3 (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ ζ₂₀ f₂₀ g₂₀ slice₂₀ ω₂₀ T₁ g₂₀-w (λ h → T₀≢T₁ (sym h)) (δc fzero) refl

Res₂₀ : (Out 3 → Trit) → (Out 3 → Trit) → (Out 3 → Trit) → (Fin 3 → Trit) → Pos 3 → Out 3 → Trit
Res₂₀ u v w = Res T₂₀ f₂₀ g₂₀ ζ₂₀ u v w

-- ★ 三次切片规范化: T₂₀ 有 r 项分解 ⟹ 存在三个函数 u、v、w, Res₂₀ u v w 有 r ∸ 3 项分解
normalize₂₀ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ r →
  Σ ((Out 3 → Trit) × ((Out 3 → Trit) × (Out 3 → Trit)))
    (λ uvw → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (Res₂₀ (proj₁ uvw) (proj₁ (proj₂ uvw)) (proj₂ (proj₂ uvw))) (pred (pred (pred r))))
normalize₂₀ r ρ = N₃.normalize r ρ

--------------------------------------------------------------------------------
-- §3 余项的形状与下界
--------------------------------------------------------------------------------

-- 秩 3 切片的位置 z = (2, k)
χ₂₀ : Fin 3 → Out 3
χ₂₀ k = (fsuc (fsuc fzero) , k)

-- 强制项在 y = ω₂₀ b、z = χ₂₀ k 处的合计: 三个未知量只通过它进入余项
E₂₀ : (Out 3 → Trit) → (Out 3 → Trit) → (Out 3 → Trit) → Fin 3 → Fin 3 → Trit
E₂₀ u v w b k =
  (((g₂₀ fzero (ω₂₀ b)) ⊗ (u (χ₂₀ k))) ⊕ ((G¹ g₂₀ ζ₂₀ u (ω₂₀ b)) ⊗ (v (χ₂₀ k))))
  ⊕ ((G² g₂₀ ζ₂₀ u v (ω₂₀ b)) ⊗ (w (χ₂₀ k)))

-- ★ 余项在 z = χ₂₀ k 上的显式形状: T₂₀ 的那一部分带因子 [b = k], 强制项带因子 [a = 2]·[x = 0]
--   （13 个原子的环恒等式, 不分情况: g₂₀ k (a, b) = [a = 2]·g₂₀ k (ω₂₀ b), 所以三个强制项都带 [a = 2]）
S₂₀-eval : ∀ u v w x (a b k : Fin 3) → (Res₂₀ u v w (δc x) (a , b) (χ₂₀ k)) ≡
  (((δc b k) ⊗ (row₂₀ (δc x) a)) ⊕ negate ((((δc a (fsuc (fsuc fzero))) ⊗ (f₂₀ (δc x))) ⊗ (E₂₀ u v w b k))))
S₂₀-eval u v w x a b k = @SEVAL@

--------------------------------------------------------------------------------
-- §3b 余项的切片张成
--------------------------------------------------------------------------------

-- 余项限制到 c = 基向量、z = χ₂₀ k, 并把 y 放到首位
S₂₀ : (Out 3 → Trit) → (Out 3 → Trit) → (Out 3 → Trit) → Pos 3 → Fin 3 → Fin 3 → Trit
S₂₀ u v w y x k = Res₂₀ u v w (δc x) y (χ₂₀ k)

module ResSpan₂₀ (u v w : Out 3 → Trit) (r₃ : ℕ) (ρ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (Res₂₀ u v w) r₃) where

  -- 限制到 c = 基向量
  ρX : RankLE (Fin 3) (Pos 3) (Out 3) (λ x y z → Res₂₀ u v w (δc x) y z) r₃
  ρX = rank-pull (Fin 3) (Res₂₀ u v w) δc ρ

  -- z 放到首位（rank-pull 只沿第一变元拉回）
  ρZ : RankLE (Out 3) (Pos 3) (Fin 3) (λ z y x → Res₂₀ u v w (δc x) y z) r₃
  ρZ = rank-swap (λ y z x → Res₂₀ u v w (δc x) y z) (rank-rot (λ x y z → Res₂₀ u v w (δc x) y z) ρX)

  -- z 限制到 z = χ₂₀ k
  ρz : RankLE (Fin 3) (Pos 3) (Fin 3) (λ k y x → Res₂₀ u v w (δc x) y (χ₂₀ k)) r₃
  ρz = rank-pull (Fin 3) (λ z y x → Res₂₀ u v w (δc x) y z) χ₂₀ ρZ

  -- y 放到首位
  ρS : RankLE (Pos 3) (Fin 3) (Fin 3) (S₂₀ u v w) r₃
  ρS = rank-rot (λ k y x → Res₂₀ u v w (δc x) y (χ₂₀ k)) ρz

  module SG = SpanGen (Pos 3) (Fin 3) (Fin 3) (S₂₀ u v w) r₃ ρS 3 3 (λ x → x) (λ k → k)

  -- 系数的读法
  α : (Fin 9 → Trit) → Fin 3 → Trit
  α κ k = κ (combine {3} {3} fzero k)

  β : (Fin 9 → Trit) → Fin 3 → Trit
  β κ k = κ (combine {3} {3} (fsuc fzero) k)

  γ : (Fin 9 → Trit) → Fin 3 → Trit
  γ κ k = κ (combine {3} {3} (fsuc (fsuc fzero)) k)

  -- 未知量的线性组合: ΣE κ b = Σ_{k} (α κ k) ⊗ E₂₀ u v w b k
  ΣE : (Fin 9 → Trit) → Fin 3 → Trit
  ΣE κ b = sumFin (λ k → (α κ k) ⊗ (E₂₀ u v w b k))

  -- 嵌入: x = 0 时系数是 α, x = 1 时是 β, x = 2 时是 γ ⊕ ΣE（把未知量从 a = 2 那一行里消掉）
  emb₂₀ : (Fin 9 → Trit) → Fin 3 → Fin 3 → Trit
  emb₂₀ κ x k = (((δc fzero x) ⊗ (α κ k)) ⊕ ((δc (fsuc fzero) x) ⊗ (β κ k))) ⊕ ((δc (fsuc (fsuc fzero)) x) ⊗ ((γ κ k) ⊕ (ΣE κ k)))

  -- 嵌入后的组合在 y = (a, b) 处的值
  val : (Fin 9 → Trit) → Pos 3 → Trit
  val κ (a , b) = (((δc a fzero) ⊗ (T₂ ⊗ (α κ b))) ⊕ ((δc a (fsuc fzero)) ⊗ (β κ b))) ⊕ ((δc a (fsuc (fsuc fzero))) ⊗ (γ κ b))

  -- 一项: 代入显式形状, 读出系数
  tm₀ : ∀ κ a b k → ((emb₂₀ κ fzero k) ⊗ (S₂₀ u v w (a , b) fzero k)) ≡ @TM0@
  tm₀ κ a b k = trans (cong (λ t → (emb₂₀ κ fzero k) ⊗ t) (S₂₀-eval u v w fzero a b k)) @TM0P@

  tm₁ : ∀ κ a b k → ((emb₂₀ κ (fsuc fzero) k) ⊗ (S₂₀ u v w (a , b) (fsuc fzero) k)) ≡ @TM1@
  tm₁ κ a b k = trans (cong (λ t → (emb₂₀ κ (fsuc fzero) k) ⊗ t) (S₂₀-eval u v w (fsuc fzero) a b k)) @TM1P@

  tm₂ : ∀ κ a b k → ((emb₂₀ κ (fsuc (fsuc fzero)) k) ⊗ (S₂₀ u v w (a , b) (fsuc (fsuc fzero)) k)) ≡ @TM2@
  tm₂ κ a b k = trans (cong (λ t → (emb₂₀ κ (fsuc (fsuc fzero)) k) ⊗ t) (S₂₀-eval u v w (fsuc (fsuc fzero)) a b k)) @TM2P@

  -- 一项: 提出公因子（δc b k 的固定指标在前, 正是 sumFin-δ 要的形式）
  st₀ : ∀ κ a b k → (@TM0@) ≡ @ST0@
  st₀ κ a b k = @ST0P@

  st₁ : ∀ κ a b k → (@TM1@) ≡ @ST1@
  st₁ κ a b k = @ST1P@

  st₂ : ∀ κ a b k → (@TM2@) ≡ @ST2@
  st₂ κ a b k = @ST2P@

  -- x = 0 那一行的和: T₂₀ 的那一部分给出 2·α κ b, 强制项给出 −[a = 2]·ΣE κ b
  row₀ : ∀ κ a b → sumFin (λ k → (emb₂₀ κ fzero k) ⊗ (S₂₀ u v w (a , b) fzero k)) ≡
         (((δc a fzero) ⊗ (T₂ ⊗ (α κ b))) ⊕ negate ((δc a (fsuc (fsuc fzero))) ⊗ (ΣE κ b)))
  row₀ κ a b = @ROW0@

  -- x = 1、x = 2 那两行的和: 强制项带因子 f₂₀ (δc x) = 0, 只剩 T₂₀ 的那一部分
  row₁ : ∀ κ a b → sumFin (λ k → (emb₂₀ κ (fsuc fzero) k) ⊗ (S₂₀ u v w (a , b) (fsuc fzero) k)) ≡
         ((δc a (fsuc fzero)) ⊗ (β κ b))
  row₁ κ a b = @ROW1@

  row₂ : ∀ κ a b → sumFin (λ k → (emb₂₀ κ (fsuc (fsuc fzero)) k) ⊗ (S₂₀ u v w (a , b) (fsuc (fsuc fzero)) k)) ≡
         ((δc a (fsuc (fsuc fzero))) ⊗ ((γ κ b) ⊕ (ΣE κ b)))
  row₂ κ a b = @ROW2@

  -- ★ 嵌入后的组合就是 val: 未知量的组合 ΣE 在 a = 2 处被消掉
  Wemb : ∀ κ y → (SG.W (emb₂₀ κ) y) ≡ (val κ y)
  Wemb κ (a , b) = @WEMB@

  -- 读数: y = (0, b)、(1, b)、(2, b) 处分别读出 2·α、β、γ
  val-readα : ∀ κ k → (val κ (fzero , k)) ≡ (T₂ ⊗ (α κ k))
  val-readα κ k = @VRA@

  val-readβ : ∀ κ k → (val κ (fsuc fzero , k)) ≡ (β κ k)
  val-readβ κ k = @VRB@

  val-readγ : ∀ κ k → (val κ (fsuc (fsuc fzero) , k)) ≡ (γ κ k)
  val-readγ κ k = @VRC@

-- ★★ 余项至少 9 项: 三个未知量无论取什么, 9 个组合 (a, b) ↦ [a = 0]·2α(b) + [a = 1]·β(b) + [a = 2]·γ(b) 线性无关
res-bound₂₀ : ∀ r₃ u v w → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (Res₂₀ u v w) r₃ → 9 ≤ r₃
res-bound₂₀ r₃ u v w ρ =
  span-bound (Pos 3) (Fin 3) (Fin 3) (S₂₀ u v w) r₃ RS.ρS 3 3 (λ x → x) (λ k → k) 9 RS.emb₂₀ RS.val RS.Wemb val-inj
  where
  module RS = ResSpan₂₀ u v w r₃ ρ
  -- 组合处处相同 ⟹ α、β、γ 相同 ⟹ 系数向量相同
  val-inj : ∀ κ κ' → (∀ y → (RS.val κ) y ≡ (RS.val κ') y) → ∀ j → κ j ≡ κ' j
  val-inj κ κ' h j = go (combine-surjective {3} {3} j)
    where
    v-eq : ∀ a b → (RS.val κ (a , b)) ≡ (RS.val κ' (a , b))
    v-eq a b = h (a , b)
    -- a = 0 处读到的是 2·α: 乘 2 可消去
    α-eq : ∀ k → (RS.α κ k) ≡ (RS.α κ' k)
    α-eq k = ⊗-cancel T₂ T₂≢T₀ _ _ (trans (sym (RS.val-readα κ k)) (trans (v-eq fzero k) (RS.val-readα κ' k)))
    β-eq : ∀ k → (RS.β κ k) ≡ (RS.β κ' k)
    β-eq k = trans (sym (RS.val-readβ κ k)) (trans (v-eq (fsuc fzero) k) (RS.val-readβ κ' k))
    γ-eq : ∀ k → (RS.γ κ k) ≡ (RS.γ κ' k)
    γ-eq k = trans (sym (RS.val-readγ κ k)) (trans (v-eq (fsuc (fsuc fzero)) k) (RS.val-readγ κ' k))
    go : Σ (Fin 3) (λ x → Σ (Fin 3) (λ k → (combine {3} {3} x k) ≡ j)) → κ j ≡ κ' j
    go (fzero , k , hij) = trans (sym (cong κ hij)) (trans (α-eq k) (cong κ' hij))
    go ((fsuc fzero) , k , hij) = trans (sym (cong κ hij)) (trans (β-eq k) (cong κ' hij))
    go ((fsuc (fsuc fzero)) , k , hij) = trans (sym (cong κ hij)) (trans (γ-eq k) (cong κ' hij))

--------------------------------------------------------------------------------
-- §4 主定理
--------------------------------------------------------------------------------

-- ★★ 轨道 20 的张量至少 12 项: 三次规范化 ⟹ 余项 r ∸ 3 项, 余项至少 9 项
--   写成显式投影而不是 with: 对 normalize₂₀ r ρ 做 with 抽象, 类型检查 25 分钟跑不完; 这一种写法 3 秒。
--   症状同 M32 记过的「with 抽象跑不完」, 但情形不同（那次是带 where 的定义里对依赖模式变量的项做 with; 这次是对模块应用的
--   规范化结果做 with）; M41 的 with normalize₅ r ρ 没有这个问题。原因我没有查明 [未验证]。
V₂₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ r → 12 ≤ r
V₂₀-bound r ρ =
  arith₃ 8 r (res-bound₂₀ (pred (pred (pred r))) (proj₁ uvw) (proj₁ (proj₂ uvw)) (proj₂ (proj₂ uvw)) (proj₂ n))
  where
  n = normalize₂₀ r ρ
  uvw = proj₁ n
'''

for _t in TM_STMT + ST_STMT:
    assert ' :* ' not in _t and ' :+ ' not in _t and ':- ' not in _t and 'conₜ' not in _t, _t
for _t in (STEPT, STEPP):
    # λ 体（到紧随的 '))) ' 之前的层）粗查: 第一个 '(cong (λ t → ' 之后到 '), (\(\w' 之前不得有环算符 —— 用括号深度切出 λ 体
    i = _t.index('(λ ') + 1
    dep = 0
    for j in range(i, len(_t)):
        if _t[j] == '(':
            dep += 1
        elif _t[j] == ')':
            dep -= 1
            if dep == 0:
                break
    body = _t[i:j]
    assert ' :* ' not in body and ' :+ ' not in body and ':- ' not in body and 'conₜ' not in body, body

# ---- 行和 ----
X0, X1, X2 = 'fzero', '(fsuc fzero)', '(fsuc (fsuc fzero))'
DA0, DA1 = '(δc a fzero)', '(δc a (fsuc fzero))'
FA = '(λ k → (α κ k) ⊗ (E₂₀ u v w b k))'
FB0 = '(λ k → ' + DA2 + ' ⊗ negate ((α κ k) ⊗ ' + Ebk + '))'
SUMT0 = 'sumFin (λ k → (emb₂₀ κ fzero k) ⊗ (S₂₀ u v w (a , b) fzero k))'
SUMT1 = 'sumFin (λ k → (emb₂₀ κ (fsuc fzero) k) ⊗ (S₂₀ u v w (a , b) (fsuc fzero) k))'
SUMT2 = 'sumFin (λ k → (emb₂₀ κ (fsuc (fsuc fzero)) k) ⊗ (S₂₀ u v w (a , b) (fsuc (fsuc fzero)) k))'
DA1b, DA2b = '(δc a (fsuc fzero))', '(δc a (fsuc (fsuc fzero)))'


def ROWEXP(c0, c1, c2):      # row₂₀ (δc x) a 的三项, c_i 是 f₂₀ⁱ (δc x) 的归约形
    return P(P(R(R(C2, c0), 'e0'), R(c1, 'e1')), R(c2, 'e2'))

RHS0 = TP(TA(DA0, TA('T₂', '(α κ b)')), NG(TA(DA2, '(ΣE κ b)')))
RHS1 = TA(DA1, '(β κ b)')
RHS2 = TA(DA2, P('(γ κ b)', '(ΣE κ b)'))
FILT = 'sumFin ' + FB0
ROW0 = TR('(sumFin-cong (tm₀ κ a b))', '(sumFin-cong (st₀ κ a b))',
          '(sumFin-add (λ k → (δc b k) ⊗ (' + RF0 + ' ⊗ (α κ k))) ' + FB0 + ')',
          CG(L('t', TP('t', FILT)), '(sumFin-δ (λ k → ' + RF0 + ' ⊗ (α κ k)) b)'),
          CG(L('t', TP(TA(RF0, '(α κ b)'), 't')), '(sumFin-scale ' + DA2 + ' (λ k → negate ((α κ k) ⊗ (E₂₀ u v w b k))))'),
          CG(L('t', TP(TA(RF0, '(α κ b)'), 't')), '(neg-sum ' + DA2 + ' ' + FA + ')'),
          SOLVE("a' d se e0 e1 e2",
                P(R(ROWEXP(C1, C0, C0), "a'"), ':- ' + R('d', 'se')),
                P(R('e0', R(C2, "a'")), ':- ' + R('d', 'se')),
                "(α κ b) " + DA2 + ' (ΣE κ b) ' + DA0 + ' ' + DA1b + ' ' + DA2b))
ROW1 = TR('(sumFin-cong (tm₁ κ a b))', '(sumFin-cong (st₁ κ a b))',
          '(sumFin-δ (λ k → ' + RF1 + ' ⊗ (β κ k)) b)',
          SOLVE('be e0 e1 e2', R(ROWEXP(C0, C1, C0), 'be'), R('e1', 'be'), '(β κ b) ' + DA0 + ' ' + DA1b + ' ' + DA2b))
ROW2 = TR('(sumFin-cong (tm₂ κ a b))', '(sumFin-cong (st₂ κ a b))',
          '(sumFin-δ (λ k → ' + RF2 + ' ⊗ ((γ κ k) ⊕ (ΣE κ k))) b)',
          SOLVE('ge se e0 e1 e2', R(ROWEXP(C0, C0, C1), P('ge', 'se')), R('e2', P('ge', 'se')), '(γ κ b) (ΣE κ b) ' + DA0 + ' ' + DA1b + ' ' + DA2b))
WEMB = TR('(sumFin-sum₃ (λ x → sumFin (λ k → (emb₂₀ κ x k) ⊗ (S₂₀ u v w (a , b) x k))))',
          CG(L('t', TP('t', TP(SUMT1, SUMT2))), '(row₀ κ a b)'),
          CG(L('t', TP(RHS0, TP('t', SUMT2))), '(row₁ κ a b)'),
          CG(L('t', TP(RHS0, TP(RHS1, 't'))), '(row₂ κ a b)'),
          SOLVE('e0 A d se e1 B G',
                P(P(R('e0', R(C2, 'A')), ':- ' + R('d', 'se')), P(R('e1', 'B'), R('d', P('G', 'se')))),
                P(P(R('e0', R(C2, 'A')), R('e1', 'B')), R('d', 'G')),
                DA0 + ' (α κ b) ' + DA2 + ' (ΣE κ b) ' + DA1 + ' (β κ b) (γ κ b)'))
VRA = SOLVE('A B G', P(P(R(C1, R(C2, 'A')), R(C0, 'B')), R(C0, 'G')), R(C2, 'A'), '(α κ k) (β κ k) (γ κ k)')
VRB = SOLVE('A B G', P(P(R(C0, R(C2, 'A')), R(C1, 'B')), R(C0, 'G')), 'B', '(α κ k) (β κ k) (γ κ k)')
VRC = SOLVE('A B G', P(P(R(C0, R(C2, 'A')), R(C0, 'B')), R(C1, 'G')), 'G', '(α κ k) (β κ k) (γ κ k)')

REP = {
    '@PB1@': PB1, '@PB2@': PB2, '@SL@': SL, '@GW@': GW, '@SEVAL@': SEVAL,
    '@TM0@': TM_STMT[0], '@TM1@': TM_STMT[1], '@TM2@': TM_STMT[2],
    '@TM0P@': TM0, '@TM1P@': TM(1), '@TM2P@': TM2,
    '@ST0@': ST_STMT[0], '@ST1@': ST_STMT[1], '@ST2@': ST_STMT[2],
    '@ST0P@': ST0, '@ST1P@': ST1, '@ST2P@': ST2,
    '@ROW0@': ROW0, '@ROW1@': ROW1, '@ROW2@': ROW2, '@WEMB@': WEMB,
    '@VRA@': VRA, '@VRB@': VRB, '@VRC@': VRC,
}
for k in sorted(REP, key=len, reverse=True):
    c = FILE.count(k)
    assert c >= 1, k
    t = REP[k]
    assert t.count('(') == t.count(')'), (k, t[:80])
    FILE = FILE.replace(k, t)
assert '@' not in '\n'.join(l for l in FILE.split('\n') if not l.strip().startswith('--')), [l for l in FILE.split('\n') if '@' in l][:3]
open(OUT, 'w', encoding='utf-8').write(FILE)
d = 0
ok = True
for n, l in enumerate(FILE.split('\n'), 1):
    c = l.split('--')[0]
    d += c.count('(') - c.count(')')
    if d < 0:
        print('负深度 at line', n, l[:80])
        ok = False
        break
print('M43 → %d 行, %d 字节; 末尾深度 %d %s' % (FILE.count('\n') + 1, len(FILE.encode('utf-8')), d, 'OK' if (ok and d == 0) else 'FAIL'))
