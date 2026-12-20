#!/usr/bin/env python3
"""gen_method_chain.py — CheckMethodChain.agda 与 neg/ 的生成器（方法论依赖链, 2026-12-20）。

## 生成什么
  --write-check   ../CheckMethodChain.agda（kernel_checks 顶层, run_checks.sh 会跑到）
  --write-neg     neg/Neg*.agda（run_neg_controls.py 按事先定死的判据逐份判）
  都不给时只核对: 盘上文件与本脚本重新生成的逐字相同（退出码 0 = 相同）。

## 链是什么（九个模块, 都是 2026-12-20 新建的）
  M1 Algebra/FieldTower/FrobeniusIter          域元素层 σⁿ（GF(27) 周期 3、GF(9) 周期 2）
  M2 Algebra/RingTheory/NewtonIdentity          抽象交换环上的两根牛顿恒等式 + ℤ 实例
  M3 Algebra/RingTheory/DiscriminantMatch       t² + 3s² = 4q ⟺ Δ = −3s² ⟺ Z[ω] 元素
  M4 Application/Problems/RH/WitnessViaFrobenius 核心桥: t-rec = tr(πⁿ⁺¹)、见证 = |tr πⁿ| / |im πⁿ|
  M5 Application/Problems/RH/BoundaryFrobenius  边界: t = 0、偶扩张处 Z[ω] 里没有这样的元素
  M6 Application/Problems/RH/BoundarySquare     边界的几何含义: −9ᵏ 在 Z[ω] 里不是平方、在 ℤ[i] 里是平方
                                                （2026-12-20 第二批, P0; 复用 M4 / M5 / M3 与 Foundation/Gaussian）
  M7 Application/Problems/RH/EigenPowerNorm      本征值幂的推广: E2 / E6 / E2-9 在一切 n 上的迹递推与范数恒等式
                                                （2026-12-20 第二批, P1a; 不改 M4）
  M8 Algebra/FieldTower/FrobIterC4          GF(9) 桥: frobIter9 落到 C₄ = ⟨α⟩ 上, 偶数次恒等、奇数次取逆
                                                （2026-12-20 第三批, P1b; 接 M1 与 Algebra/GF9FrobeniusC4）
  M9 Logic/FrobIterBridge27                  状态层干净桥: frob27-iter 经 st27-toGF 就是 frobIter, 周期 3
                                                （2026-12-20 第三批, P1b; 不 import Group81）
  M1 与 M4 互不 import（域元素层与本征值层之间库内没有桥, 规范也禁止）。

## 检查件做什么（三件事, 与其它检查件相同: 重述签名、内核读数、负对照）
  §A 每个模块的顶层签名逐字重述（类型文本取自库内源文件）, 右值是库内的证明。
     M2 抽象部分（参数化模块 Newton 里）不能逐字重述, 改在 ℤ 实例上转写, 单独标明。
  §B 闭读数: 数由本脚本的 Python 镜像算出——镜像逐字照库内定义抄（Eisenstein.agda 的乘法 /
     共轭 / 范数, BSD_L3 的 t-rec, Witness 的 wt / ws, NoNormPrelude 的 pow3 / dub, GF27 / GF9 的
     σ 与乘法）, 并全枚举核对它声称的恒等式。
  §C 闭包见证: 核心桥的定理类型里出现的被桥接对象（BSD_L3.t-rec、Witness.wt / ws、WeilRigidity.alpha-E1、
     NoNormT0Even 的 pow3 / dub / no-norm-t0-even）各占一条; 定量的闭包实测见 measure_closure.py。
  每条负对照在检查件里有一个能编译的对应条目, 两者只差一个子项（生成器保证）。

## 纪律
  数值不手打: 检查件里的每个数字要么由本脚本算出, 要么逐字取自库内源文件——取来后必与 Python 算出的值对账,
  对不上就中止（check_mirror）。负对照的「错值」也由本脚本算出, 并断言 ≠ 真值。

## 这是索引 / 回归件, 不是验证工具
  类型重述只说明库里有这个类型的项（那本来就是内核的结论）, 读数只说明闭项归约出的数与镜像一致。
  判据的权威顺序: 类型检查器 > proof_dag 台账 > 本检查件。

用法:
  python3 -I gen_method_chain.py                 # 只核对
  python3 -I gen_method_chain.py --write-check --write-neg
"""
from __future__ import annotations

import argparse
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
KC = os.path.dirname(HERE)
ROOT = os.path.abspath(os.path.join(KC, "..", ".."))
CHECK = os.path.join(KC, "CheckMethodChain.agda")
NEG = os.path.join(HERE, "neg")
OPTIONS = "{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}"
MARKER = "-- 篡改点（内核的报错必须落在这一段里）"
DATE = "2026-12-20"


def src(root, mod):
    return os.path.join(root, "src", *mod.split(".")) + ".agda"


# 九个模块与其要重述的顶层签名（★ 定理与它们直接依赖的定义）
MODULES = [
    ("Sovereign.Algebra.FieldTower.FrobeniusIter", "FrobIter", [
        "pow27", "pow27-add", "frobIter", "frobIter-char", "frobIter-add", "frobIter-mul", "frobIter-comp",
        "frobIter-period", "frobIter-period-add", "frobIter-order-1", "frobIter-order-2",
        "frobIter9", "gf9-pow-add", "frobIter9-char", "frobIter9-add", "frobIter9-mul", "frobIter9-comp",
        "frobIter9-period", "frobIter9-period-add", "frobIter9-order-1"]),
    ("Sovereign.Algebra.RingTheory.NewtonIdentity", "NewtonId", [
        "powℤ", "traceSumℤ", "traceRecℤ", "newton-rec", "traceRecℤ-sound"]),
    ("Sovereign.Algebra.RingTheory.DiscriminantMatch", "DiscMatch", [
        "t-s-same-parity", "discrm", "disc-match→", "disc-match←", "four-norm", "disc-not-match-q9",
        "discrm-to-Zomega", "pair-to-Zomega", "disc-to-Zomega"]),
    ("Sovereign.Application.Problems.RH.WitnessViaFrobenius", "WitnessViaFrob", [
        "powᵉ", "powᵉ-add", "conj-pow", "norm-pow", "frobα", "pow-even", "pow-odd", "norm-alphaPow",
        "witnessFromAlpha", "t-rec≡traceRecℤ", "t-rec-as-trace", "trace-sum-eq", "wvf-t-rec-re", "trace-pow",
        "t-rec-frobα", "witness-is-Frobenius-power", "witnessFromAlpha-matches-t-rec",
        "witness-sat-via-Frobenius", "weil-norm-from-alpha"]),
    ("Sovereign.Application.Problems.RH.BoundaryFrobenius", "BoundaryFrob", [
        "toN", "bridge", "toN-mul", "no-t0even-ℤ", "disc-not-match-t0", "disc-not-match-q9-via-NoNorm",
        "trace-zero-key", "no-trace-zero-Zomega", "no-t0-n0-ℕ", "no-t0-n0-ℤ", "no-trace-zero-n0"]),
    ("Sovereign.Application.Problems.RH.BoundarySquare", "BoundarySq", [
        "bsq-pow3-add", "bsq-pow3-sq", "bsq-pow3-suc-aux", "bsq-pow3-suc", "bsq-sum-zero", "bsq-shift",
        "bsq-pos≢neg", "bsq-sq-neg", "bsq-zero-product", "bsq-eis-inj", "char-poly", "trace-zero-square",
        "bsq-im-identity", "bsq-norm-add", "bsq-square-root-split",
        "no-square-in-Zomega", "square-in-Zomega-odd", "square-in-Gaussian"]),
    ("Sovereign.Application.Problems.RH.EigenPowerNorm", "EigenPow", [
        "ep-pow9", "ep-t-rec-trace", "ep-t-rec-E2", "ep-t-rec-E6", "ep-t-rec-E2-9", "ep-norm-pow3",
        "ep-norm-pow-E2", "ep-norm-pow-E6", "ep-norm-pow-E2-9", "ep-weil-norm-gen", "ep-witness-from-norm",
        "ep-weil-norm-E2", "ep-weil-norm-E6", "ep-weil-norm-E2-9", "ep-alpha-E6-sq", "ep-alpha-E6-cube",
        "ep-alpha-E2-sq-unit"]),
    ("Sovereign.Algebra.FieldTower.FrobIterC4", "FrobIterC4", [
        "c4-alphaPow-pow", "c4-even", "c4-odd", "c4-sigma", "c4-odd-inverse", "c4-even-square"]),
    ("Sovereign.Logic.FrobIterBridge27", "FrobIterB27", [
        "frob27-iter", "frob27-iter-toGF", "frob27-iter-add", "frob27-iter-period"]),
]

# 只引用、不修改的既有件：它们的定义形状一变，镜像就失配，生成器中止。
GUARDS = {
    "Sovereign.Application.Problems.BSD.BSD_L3": [
        "step q t1 tn1 tn = (t1 * tn1) - (q * tn)",
        "t-rec q t1 zero       = t1",
        "t-rec q t1 (suc zero) = (t1 * t1) - (+ 2 * q)",
        "t-rec q t1 (suc (suc n)) = step q t1 (t-rec q t1 (suc n)) (t-rec q t1 n)"],
    "Sovereign.Application.Problems.RH.Witness": [
        "wt zero = 2", "wt (suc zero) = 0", "wt (suc (suc n)) = 3 * wt n",
        "ws zero = 0", "ws (suc zero) = 2", "ws (suc (suc n)) = 3 * ws n",
        "Sat n = wt n * wt n + 3 * (ws n * ws n) ≡ 4 * pow3 n"],
    "Sovereign.Application.Problems.RH.NoNormT0Even": [
        "pow3 zero    = suc zero", "pow3 (suc e) = 3 * pow3 e",
        "dub n = n + n", "dub-suc m = cong suc (+-suc m m)",
        "¬tri-suc : ∀ x y → tri x ≡ suc (tri y) → ⊥",
        "(+ a)       *ℤ (+ b)       = + (a * b)",
        "(+ zero)    *ℤ (-[1+ b ])  = + zero",
        "(+ suc a)   *ℤ (-[1+ b ])  = -[1+ (a + suc a * b) ]",
        "(-[1+ a ])  *ℤ (+ zero)    = + zero",
        "(-[1+ a ])  *ℤ (+ suc b)   = -[1+ (a + suc a * b) ]",
        "(-[1+ a ])  *ℤ (-[1+ b ])  = + (suc a * suc b)",
        "ℤpow3 e = + (pow3 e)",
        "¬ (Σ ℤ (λ s → (+ 3) *ℤ (s *ℤ s) ≡ (+ 4) *ℤ ℤpow3 (suc (suc (dub m)))))",
        "no-sq-4pow3-odd : ∀ (m : Nat) (s : Nat) → s * s ≢ 4 * pow3 (suc (dub m))"],
    "Sovereign.Foundation.Eisenstein": [
        "eis a b +ᵉ eis c d = eis (a + c) (b + d)",
        "eis a b *ᵉ eis c d = eis (a * c - b * d) (a * d + b * c - b * d)",
        "conjᵉ (eis a b) = eis (a - b) ((+ 0) - b)",
        "normᵉ (eis a b) = a * a - a * b + b * b",
        "norm-form : ∀ x → x *ᵉ conjᵉ x ≡ eis (normᵉ x) 0ℤ"],
    "Sovereign.Application.Problems.RH.WeilRigidity": [
        "q3 : ℤ; q3 = + 3",
        "t1-E1 : ℤ; t1-E1 = + 4 - + 4", "t1-E2 : ℤ; t1-E2 = + 4 - + 7", "t1-E6 : ℤ; t1-E6 = + 4 - + 1",
        "t2-E2 : ℤ; t2-E2 = t1-E2 * t1-E2 - (+ 2 * q3)",
        "alpha-E1 = eis (+ 1) (+ 2)", "alpha-E2 = eis (-[1+ 0 ]) (+ 1)",
        "alpha-E6 = eis (+ 2) (+ 1)", "alpha-E2-9 = eis (+ 3) (+ 3)",
        "norm-product-E1 : alpha-E1 *ᵉ conjᵉ alpha-E1 ≡ 3ᵉ",
        "norm-product-E2-9 : alpha-E2-9 *ᵉ conjᵉ alpha-E2-9 ≡ eis (+ 9) (+ 0)"],
    "Sovereign.Algebra.FieldTower.GF27": [
        "alpha = T₀ , T₁ , T₀",
        "frobenius (a , b , c) = ((a ⊕ negate b) ⊕ c) , (b ⊕ c) , c",
        "frobenius-is-cube : ∀ x → frobenius x ≡ x *gf27 (x *gf27 x)",
        "frobenius³-id : ∀ x → frobenius (frobenius (frobenius x)) ≡ x"],
    "Sovereign.Algebra.FieldTower.GF9": [
        "galoisConjugate (a , b) = a , negate b",
        "alpha = T₀ , T₁",
        "gf9-pow x zero = gf9-one", "gf9-pow x (suc n) = x *gf9 gf9-pow x n",
        "frobenius-is-cube : ∀ x → galoisConjugate x ≡ x *gf9 (x *gf9 x)"],
    "Sovereign.Foundation.Gaussian": [
        "z0 = + 0",
        "gi a b *ᵢ gi c d = gi (a * c - b * d) (a * d + b * c)"],
}
# 新模块自己的递归子句（镜像照它们抄）
GUARDS["Sovereign.Algebra.FieldTower.FrobeniusIter"] = [
    "pow27 x zero = G27.gf27-one", "pow27 x (suc n) = x G27.*gf27 pow27 x n",
    "frobIter zero x = x", "frobIter (suc n) x = G27.frobenius (frobIter n x)",
    "frobIter9 zero x = x", "frobIter9 (suc n) x = G9.galoisConjugate (frobIter9 n x)"]
GUARDS["Sovereign.Algebra.RingTheory.NewtonIdentity"] = [
    "pow zero x = 1#", "pow (suc n) x = x * pow n x",
    "traceRec α β zero          = α + β",
    "traceRec α β (suc zero)    = (α + β) * (α + β) + (- ((1# + 1#) * (α * β)))",
    "traceRec α β (suc (suc n)) = (α + β) * traceRec α β (suc n) + (- ((α * β) * traceRec α β n))"]
GUARDS["Sovereign.Algebra.RingTheory.DiscriminantMatch"] = [
    "discrm t q = t ℤm.* t ℤm.- (ℤm.+ 4) ℤm.* q",
    "traceᵉ (eis a b) = (ℤm.+ 2) ℤm.* a ℤm.- b", "imᵉ (eis a b) = b"]
GUARDS["Sovereign.Application.Problems.RH.WitnessViaFrobenius"] = [
    "frobα = alpha-E1", "traceRecᵉ α n = Nᵉ.traceRec α (conjᵉ α) n",
    "witnessFromAlpha n α h =",
    "traceᵉ α , imᵉ α , trans (sym (four-norm α)) (cong (λ z → (ℤm.+ 4) ℤm.* z) h)"]
GUARDS["Sovereign.Application.Problems.RH.BoundaryFrobenius"] = [
    "toN (+ n)        = N.+ n", "toN (-[1+ n ])   = N.-[1+ n ]"]
# 第二批（2026-12-20）: M6 BoundarySquare
GUARDS["Sovereign.Application.Problems.RH.BoundarySquare"] = [
    "bsq-pow3-add zero b = sym (ℕp.*-identityˡ (pow3 b))",
    "bsq-pow3-suc-aux e zero eq = ⊥-elim (G.pow3-pos e eq)",
    "trace-zero-square (E.eis a b) h = subst P (sym h′) (cong₂ E.eis e-re e-im)",
    "no-square-in-Zomega k (E.eis a b , e)",
    "  M4.powᵉ (suc (dub k)) M4.frobα ,",
    "GI.gi GI.z0 (ℤm.+ (pow3 k)) , cong₂ GI.gi e-re e-im"]
# 第二批（2026-12-20）: M7 EigenPowerNorm
GUARDS["Sovereign.Application.Problems.RH.EigenPowerNorm"] = [
    "ep-pow9 zero = refl",
    "ep-t-rec-trace α n = M4.wvf-re-inj (M4.trace-pow α n)",
    "ep-norm-pow3 α h n =",
    "ep-weil-norm-gen α q t s hn ht hs =",
    "ep-alpha-E2-sq-unit = refl"]

# 第三批（2026-12-20）: P1b 的两座桥与它们接的既有件
GUARDS["Sovereign.Algebra.GF9FrobeniusC4"] = [
    'alphaPow zero                = gf9-one',
    'alphaPow (suc (suc (suc zero))) = (alpha *gf9 alpha) *gf9 alpha',
    'inv4 zero                       = zero',
    'inv4 (suc zero)                 = suc (suc (suc zero))',
    'frob9-c4-action : ∀ k → galoisConjugate (alphaPow k) ≡ alphaPow (inv4 k)',
    'frob9-c4-inverse : ∀ k → alphaPow k *gf9 galoisConjugate (alphaPow k) ≡ gf9-one']
GUARDS["Sovereign.Logic.State27"] = [
    'st27-toGF (a , b , c) = (fin3ToTrit a , fin3ToTrit b , fin3ToTrit c)',
    'gfTo-st27 (a , b , c) = (tritToFin3 a , tritToFin3 b , tritToFin3 c)',
    'gfTo-st27-toGF : ∀ s → gfTo-st27 (st27-toGF s) ≡ s']
GUARDS["Sovereign.Logic.Transition27"] = [
    'frob27 s = gfTo-st27 (frobenius (st27-toGF s))',
    'frob27-toGF : ∀ s → st27-toGF (frob27 s) ≡ frobenius (st27-toGF s)',
    'frob27³ : ∀ s → frob27 (frob27 (frob27 s)) ≡ s']
GUARDS["Sovereign.Logic.TransInv27"] = [
    'st27-toGF-inj : ∀ s t → st27-toGF s ≡ st27-toGF t → s ≡ t']
GUARDS["Sovereign.Algebra.FieldTower.FrobIterC4"] = [
    'c4-alphaPow-pow (suc (suc (suc zero))) =',
    'c4-even (suc m) k =',
    'c4-odd m k = trans (cong G9.galoisConjugate (c4-even m k)) (C4.frob9-c4-action k)',
    'c4-sigma k = C4.frob9-c4-action k',
    'c4-odd-inverse m k =',
    'c4-even-square m k = cong (λ z → C4.alphaPow k G9.*gf9 z) (c4-even m k)']
GUARDS["Sovereign.Logic.FrobIterBridge27"] = [
    'frob27-iter zero s = s',
    'frob27-iter (suc n) s = T.frob27 (frob27-iter n s)',
    'frob27-iter-toGF (suc n) s =',
    'frob27-iter-add (suc m) n s = cong T.frob27 (frob27-iter-add m n s)',
    'frob27-iter-period n s =',
    'TI.st27-toGF-inj (frob27-iter (n + 3) s) (frob27-iter n s)']


def check_mirror(root):
    """库内定义的形状变了就中止（SystemExit）。"""
    for mod, needles in GUARDS.items():
        p = src(root, mod)
        if not os.path.exists(p):
            raise SystemExit("镜像失配: 找不到 %s" % p)
        text = open(p, encoding="utf-8").read()
        for n in needles:
            if n not in text:
                raise SystemExit("镜像失配: %s 里找不到这一行 / 片段:\n    %s" % (p, n))


# ---------------------------------------------------------------- Python 镜像（逐字照定义抄）
def pow3(e):                      # NoNormPrelude.pow3
    return 1 if e == 0 else 3 * pow3(e - 1)


def dub(n):                       # NoNormPrelude.dub
    return n + n


def wt(n):                        # Witness.wt
    return 2 if n == 0 else 0 if n == 1 else 3 * wt(n - 2)


def ws(n):                        # Witness.ws
    return 0 if n == 0 else 2 if n == 1 else 3 * ws(n - 2)


def t_rec(q, t1, n):              # BSD_L3.t-rec
    r = [t1, t1 * t1 - 2 * q]
    for k in range(2, n + 1):
        r.append(t1 * r[k - 1] - q * r[k - 2])
    return r[n]


def e_mul(x, y):                  # Eisenstein.agda _*ᵉ_（a + bω)(c + dω) = (ac − bd) + (ad + bc − bd)ω
    (a, b), (c, d) = x, y
    return (a * c - b * d, a * d + b * c - b * d)


def i_mul(x, y):                  # Gaussian.agda _*ᵢ_ (a + bi)(c + di) = (ac − bd) + (ad + bc)i
    (a, b), (c, d) = x, y
    return (a * c - b * d, a * d + b * c)


def e_box(bound):                 # Z[ω] 里 |a|, |b| ≤ bound 的元素（有界枚举用; 界为什么够见 e_square_root_bound）
    return [(a, b) for a in range(-bound, bound + 1) for b in range(-bound, bound + 1)]


def e_square_root_bound(P):
    """若 (a + bω)² = −P（P > 0）, 取范数: N(a + bω)² = N(−P) = P², 故 a² − ab + b² = P。
    由 (a − b)² ≥ 0 得 a² + b² ≤ 2P, 故 |a|, |b| ≤ ⌊√(2P)⌋。
    返回 ⌊√(2P)⌋: 在 e_box(⌊√(2P)⌋) 里枚举「−P 是不是平方」是完备的。"""
    assert P > 0
    return math.isqrt(2 * P)


def e_conj(x):                    # conjᵉ (eis a b) = eis (a − b) (0 − b)
    a, b = x
    return (a - b, -b)


def e_norm(x):                    # normᵉ (eis a b) = a² − ab + b²
    a, b = x
    return a * a - a * b + b * b


def e_trace(x):                   # DiscriminantMatch.traceᵉ (eis a b) = 2a − b
    a, b = x
    return 2 * a - b


def e_pow(n, x):
    r = (1, 0)
    for _ in range(n):
        r = e_mul(x, r)
    return r


def n_mul(x, y):                  # NoNormT0Even 的 _*ℤ_（这里用 Python 的 int 表示它的 ℤ）
    return x * y


def discrm(t, q):                 # DiscriminantMatch.discrm
    return t * t - 4 * q


def mul27(x, y):                  # GF27.agda _*gf27_（系数 mod 3）
    (a, b, c), (d, e, f) = x, y
    return (((a * d - (b * f + c * e)) % 3),
            ((a * e + b * d) + (b * f + (c * e - c * f))) % 3,
            ((a * f + b * e) + (c * d + c * f)) % 3)


def frob27(x):                    # GF27.frobenius
    a, b, c = x
    return ((a - b + c) % 3, (b + c) % 3, c)


def mul9(x, y):                   # GF9.agda _*gf9_
    (a, b), (c, d) = x, y
    return ((a * c - b * d) % 3, (a * d + b * c) % 3)


def frob9(x):                     # GF9.galoisConjugate
    a, b = x
    return (a, (-b) % 3)


def powf(mul, one, x, n):
    r = one
    for _ in range(n):
        r = mul(x, r)
    return r


def it(f, x, n):
    for _ in range(n):
        x = f(x)
    return x



def f3_to_tr(k):                    # Base.fin3ToTrit（Trit 的下标 0 / 1 / 2 = T₀ / T₁ / T₂）
    return k


def tr_to_f3(k):                    # Base.tritToFin3
    return k


def st27_toGF(x):                   # Logic.State27.st27-toGF（三元组逐坐标换编码; 镜像里两种编码同为 0/1/2）
    return tuple(f3_to_tr(v) for v in x)


def gfTo_st27(x):                   # Logic.State27.gfTo-st27
    return tuple(tr_to_f3(v) for v in x)


def frob27_state(x):                # Logic.Transition27.frob27 = gfTo-st27 ∘ frobenius ∘ st27-toGF
    return gfTo_st27(frob27(st27_toGF(x)))


def inv4(k):                        # Algebra.GF9FrobeniusC4.inv4（k ↦ −k mod 4）
    return (-k) % 4


E27 = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]
E9 = [(a, b) for a in range(3) for b in range(3)]
PI = (1, 2)                        # WeilRigidity.alpha-E1 = eis (+ 1) (+ 2)
ALPHA27 = (0, 1, 0)                # GF27.alpha
ALPHA9 = (0, 1)                    # GF9.alpha
C4TAB = [powf(mul9, (1, 0), ALPHA9, k) for k in range(4)]   # Algebra.GF9FrobeniusC4.alphaPow（C₄ 的幂表）


def check_identities():
    """镜像声称的恒等式, 全枚举核对。任何一条不成立就不生成。"""
    # M4: t-rec 3 0 n = tr(πⁿ⁺¹); wt / ws = |tr πⁿ| / |im πⁿ|; N(πⁿ) = 3ⁿ
    assert e_norm(PI) == 3 and e_trace(PI) == 0
    for n in range(0, 8):
        p = e_pow(n + 1, PI)
        assert t_rec(3, 0, n) == e_trace(p), n
        assert wt(n + 1) == abs(e_trace(p)) and ws(n + 1) == abs(p[1]), n
        assert e_norm(e_pow(n, PI)) == pow3(n), n
        assert wt(n) * wt(n) + 3 * ws(n) * ws(n) == 4 * pow3(n), n          # Sat
    # M2: 幂和满足牛顿递推（α = 3, β = 5, 以及一批负值）
    for a, b in ((3, 5), (3, -5), (-2, 7), (0, 4)):
        for n in range(0, 6):
            s = lambda k: a ** k + b ** k
            assert s(n + 2) == (a + b) * s(n + 1) - (a * b) * s(n), (a, b, n)
        # traceRec 的三个子句
        r0, r1 = a + b, (a + b) * (a + b) - 2 * (a * b)
        assert r0 == a + b and r1 == a * a + b * b
    # M3: 4·N = tr² + 3·im²; 判别式匹配的两个方向; 同奇偶
    for a in range(-6, 7):
        for b in range(-6, 7):
            x = (a, b)
            assert 4 * e_norm(x) == e_trace(x) ** 2 + 3 * b * b, x
            for t, s, q in ((3, 1, 3), (5, 1, 7), (0, 2, 3), (2, 0, 1)):
                if t * t + 3 * s * s == 4 * q:
                    assert discrm(t, q) == -(3 * s * s), (t, s, q)
    assert 3 * 3 + 3 * 1 * 1 == 4 * 3 and 5 * 5 + 3 * 1 * 1 == 4 * 7
    assert discrm(0, 9) == -36 and discrm(0, 81) == -324
    # M1: σ(x) = x³、σ 保加乘、σ³ = id（GF27 全 27 元）; σⁿ = x^(3ⁿ)
    for x in E27:
        assert frob27(x) == mul27(x, mul27(x, x)), x
        assert it(frob27, x, 3) == x
        for n in range(6):
            assert it(frob27, x, n) == powf(mul27, (1, 0, 0), x, 3 ** n), (n, x)
        for y in E27:
            assert frob27(tuple((p + q) % 3 for p, q in zip(x, y))) == tuple((p + q) % 3 for p, q in zip(frob27(x), frob27(y)))
            assert frob27(mul27(x, y)) == mul27(frob27(x), frob27(y))
    for x in E9:
        assert frob9(x) == mul9(x, mul9(x, x)), x
        assert it(frob9, x, 2) == x
        for n in range(6):
            assert it(frob9, x, n) == powf(mul9, (1, 0), x, 3 ** n), (n, x)
    assert it(frob27, ALPHA27, 2) != ALPHA27 and frob27(ALPHA27) != ALPHA27 and frob9(ALPHA9) != ALPHA9
    # M5: 3s² = 4·3^(2m+2) 无解; 「范数 3ⁿ、迹 0」只在奇数 n 存在; 3s² = 4 无解
    for m in range(0, 5):
        assert all(3 * s * s != 4 * pow3(dub(m) + 2) for s in range(0, 300))
    assert all(3 * s * s != 4 for s in range(0, 10))
    exist = [n for n in range(0, 8)
             if any(e_norm((a, b)) == pow3(n) and e_trace((a, b)) == 0 for a in range(-60, 61) for b in range(-60, 61))]
    assert exist == [1, 3, 5, 7], exist                   # 只有奇数 n 有解（n = 7 的解是 27 + 54ω）
    assert e_norm(PI) == 3 and e_trace(PI) == 0


    # M8: alphaPow k = αᵏ（k = 0 … 3）; σⁿ 在 C₄ 上: n 偶 = 恒等, n 奇 = 取逆; x·σ^(奇)(x) = 1, x·σ^(偶)(x) = x²
    assert C4TAB == [(1, 0), ALPHA9, mul9(ALPHA9, ALPHA9), mul9(mul9(ALPHA9, ALPHA9), ALPHA9)]
    for k in range(4):
        for n in range(8):
            assert it(frob9, C4TAB[k], n) == C4TAB[k if n % 2 == 0 else inv4(k)], (k, n)
        assert mul9(C4TAB[k], it(frob9, C4TAB[k], 3)) == (1, 0)
        assert mul9(C4TAB[k], it(frob9, C4TAB[k], 4)) == mul9(C4TAB[k], C4TAB[k])
    # M9: 状态层迭代 = 域元素层迭代（经 st27-toGF, 全部 27 个状态）; 周期 3
    for x in E27:
        for n in range(6):
            assert it(frob27_state, x, n) == it(frob27, x, n), (n, x)
            assert it(frob27_state, x, n + 3) == it(frob27_state, x, n), (n, x)
    assert it(frob27_state, ALPHA27, 2) != ALPHA27 and frob27_state(ALPHA27) != ALPHA27


# ---------------------------------------------------------------- Agda 字面量
def nat(n):
    """stdlib ℕ 的字面量（suc / zero）。"""
    return "zero" if n == 0 else "(suc " + nat(n - 1) + ")"      # n ≥ 1 一律加括号（实参位置）



def fin(n):
    """Fin 的字面量（检查件里 Fin 的构造子叫 fzero / fsuc; 每层加括号）。"""
    return "fzero" if n == 0 else "(fsuc " + fin(n - 1) + ")"


def lit(z):
    """stdlib ℤ 的字面量（Data.Integer）。"""
    return "+ %d" % z if z >= 0 else "-[1+ %d ]" % (-z - 1)


def nlit(z):
    """NoNormT0Even 自带 ℤ 的字面量。"""
    return "N.+ %d" % z if z >= 0 else "N.-[1+ %d ]" % (-z - 1)


TR = {0: "T₀", 1: "T₁", 2: "T₂"}


def t27(x):
    return "(" + " , ".join(TR[v] for v in x) + ")"


def t9(x):
    return "(" + " , ".join(TR[v] for v in x) + ")"


READINGS_HEADER = """module Readings where
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_)
open import Data.Integer using (ℤ; +_; -[1+_]; 0ℤ)
import Data.Integer as ℤm
open import Data.Product using (_,_; _×_; ∃; ∃₂; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym)
open import Sovereign.Base.Trit using (T₀; T₁; T₂)
import Sovereign.Foundation.Eisenstein as E
import Sovereign.Algebra.FieldTower.GF27 as G27
import Sovereign.Algebra.FieldTower.GF9 as G9
import Sovereign.Algebra.FieldTower.FrobeniusIter as F
import Sovereign.Algebra.RingTheory.NewtonIdentity as N2
import Sovereign.Algebra.RingTheory.DiscriminantMatch as D
import Sovereign.Application.Problems.BSD.BSD_L3 as B
import Sovereign.Application.Problems.RH.Witness as W
import Sovereign.Application.Problems.RH.WeilRigidity as WR
import Sovereign.Application.Problems.RH.NoNormT0Even as N
open N.NoNormPrelude using (pow3; dub)
import Sovereign.Application.Problems.RH.WitnessViaFrobenius as M4
import Sovereign.Application.Problems.RH.BoundaryFrobenius as M5
import Sovereign.Foundation.Gaussian as GI
import Sovereign.Application.Problems.RH.BoundarySquare as S
import Sovereign.Application.Problems.RH.EigenPowerNorm as EP
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
import Sovereign.Algebra.GF9FrobeniusC4 as C4
import Sovereign.Logic.State27 as S27
import Sovereign.Logic.Transition27 as T27
import Sovereign.Algebra.FieldTower.FrobIterC4 as C4B
import Sovereign.Logic.FrobIterBridge27 as FB
one two three four six seven : ℕ
one = suc zero
two = suc one
three = suc two
four = suc three
six = suc (suc four)
seven = suc (suc (suc four))
"""

NEG_HEADER = OPTIONS + "\n" + READINGS_HEADER.replace("module Readings where", "module @NAME@ where", 1)


def readings():
    """§B 的条目: (名字, 类型文本, 证明文本)。数字全部出自镜像。"""
    R = []
    add = R.append
    # ---- M1
    k = 2
    assert it(frob27, ALPHA27, k) == powf(mul27, (1, 0, 0), ALPHA27, 3 ** k)
    add(("chk-iter2-alpha", "F.frobIter two G27.alpha ≡ " + t27(it(frob27, ALPHA27, k)), "refl"))
    add(("chk-char2-alpha", "F.frobIter two G27.alpha ≡ F.pow27 G27.alpha (three ^ two)",
         "F.frobIter-char two G27.alpha"))
    add(("chk-iter4-alpha", "F.frobIter four G27.alpha ≡ " + t27(it(frob27, ALPHA27, 4)), "refl"))
    add(("chk-period-4", "F.frobIter (four + 3) G27.alpha ≡ F.frobIter four G27.alpha",
         "F.frobIter-period-add four G27.alpha"))
    add(("chk-period-0", "F.frobIter (zero + 3) G27.alpha ≡ F.frobIter zero G27.alpha",
         "F.frobIter-period-add zero G27.alpha"))
    assert it(frob27, ALPHA27, 7) == it(frob27, ALPHA27, 4)
    add(("chk-period-4-closed", "F.frobIter seven G27.alpha ≡ " + t27(it(frob27, ALPHA27, 7)),
         "F.frobIter-period-add four G27.alpha"))
    add(("chk-cube-alpha", "G27.frobenius G27.alpha ≡ " + t27(frob27(ALPHA27)), "refl"))
    add(("chk-period9-0", "F.frobIter9 (zero + 2) G9.alpha ≡ F.frobIter9 zero G9.alpha",
         "F.frobIter9-period-add zero G9.alpha"))
    x9 = (1, 2)
    add(("chk-iter9-1", "F.frobIter9 (suc zero) " + t9(x9) + " ≡ " + t9(it(frob9, x9, 1)), "refl"))
    add(("chk-order-2", "F.frobIter two G27.alpha ≡ G27.alpha → ⊥", "F.frobIter-order-2"))
    add(("chk-order9-1", "F.frobIter9 (suc zero) G9.alpha ≡ G9.alpha → ⊥", "F.frobIter9-order-1"))
    # ---- M2
    for n in range(0, 5):
        add(("chk-ts-3-5-%d" % n, "N2.traceSumℤ (+ 3) (+ 5) %s ≡ %s" % (nat(n), lit(3 ** n + 5 ** n)), "refl"))
    add(("chk-newton-3-5",
         "N2.traceSumℤ (+ 3) (+ 5) 4 ≡ ((+ 3) ℤm.+ (+ 5)) ℤm.* N2.traceSumℤ (+ 3) (+ 5) (suc two)"
         " ℤm.- ((+ 3) ℤm.* (+ 5)) ℤm.* N2.traceSumℤ (+ 3) (+ 5) two",
         "N2.newton-rec (+ 3) (+ 5) two"))
    assert 3 ** 4 + 5 ** 4 == 8 * (3 ** 3 + 5 ** 3) - 15 * (3 ** 2 + 5 ** 2)
    add(("chk-tracerec-3-5", "N2.traceRecℤ (+ 3) (+ 5) three ≡ N2.traceSumℤ (+ 3) (+ 5) four",
         "N2.traceRecℤ-sound (+ 3) (+ 5) three"))
    add(("chk-tracerec-3-5-closed", "N2.traceRecℤ (+ 3) (+ 5) three ≡ " + lit(3 ** 4 + 5 ** 4), "refl"))
    # ---- M3
    assert 3 * 3 + 3 * 1 * 1 == 4 * 3 and (3 + 1) % 2 == 0 and (3 + 1) // 2 == 2
    add(("chk-par-3-1", "proj₁ (D.t-s-same-parity three one three refl) ≡ two", "refl"))
    assert 5 * 5 + 3 * 1 * 1 == 4 * 7 and (5 + 1) // 2 == 3
    add(("chk-par-5-1", "proj₁ (D.t-s-same-parity (suc four) one (suc six) refl) ≡ three", "refl"))
    x = (2, 1)
    assert 4 * e_norm(x) == 12
    add(("chk-four-norm-2-1", "(ℤm.+ 4) ℤm.* E.normᵉ (E.eis (ℤm.+ 2) (ℤm.+ 1)) ≡ " + lit(4 * e_norm(x)), "refl"))
    add(("chk-dtoz-3-1",
         "(E.normᵉ (E.eis (ℤm.+ 2) (ℤm.+ 1)) ≡ ℤm.+ 3) × (D.traceᵉ (E.eis (ℤm.+ 2) (ℤm.+ 1)) ≡ ℤm.+ 3)"
         " × (D.imᵉ (E.eis (ℤm.+ 2) (ℤm.+ 1)) ≡ ℤm.+ 1)",
         "D.disc-to-Zomega (ℤm.+ 3) (ℤm.+ 1) (ℤm.+ 3) (ℤm.+ 2) refl refl"))
    assert e_norm(x) == 3 and e_trace(x) == 3 and x[1] == 1
    add(("chk-disc-q9-read", "D.discrm (ℤm.+ 0) (ℤm.+ 9) ≡ " + lit(discrm(0, 9)), "refl"))
    add(("chk-disc-81-read", "D.discrm (ℤm.+ 0) (ℤm.+ 81) ≡ " + lit(discrm(0, 81)), "refl"))
    # ---- M4
    assert t_rec(3, 0, 1) == -6 and t_rec(3, 0, 3) == 18 and e_trace(e_pow(4, PI)) == 18
    add(("chk-trec-1", "B.t-rec (+ 3) 0ℤ one ≡ " + lit(t_rec(3, 0, 1)), "refl"))
    add(("chk-trec-3", "B.t-rec (+ 3) 0ℤ three ≡ " + lit(t_rec(3, 0, 3)), "refl"))
    add(("chk-trec-frob-1", "B.t-rec (+ 3) 0ℤ one ≡ D.traceᵉ (M4.powᵉ two M4.frobα)", "M4.t-rec-frobα one"))
    add(("chk-trace-pow4", "D.traceᵉ (M4.powᵉ four M4.frobα) ≡ " + lit(e_trace(e_pow(4, PI))), "refl"))
    assert wt(4) == 18 and ws(3) == 6 and wt(3) == 0
    add(("chk-wt4", "W.wt four ≡ 18", "trans (proj₁ (M4.witness-is-Frobenius-power four)) refl"))
    add(("chk-ws3", "W.ws three ≡ 6", "trans (proj₂ (M4.witness-is-Frobenius-power three)) refl"))
    add(("chk-wt3-trec", "W.wt three ≡ 0", "trans (M4.witnessFromAlpha-matches-t-rec two) refl"))
    add(("chk-pair-2",
         "W.wt two ≡ ℤm.∣ D.traceᵉ (M4.powᵉ two M4.frobα) ∣ × W.ws two ≡ ℤm.∣ D.imᵉ (M4.powᵉ two M4.frobα) ∣",
         "M4.witness-is-Frobenius-power two"))
    assert wt(3) * wt(3) + 3 * ws(3) * ws(3) == 108 and 4 * 27 == 108
    add(("chk-sat3-closed", "0 * 0 + 3 * (6 * 6) ≡ 4 * 27", "M4.witness-sat-via-Frobenius three"))
    t2 = (-3) * (-3) - 2 * 3
    assert t2 == 3 and t2 * t2 + 3 * 1 * 1 == 12 and 4 * 3 == 12
    add(("chk-E2-closed", "ℤm.+ 12 ≡ ℤm.+ 4 ℤm.* WR.q3", "M4.weil-norm-E2-from-alpha"))
    add(("chk-norm-pow5", "E.normᵉ (M4.powᵉ (suc four) M4.frobα) ≡ " + lit(pow3(5)), "M4.norm-alphaPow (suc four)"))
    assert e_trace(PI) == 0
    add(("chk-trace-E1", "D.traceᵉ WR.alpha-E1 ≡ 0ℤ", "M4.wvf-trace-E1"))
    # ---- M5
    shapes = [2, -1, 0]
    i = 0
    for a in shapes:
        for b in shapes:
            i += 1
            add(("chk-mul-%d" % i, "M5.toN ((%s) ℤm.* (%s)) ≡ %s" % (lit(a), lit(b), nlit(n_mul(a, b))),
                 "trans (M5.toN-mul (%s) (%s)) refl" % (lit(a), lit(b))))
    assert discrm(0, 81) == -324 and 3 * 49 != 324
    add(("chk-disc-81", "D.discrm 0ℤ (ℤm.+ 81) ≢ ℤm.- ((ℤm.+ 3) ℤm.* ((ℤm.+ 7) ℤm.* (ℤm.+ 7)))",
         "M5.disc-not-match-t0 one (ℤm.+ 7)"))
    add(("chk-disc-729", "D.discrm 0ℤ (ℤm.+ 729) ≢ ℤm.- ((ℤm.+ 3) ℤm.* ((-[1+ 10 ]) ℤm.* (-[1+ 10 ])))",
         "M5.disc-not-match-t0 two (-[1+ 10 ])"))
    add(("chk-q9-a", "∀ s → D.discrm 0ℤ (ℤm.+ 9) ≢ ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s))", "D.disc-not-match-q9"))
    add(("chk-q9-b", "∀ s → D.discrm 0ℤ (ℤm.+ 9) ≢ ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s))", "M5.disc-not-match-q9-via-NoNorm"))
    add(("chk-zw-0", "¬ ∃ (λ π → (E.normᵉ π ≡ ℤm.+ 9) × (D.traceᵉ π ≡ 0ℤ))", "M5.no-trace-zero-Zomega zero"))
    add(("chk-zw-n0", "¬ ∃ (λ π → (E.normᵉ π ≡ ℤm.+ 1) × (D.traceᵉ π ≡ 0ℤ))", "M5.no-trace-zero-n0"))
    assert e_norm(PI) == 3 and e_trace(PI) == 0
    add(("chk-sharp", "(ℤm.+ 3) ℤm.* ((ℤm.+ 2) ℤm.* (ℤm.+ 2)) ≡ (ℤm.+ 4) ℤm.* (ℤm.+ 3)", "refl"))
    add(("chk-sharp-zw",
         "(E.normᵉ (E.eis (ℤm.+ 1) (ℤm.+ 2)) ≡ ℤm.+ 3) × (D.traceᵉ (E.eis (ℤm.+ 1) (ℤm.+ 2)) ≡ 0ℤ)", "refl , refl"))
    assert n_mul(-3, -2) == 6
    add(("chk-bridge-negneg", "M5.toN ((-[1+ 2 ]) ℤm.* (-[1+ 1 ])) ≡ " + nlit(n_mul(-3, -2)),
         "trans (M5.toN-mul (-[1+ 2 ]) (-[1+ 1 ])) refl"))
    # ---- M6（BoundarySquare）
    assert pow3(dub(3)) == 729 == pow3(3) * pow3(3)
    add(("chk-sq-pow3", "pow3 (dub three) ≡ %d" % pow3(dub(3)), "trans (S.bsq-pow3-sq three) refl"))
    # 偶扩张 2k: 范数 9^k, −9^k 在 Z[ω] 里不是平方（有界枚举; 界为什么够见 e_square_root_bound）
    for k in range(1, 5):
        Pk = 9 ** k
        assert not any(e_mul(x, x) == (-Pk, 0) for x in e_box(e_square_root_bound(Pk)))
        add(("chk-sq-zw-%d" % k, "¬ ∃ (λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- (ℤm.+ %d)) E.0ℤ)" % Pk,
             "S.no-square-in-Zomega " + nat(k)))
    # 奇扩张 2k + 1: 范数 3·9^k, −3·9^k 是平方, 解恰 2 个（整环里 x² = c 至多两个解: (x − r)(x + r) = 0）
    for k in range(0, 4):
        Qk = 3 * 9 ** k
        r = e_pow(2 * k + 1, PI)
        assert e_mul(r, r) == (-Qk, 0)                       # π^(2k+1) 是一个解
        roots = [x for x in e_box(e_square_root_bound(Qk)) if e_mul(x, x) == (-Qk, 0)]
        assert r in roots and len(roots) == 2                # 枚举找得到两个解 ±π^(2k+1)（正控制: 上面「找不着」不是枚举坏了）


        add(("chk-sq-odd-%d" % k,
             "∃ (λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- ((ℤm.+ 3) ℤm.* ℤm.+ %d)) E.0ℤ)" % 9 ** k,
             "S.square-in-Zomega-odd " + nat(k)))
    assert e_pow(3, PI) == (-3, -6)
    add(("chk-sq-odd-witness", "M4.powᵉ three M4.frobα ≡ E.eis %s %s" % (lit(-3), lit(-6)), "refl"))
    assert e_mul(e_pow(3, PI), e_pow(3, PI)) == (-27, 0)
    add(("chk-sq-odd-square",
         "M4.powᵉ three M4.frobα E.*ᵉ M4.powᵉ three M4.frobα ≡ E.eis %s E.0ℤ" % lit(-27), "refl"))
    assert i_mul((0, 3), (0, 3)) == (-9, 0)
    add(("chk-sq-gauss-1", "∃ (λ ζ → ζ GI.*ᵢ ζ ≡ GI.gi (ℤm.- (ℤm.+ 9)) GI.z0)", "S.square-in-Gaussian one"))
    add(("chk-sq-gauss-closed", "GI.gi GI.z0 (ℤm.+ 3) GI.*ᵢ GI.gi GI.z0 (ℤm.+ 3) ≡ GI.gi %s GI.z0" % lit(-9), "refl"))
    assert e_trace((2, 4)) == 0 and e_mul((2, 4), (2, 4)) == (-12, 0) and e_norm((2, 4)) == 12
    add(("chk-sq-tzs", "E.eis (+ 2) (+ 4) E.*ᵉ E.eis (+ 2) (+ 4) ≡ E.eis %s E.0ℤ" % lit(-12),
         "S.trace-zero-square (E.eis (+ 2) (+ 4)) refl"))
    assert e_mul((2, 1), (2, 1)) == (3, 3) and e_norm((2, 1)) == 3
    add(("chk-sq-char",
         "E.eis (+ 2) (+ 1) E.*ᵉ E.eis (+ 2) (+ 1) E.+ᵉ E.eis (+ 3) E.0ℤ ≡ E.eis (+ 6) (+ 3)",
         "trans (S.char-poly (E.eis (+ 2) (+ 1))) refl"))
    # ---- M7（EigenPowerNorm）
    A2, A6, A29 = (-1, 1), (2, 1), (3, 3)                 # WeilRigidity.alpha-E2 / alpha-E6 / alpha-E2-9
    assert e_trace(A2) == -3 and e_trace(A6) == 3 and e_trace(A29) == 3
    assert e_norm(A2) == 3 and e_norm(A6) == 3 and e_norm(A29) == 9
    assert 9 ** 2 == 81 == pow3(dub(2))
    add(("chk-ep-pow9-2", "N2.powℤ two (ℤm.+ 9) ≡ ℤm.+ 81", "EP.ep-pow9 two"))
    # t-rec 的下标 n 对应 αⁿ⁺¹ 的迹
    assert t_rec(3, -3, 0) == -3 == e_trace(e_pow(1, A2))
    add(("chk-ep-trec-E2-0", "B.t-rec (ℤm.+ 3) WR.t1-E2 zero ≡ WR.t1-E2", "EP.ep-t-rec-E2 zero"))
    assert t_rec(3, -3, 1) == 3 == e_trace(e_pow(2, A2)) and t_rec(3, 3, 1) == 3 == e_trace(e_pow(2, A6))
    add(("chk-ep-trec-E2-1", "B.t-rec (ℤm.+ 3) WR.t1-E2 one ≡ WR.t2-E2", "trans (EP.ep-t-rec-E2 one) refl"))
    add(("chk-ep-trec-E6-1", "B.t-rec (ℤm.+ 3) WR.t1-E6 one ≡ WR.t2-E6", "trans (EP.ep-t-rec-E6 one) refl"))
    assert t_rec(3, -3, 3) == -9 == e_trace(e_pow(4, A2)) and t_rec(3, 3, 3) == -9 == e_trace(e_pow(4, A6))
    add(("chk-ep-trec-E2-3", "B.t-rec (ℤm.+ 3) WR.t1-E2 three ≡ %s" % lit(-9), "trans (EP.ep-t-rec-E2 three) refl"))
    add(("chk-ep-trec-E6-3", "B.t-rec (ℤm.+ 3) WR.t1-E6 three ≡ %s" % lit(-9), "trans (EP.ep-t-rec-E6 three) refl"))
    assert t_rec(9, 3, 1) == -9 == e_trace(e_pow(2, A29))
    add(("chk-ep-trec-E2-9-1", "B.t-rec (ℤm.+ 9) WR.t2-E2 one ≡ %s" % lit(-9), "trans (EP.ep-t-rec-E2-9 one) refl"))
    # αⁿ 的范数
    assert e_norm(e_pow(3, A2)) == 27 and e_norm(e_pow(4, A6)) == 81 and e_norm(e_pow(2, A29)) == 81
    add(("chk-ep-norm-E2-3", "E.normᵉ (M4.powᵉ three WR.alpha-E2) ≡ ℤm.+ 27", "trans (EP.ep-norm-pow-E2 three) refl"))
    add(("chk-ep-norm-E6-4", "E.normᵉ (M4.powᵉ four WR.alpha-E6) ≡ ℤm.+ 81", "EP.ep-norm-pow-E6 four"))
    add(("chk-ep-norm-E2-9-2", "E.normᵉ (M4.powᵉ two WR.alpha-E2-9) ≡ ℤm.+ 81", "EP.ep-norm-pow-E2-9 two"))
    # 一切 n 上的范数恒等式（n = 2 的 E2、n = 1 的 E2-9）与见证
    assert e_pow(2, A2) == (0, -3)
    add(("chk-ep-weil-E2-2",
         "(ℤm.+ 3) ℤm.* (ℤm.+ 3) ℤm.+ (ℤm.+ 3) ℤm.* (%s ℤm.* %s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ 9" % (lit(-3), lit(-3)),
         "EP.ep-weil-norm-E2 two (ℤm.+ 3) %s refl refl" % lit(-3)))
    add(("chk-ep-weil-E2-9-1",
         "(ℤm.+ 3) ℤm.* (ℤm.+ 3) ℤm.+ (ℤm.+ 3) ℤm.* ((ℤm.+ 3) ℤm.* (ℤm.+ 3)) ≡ (ℤm.+ 4) ℤm.* ℤm.+ 9",
         "EP.ep-weil-norm-E2-9 one (ℤm.+ 3) (ℤm.+ 3) refl refl"))
    add(("chk-ep-witness-E2",
         "∃₂ λ t s → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ 3",
         "EP.ep-witness-from-norm (M4.powᵉ one WR.alpha-E2) (ℤm.+ 3) (EP.ep-norm-pow-E2 one)"))
    add(("chk-ep-witness-E2-9",
         "∃₂ λ t s → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ 9",
         "EP.ep-witness-from-norm (M4.powᵉ one WR.alpha-E2-9) (ℤm.+ 9) (EP.ep-norm-pow-E2-9 one)"))
    # 闭链
    assert e_mul(e_mul(A6, A6), A6) == (3, 6) and e_mul(e_mul(A2, A2), (0, 1)) == (3, 3)
    add(("chk-ep-E6-cube", "WR.alpha-E6 E.*ᵉ WR.alpha-E6 E.*ᵉ WR.alpha-E6 ≡ E.eis (ℤm.+ 3) (ℤm.+ 6)", "EP.ep-alpha-E6-cube"))
    add(("chk-ep-E2-sq-unit", "WR.alpha-E2 E.*ᵉ WR.alpha-E2 E.*ᵉ E.eis 0ℤ (ℤm.+ 1) ≡ E.eis (ℤm.+ 3) (ℤm.+ 3)",
         "EP.ep-alpha-E2-sq-unit"))
    # ---- M8（FrobIterC4）: C₄ 的幂表、σⁿ 在 α 上的作用
    k1, k2, k3 = fin(1), fin(2), fin(3)                          # Fin 4 的字面量
    assert C4TAB[2] == mul9(ALPHA9, ALPHA9)
    add(("chk-c4-pow-2", "C4.alphaPow %s ≡ G9.gf9-pow G9.alpha two" % k2, "C4B.c4-alphaPow-pow %s" % k2))
    assert it(frob9, ALPHA9, 2) == ALPHA9
    add(("chk-c4-even-2", "F.frobIter9 two (C4.alphaPow %s) ≡ C4.alphaPow %s" % (k1, k1), "C4B.c4-even one %s" % k1))
    assert it(frob9, ALPHA9, 3) == C4TAB[3] == (0, 2)
    add(("chk-c4-odd-3", "F.frobIter9 three (C4.alphaPow %s) ≡ C4.alphaPow %s" % (k1, k3), "C4B.c4-odd one %s" % k1))
    add(("chk-c4-odd-3-closed", "F.frobIter9 three (C4.alphaPow %s) ≡ %s" % (k1, t9(it(frob9, ALPHA9, 3))),
         "trans (C4B.c4-odd one %s) refl" % k1))
    add(("chk-c4-sigma", "F.frobIter9 one (C4.alphaPow %s) ≡ C4.alphaPow %s" % (k1, k3), "C4B.c4-sigma %s" % k1))
    assert mul9(ALPHA9, it(frob9, ALPHA9, 3)) == (1, 0)
    add(("chk-c4-odd-inverse", "C4.alphaPow %s G9.*gf9 F.frobIter9 three (C4.alphaPow %s) ≡ G9.gf9-one" % (k1, k1),
         "C4B.c4-odd-inverse one %s" % k1))
    assert mul9(ALPHA9, it(frob9, ALPHA9, 2)) == mul9(ALPHA9, ALPHA9)
    add(("chk-c4-even-square",
         "C4.alphaPow %s G9.*gf9 F.frobIter9 two (C4.alphaPow %s) ≡ C4.alphaPow %s G9.*gf9 C4.alphaPow %s" % (k1, k1, k1, k1),
         "C4B.c4-even-square one %s" % k1))
    # ---- M9（FrobIterBridge27）: 状态层上的一个非不动点 α（带括号: 实参位置上的函数应用）
    sA = "(S27.gfTo-st27 G27.alpha)"
    assert it(frob27, ALPHA27, 2) != it(frob27, ALPHA27, 1) != ALPHA27
    add(("chk-s27-bridge-2", "S27.st27-toGF (FB.frob27-iter two %s) ≡ F.frobIter two G27.alpha" % sA,
         "FB.frob27-iter-toGF two %s" % sA))
    assert it(frob27_state, ALPHA27, 2) == it(frob27, ALPHA27, 2)
    add(("chk-s27-bridge-2-closed", "S27.st27-toGF (FB.frob27-iter two %s) ≡ %s" % (sA, t27(it(frob27, ALPHA27, 2))),
         "trans (FB.frob27-iter-toGF two %s) refl" % sA))
    assert it(frob27_state, ALPHA27, 3) == ALPHA27
    add(("chk-s27-period-0", "FB.frob27-iter three %s ≡ %s" % (sA, sA), "FB.frob27-iter-period zero %s" % sA))
    add(("chk-s27-period-4", "FB.frob27-iter (four + 3) %s ≡ FB.frob27-iter four %s" % (sA, sA),
         "FB.frob27-iter-period four %s" % sA))
    add(("chk-s27-add", "FB.frob27-iter (two + three) %s ≡ FB.frob27-iter two (FB.frob27-iter three %s)" % (sA, sA),
         "FB.frob27-iter-add two three %s" % sA))
    add(("chk-s27-iter-1", "FB.frob27-iter one %s ≡ T27.frob27 %s" % (sA, sA), "refl"))
    return R


# 负对照: (文件名, 对应条目, 被替换的子项, 错值)。错值与「≠ 真值」由 build_negs 断言。
NEGATIVES = [
    ("NegFrobIterChar", "chk-char2-alpha", "(three ^ two)", "six"),
    ("NegFrobIterPeriod", "chk-period-0", "(zero + 3)", "(zero + 2)"),
    ("NegFrobIter9Period", "chk-period9-0", "(zero + 2)", "(zero + 1)"),
    ("NegFrobIterOrder", "chk-order-2", "F.frobIter two G27.alpha ≡ G27.alpha → ⊥", "⊥"),
    ("NegNewtonRecCoef", "chk-newton-3-5", "((+ 3) ℤm.+ (+ 5))", "(+ 7)"),
    ("NegTraceRecSound", "chk-tracerec-3-5", "N2.traceSumℤ (+ 3) (+ 5) four", "N2.traceSumℤ (+ 3) (+ 5) three"),
    ("NegParHalf", "chk-par-3-1", "≡ two", "≡ three"),
    ("NegFourNormCoord", "chk-four-norm-2-1", lit(12), lit(2 * 2 + 3 * 1 * 1)),
    ("NegDiscToZomegaIm", "chk-dtoz-3-1", "≡ ℤm.+ 1)", "≡ ℤm.+ 2)"),
    ("NegTRecIndex", "chk-trec-frob-1", "M4.powᵉ two", "M4.powᵉ one"),
    ("NegWitnessPair", "chk-pair-2", "W.ws two ≡ ℤm.∣ D.imᵉ (M4.powᵉ two M4.frobα) ∣", "W.ws two ≡ 2"),
    ("NegTraceE1", "chk-trace-E1", "≡ 0ℤ", "≡ (+ 2)"),
    ("NegTraceZeroN1", "chk-zw-0", "ℤm.+ 9", "ℤm.+ 3"),
    ("NegDiscExp", "chk-disc-81", "ℤm.+ 81", "ℤm.+ 243"),
    ("NegToNMul", "chk-bridge-negneg", nlit(6), nlit(-6)),
    ("NegSquareSign", "chk-sq-zw-1", "ℤm.- (ℤm.+ 9)", "ℤm.+ 9"),
    ("NegSquareExp", "chk-sq-zw-2", "ℤm.+ 81", "ℤm.+ 27"),
    ("NegOddSquare", "chk-sq-odd-0", "(ℤm.+ 3) ℤm.* ℤm.+ 1", "(ℤm.+ 9) ℤm.* ℤm.+ 1"),
    ("NegOddWitness", "chk-sq-odd-square", lit(-27), lit(-18)),
    ("NegGaussianExp", "chk-sq-gauss-1", "ℤm.+ 9", "ℤm.+ 27"),
    ("NegTraceZeroSquare", "chk-sq-tzs", lit(-12), lit(-11)),
    ("NegTRecE2Trace", "chk-ep-trec-E2-0", "B.t-rec (ℤm.+ 3) WR.t1-E2 zero", "B.t-rec (ℤm.+ 3) WR.t1-E6 zero"),
    ("NegPow9Exp", "chk-ep-pow9-2", "ℤm.+ 81", "ℤm.+ 27"),
    ("NegNormE29Exp", "chk-ep-norm-E2-9-2", "ℤm.+ 81", "ℤm.+ 9"),
    ("NegWitnessE29Norm", "chk-ep-witness-E2-9", "ℤm.+ 9", "ℤm.+ 3"),
    ("NegAlphaE6Cube", "chk-ep-E6-cube", "E.eis (ℤm.+ 3) (ℤm.+ 6)", "E.eis (ℤm.+ 6) (ℤm.+ 3)"),
    ("NegC4Even", "chk-c4-even-2", "≡ C4.alphaPow (fsuc fzero)", "≡ C4.alphaPow fzero"),
    ("NegC4Odd", "chk-c4-odd-3", "≡ C4.alphaPow (fsuc (fsuc (fsuc fzero)))", "≡ C4.alphaPow (fsuc fzero)"),
    ("NegC4OddInverse", "chk-c4-odd-inverse", "G9.gf9-one", "G9.gf9-zero"),
    ("NegS27Bridge", "chk-s27-bridge-2", "F.frobIter two", "F.frobIter one"),
    ("NegS27Period", "chk-s27-period-0", "FB.frob27-iter three", "FB.frob27-iter two"),
]

# 错值在数学上确实为假——每条一句可核的理由（镜像断言在 build_negs 里）。
NEG_WHY = {
    "NegFrobIterChar": "σ²(alpha) = alpha^9 ≠ alpha^6",
    "NegFrobIterPeriod": "σ²(alpha) ≠ alpha（周期是 3 不是 2）",
    "NegFrobIter9Period": "σ(alpha) ≠ alpha（周期是 2 不是 1）",
    "NegFrobIterOrder": "σ²(alpha) = alpha 可由 refl 证的话, frobIter-order-2 就推出 ⊥",
    "NegNewtonRecCoef": "递推系数是 α + β = 8, 不是 7",
    "NegTraceRecSound": "traceRecℤ 的下标 n 对应幂和的下标 n + 1, 不是 n",
    "NegParHalf": "(3 + 1) / 2 = 2, 不是 3",
    "NegFourNormCoord": "4·N(2 + ω) = 4·3 = 12; 2² + 3·1² = 7 是漏掉交叉项的错值",
    "NegDiscToZomegaIm": "eis 2 1 的虚部是 1, 不是 2",
    "NegTRecIndex": "t-rec 的下标 0 是 t₁: 下标 1 是 tr(π²) = −6, 不是 tr(π¹) = 0",
    "NegWitnessPair": "ws 2 = 0, 不是 2",
    "NegTraceE1": "tr(1 + 2ω) = 2·1 − 2 = 0, 不是 2",
    "NegTraceZeroN1": "n = 1 不在边界内: 1 + 2ω 的范数是 3、迹是 0",
    "NegDiscExp": "m = 1 时 q = 3⁴ = 81, 不是 243",
    "NegToNMul": "(−3)·(−2) = 6, 不是 −6",
    "NegSquareSign": "9 = 3² 在 Z[ω] 里是平方, 「不是平方」为假",
    "NegSquareExp": "−27 = (π³)² 在 Z[ω] 里是平方（奇扩张 3 处）",
    "NegOddSquare": "π² = −3, 不是 −9",
    "NegOddWitness": "π³ = −3 − 6ω, 平方 = −27, 不是 −18",
    "NegGaussianExp": "−27 在 ℤ[i] 里不是平方: 2ab = 0 ⟹ a = 0 或 b = 0 ⟹ 要么 a² = −27、要么 b² = 27, 都不可能",
    "NegTraceZeroSquare": "(2 + 4ω)² = −12（迹 0、范数 12）, 不是 −11",
    "NegTRecE2Trace": "t-rec 的下标 0 是 t₁: E2 的 t₁ = −3, 不是 E6 的 +3",
    "NegPow9Exp": "9² = 81 = 3⁴, 不是 27",
    "NegNormE29Exp": "N((3 + 3ω)²) = 9² = 81, 不是 9",
    "NegWitnessE29Norm": "3 + 3ω 的范数是 9: 3² + 3·3² = 36 = 4·9, 不是 4·3",
    "NegAlphaE6Cube": "(2 + ω)³ = 3 + 6ω, 不是 6 + 3ω",
    "NegC4Even": "σ² = id: σ²(α) = α, 不是 1（alphaPow 0）",
    "NegC4Odd": "σ³ = σ: σ³(α) = α³ = −α, 不是 α",
    "NegC4OddInverse": "α ≠ 0 且 α³ ≠ 0, 乘积不是 0",
    "NegS27Bridge": "两次迭代是 σ²(α), 不是 σ(α)（σ(α) ≠ α, σ³ = id）",
    "NegS27Period": "周期是 3 不是 2: σ²(α) ≠ α",
}


def check_neg_values():
    assert it(frob27, ALPHA27, 2) != powf(mul27, (1, 0, 0), ALPHA27, 6)
    assert it(frob27, ALPHA27, 2) != ALPHA27 and frob27(ALPHA27) != ALPHA27
    assert 3 + 5 != 7
    assert 3 ** 4 + 5 ** 4 != 3 ** 3 + 5 ** 3
    assert (3 + 1) // 2 == 2
    assert 4 * e_norm((2, 1)) == 12 and 2 * 2 + 3 * 1 * 1 != 12
    assert (2, 1)[1] != 2
    assert t_rec(3, 0, 1) != e_trace(e_pow(1, PI))
    assert ws(2) != 2
    assert e_trace(PI) != 2
    assert not (e_norm(PI) == 9)
    assert pow3(dub(1) + 2) == 81 and 81 != 243            # NegDiscExp: q = 3^(2m+2) 在 m = 1 处是 81
    assert n_mul(-3, -2) != -6
    # M6 的六份负对照（BoundarySquare）
    assert e_mul((3, 0), (3, 0)) == (9, 0)                       # NegSquareSign
    assert e_mul(e_pow(3, PI), e_pow(3, PI)) == (-27, 0)         # NegSquareExp
    assert e_mul(PI, PI) == (-3, 0) and e_mul(PI, PI) != (-9, 0)  # NegOddSquare
    assert e_mul(e_pow(3, PI), e_pow(3, PI)) != (-18, 0)         # NegOddWitness
    # NegGaussianExp: −27 在 ℤ[i] 里不是平方。有界枚举, 界为什么够: N(ζ)² = N(−27) = 27² ⟹ a² + b² = 27 ⟹ |a|, |b| ≤ 5
    assert i_mul((0, 3), (0, 3)) == (-9, 0) and not any(i_mul((a, b), (a, b)) == (-27, 0)
                                                   for a in range(-5, 6) for b in range(-5, 6))
    assert e_mul((2, 4), (2, 4)) != (-11, 0)                     # NegTraceZeroSquare
    # M7 的五份负对照（EigenPowerNorm）
    assert t_rec(3, -3, 0) == -3 != 3 == t_rec(3, 3, 0)            # NegTRecE2Trace
    assert 9 ** 2 == 81 != 27                                     # NegPow9Exp
    assert e_norm(e_pow(2, (3, 3))) == 81 != 9                    # NegNormE29Exp
    assert 3 * 3 + 3 * (3 * 3) == 36 != 12                        # NegWitnessE29Norm
    assert e_mul(e_mul((2, 1), (2, 1)), (2, 1)) == (3, 6) != (6, 3)  # NegAlphaE6Cube
    assert it(frob9, ALPHA9, 2) == ALPHA9 != C4TAB[0] == (1, 0)    # NegC4Even
    assert it(frob9, ALPHA9, 3) == C4TAB[3] != ALPHA9               # NegC4Odd
    assert mul9(ALPHA9, it(frob9, ALPHA9, 3)) == (1, 0) != (0, 0)   # NegC4OddInverse
    assert it(frob27, ALPHA27, 2) != it(frob27, ALPHA27, 1)         # NegS27Bridge
    assert it(frob27_state, ALPHA27, 2) != ALPHA27                  # NegS27Period


def signature(text, name):
    """取库内顶层签名 `name : …` 的类型文本（多行续行并成一行）。"""
    lines = text.split("\n")
    for i, ln in enumerate(lines):
        if re.match(r"^%s\s*:" % re.escape(name), ln):
            out = [ln]
            j = i + 1
            while j < len(lines) and lines[j][:1] in (" ", "\t"):
                out.append(lines[j].strip())
                j += 1
            return re.sub(r"\s+", " ", " ".join(out)).strip()
    raise SystemExit("库里找不到顶层签名 %s" % name)


def import_block(text):
    """库内文件里全部顶层 import / open 语句。续行 = 紧跟其后的缩进行（库内顶层声明都顶格,
    所以 import / open 之后的缩进行只能是它的续行: using (…) / renaming (…) / 以 ; 或 ( 起头的名单）。"""
    out = []
    lines = text.split("\n")
    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith("import ") or ln.startswith("open "):
            buf = [ln]
            while (i + 1 < len(lines) and lines[i + 1][:1] in (" ", "\t")
                   and (lines[i + 1].lstrip().startswith(("using", "renaming", ";", "("))
                        or " ".join(buf).count("(") > " ".join(buf).count(")"))):
                i += 1
                buf.append(lines[i])
            out.append(re.sub(r"\s+", " ", " ".join(buf)).strip())
        i += 1
    return out


ABSTRACT_AT_Z = """-- 抽象部分（参数化模块 Newton 里）的类型不能逐字重述: 里面的运算符是环包的字段。这里在 ℤ 实例上转写,
-- 运算符写成环包的投影, 右值是 Newton.newton-step / Newton.traceRec-sound 在 ℤ 上的实例。
-- 转写不等于重述——它与源文件的一致性由人核对（gen_method_chain.py 的说明）。
module NewtonAtZ where
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Integer using (ℤ)
open import Data.Integer.Properties using () renaming (+-*-commutativeRing to ℤ-comring)
import Sovereign.Algebra.RingTheory.NewtonIdentity
module C = CommutativeRing ℤ-comring
module NZ = Sovereign.Algebra.RingTheory.NewtonIdentity.Newton ℤ-comring
newton-step-ℤ : ∀ (α β : C.Carrier) (n : ℕ) →
  NZ.traceSum α β (n +ℕ 2) C.≈ C._+_ (C._*_ (C._+_ α β) (NZ.traceSum α β (suc n)))
                              (C.-_ (C._*_ (C._*_ α β) (NZ.traceSum α β n)))
newton-step-ℤ = NZ.newton-step
traceRec-sound-ℤ : ∀ (α β : C.Carrier) (n : ℕ) → NZ.traceRec α β n C.≈ NZ.traceSum α β (suc n)
traceRec-sound-ℤ = NZ.traceRec-sound
"""

CLOSURE = """module Closure where
""" + READINGS_HEADER.replace("module Readings where\n", "", 1) + """
-- 闭包见证（类型层）: 核心桥 M4 的定理类型里, 被桥接的对象逐个出现。定量的闭包实测见 measure_closure.py。
clos-t-rec : (∀ n → B.t-rec (ℤm.+ 3) 0ℤ n ≡ D.traceᵉ (M4.powᵉ (suc n) M4.frobα))
clos-t-rec = M4.t-rec-frobα
clos-newton : (∀ α β n → B.t-rec (α ℤm.* β) (α ℤm.+ β) n ≡ N2.powℤ (suc n) α ℤm.+ N2.powℤ (suc n) β)
clos-newton = M4.t-rec-as-trace
clos-witness : (∀ n → W.wt n ≡ ℤm.∣ D.traceᵉ (M4.powᵉ n M4.frobα) ∣ × W.ws n ≡ ℤm.∣ D.imᵉ (M4.powᵉ n M4.frobα) ∣)
clos-witness = M4.witness-is-Frobenius-power
clos-sat : (∀ n → W.Sat n)
clos-sat = M4.witness-sat-via-Frobenius
clos-alpha : (E.normᵉ WR.alpha-E1 ≡ ℤm.+ 3)
clos-alpha = M4.norm-frobα
clos-no-norm : (∀ m s → (ℤm.+ 3) ℤm.* (s ℤm.* s) ≢ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 (suc (suc (dub m)))))
clos-no-norm = M5.no-t0even-ℤ
clos-boundary : (∀ m → ¬ ∃ (λ π → (E.normᵉ π ≡ ℤm.+ (pow3 (suc (suc (dub m))))) × (D.traceᵉ π ≡ 0ℤ)))
clos-boundary = M5.no-trace-zero-Zomega
clos-square : (∀ k → ¬ ∃ (λ ρ → ρ E.*ᵉ ρ ≡ E.eis (ℤm.- (ℤm.+ (pow3 (dub k)))) E.0ℤ))
clos-square = S.no-square-in-Zomega
clos-square-gauss : (∀ k → ∃ (λ ζ → ζ GI.*ᵢ ζ ≡ GI.gi (ℤm.- (ℤm.+ (pow3 (dub k)))) GI.z0))
clos-square-gauss = S.square-in-Gaussian
clos-eigen : (∀ n t s → D.traceᵉ (M4.powᵉ n WR.alpha-E2-9) ≡ t → D.imᵉ (M4.powᵉ n WR.alpha-E2-9) ≡ s →
              t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 (dub n)))
clos-eigen = EP.ep-weil-norm-E2-9
-- 两座桥（接 M1）: 类型里同时出现 M1 的迭代与被桥接的对象
clos-c4 : (∀ m k → F.frobIter9 (suc (m + m)) (C4.alphaPow k) ≡ C4.alphaPow (C4.inv4 k))
clos-c4 = C4B.c4-odd
clos-state : (∀ n s → S27.st27-toGF (FB.frob27-iter n s) ≡ F.frobIter n (S27.st27-toGF s))
clos-state = FB.frob27-iter-toGF
"""


def build_check(root):
    check_mirror(root)
    check_identities()
    R = readings()
    L = [OPTIONS,
         "-- 【机器生成，勿手改】由 engineering/kernel_checks/probe-method-chain/gen_method_chain.py 生成（--write-check）。",
         "-- 方法论依赖链（Frobenius 迭代 → 迹递推 → 判别式匹配 → witness → 边界 → 本征值幂的推广; 另有两座接 M1 的桥）九个模块的检查件（%s）。" % DATE,
         "-- 做三件事: ① 九个模块的顶层签名逐字重述, 右值是库内的证明; ② 闭读数——数由生成器的 Python 镜像算出;",
         "--          ③ 闭包见证。每条负对照（probe-method-chain/neg/）在 §Readings 里有一个能编译的对应条目。",
         "-- 这是索引 / 回归件, 不是验证工具: 类型重述只说明库里有这个类型的项, 不说明它「应该」成立。",
         "-- 判据的权威顺序: 类型检查器 > proof_dag 台账 > 本检查件。",
         "",
         "module CheckMethodChain where"]
    for mod, tag, names in MODULES:
        text = open(src(root, mod), encoding="utf-8").read()
        L += ["", "--------------------------------------------------------------------------------",
              "-- §A %s（类型逐字取自库内源文件）" % mod,
              "--------------------------------------------------------------------------------",
              "module Sig-%s where" % tag]
        for st in import_block(text):
            L.append("  " + st)
        L.append("  open import %s" % mod)
        for n in names:
            sig = signature(text, n)
            head, ty = sig.split(":", 1)
            L += ["", "  %s′ :%s" % (n, ty.rstrip()), "  %s′ = %s" % (n, n)]
    L += ["", "--------------------------------------------------------------------------------",
          "-- §A 补: NewtonIdentity 的抽象部分在 ℤ 实例上的转写",
          "--------------------------------------------------------------------------------"]
    L += ["  " + ln if ln else "" for ln in ABSTRACT_AT_Z.rstrip("\n").split("\n")]
    L += ["", "--------------------------------------------------------------------------------",
          "-- §B 闭读数（数由生成器的 Python 镜像算出; 镜像照库内定义抄并全枚举核对）",
          "--------------------------------------------------------------------------------",
          "module Readings where"]
    L += ["  " + ln if ln else "" for ln in READINGS_HEADER.replace("module Readings where\n", "", 1).rstrip("\n").split("\n")]
    for name, ty, proof in R:
        L += ["", "  %s : %s" % (name, ty), "  %s = %s" % (name, proof)]
    L += ["", "--------------------------------------------------------------------------------",
          "-- §C 闭包见证",
          "--------------------------------------------------------------------------------",
          "module Closure where"]
    L += ["  " + ln if ln else "" for ln in CLOSURE.rstrip("\n").split("\n")[1:]]
    L += [""]
    return "\n".join(L)


def build_negs(root):
    """返回 {文件名: 文本}。每份 = 头 + 标记 + 一个被改过的条目。"""
    check_mirror(root)
    check_neg_values()
    R = {name: (ty, proof) for name, ty, proof in readings()}
    out = {}
    for fname, entry, good, bad in NEGATIVES:
        ty, proof = R[entry]
        if ty.count(good) != 1:
            raise SystemExit("负对照 %s: 对应条目 %s 的类型里「%s」出现 %d 次（应为 1）" % (fname, entry, good, ty.count(good)))
        badty = ty.replace(good, bad)
        if fname == "NegFrobIterOrder":
            badty, proof = "⊥", "F.frobIter-order-2 refl"
        if badty == ty:
            raise SystemExit("负对照 %s: 改动后与原条目相同" % fname)
        out[fname] = (NEG_HEADER.replace("@NAME@", fname) + "\n" + MARKER + "\n"
                      + "%s : %s\n%s = %s\n\n-- 与检查件里的 %s 只差一个子项。为什么为假: %s（生成器已断言）。\n"
                      % (entry, badty, entry, proof, entry, NEG_WHY[fname]))
    return out


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    old = open(path, encoding="utf-8").read() if os.path.exists(path) else None
    if old != text:
        open(path, "w", encoding="utf-8").write(text)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-check", action="store_true")
    ap.add_argument("--write-neg", action="store_true")
    a = ap.parse_args()
    check = build_check(ROOT)
    negs = build_negs(ROOT)
    ok = True
    if a.write_check:
        write(CHECK, check)
    elif open(CHECK, encoding="utf-8").read() != check:
        print("CHECK_MISMATCH")
        ok = False
    if a.write_neg:
        for n, t in negs.items():
            write(os.path.join(NEG, n + ".agda"), t)
    else:
        for n, t in negs.items():
            p = os.path.join(NEG, n + ".agda")
            if not os.path.exists(p) or open(p, encoding="utf-8").read() != t:
                print("NEG_MISMATCH", n)
                ok = False
    # 盘上负对照的集合在写完之后才比（放在写之前的话, --write-neg 那一次会先报一个随即被写掉的不一致）
    names = sorted(n for n in os.listdir(NEG) if n.startswith("Neg") and n.endswith(".agda")) if os.path.isdir(NEG) else []
    if set(names) != set(n + ".agda" for n in negs):
        print("NEG_SET_MISMATCH 盘上 %d 份, 生成器 %d 份" % (len(names), len(negs)))
    if not ok:
        return 1
    print("GEN_METHOD_CHAIN_CLEAN  条目 %d 条, 负对照 %d 份" % (len(readings()), len(negs)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
