#!/usr/bin/env python3
"""深度 4 的三叉前缀树（Logic.TernaryTrie4）——按内核定义逐步镜像的全枚举对账。

镜像的定义（数字大头在前：路径的第一位是最高位）：
  fullTrie n        = 满树：深度 0 是叶子；深度 n+1 是三个深度 n 的满树
  trie-step x t     = 一位地址选一棵子树（x = 0 / 1 / 2 选第一 / 二 / 三棵）
  trie-walk p t     = 沿路径从根往下走
  lin v             = Σ 位值 × 3^(n-1-i)（= 路径码 vec→fin 的读数）
  combine i j n     = n·i + j（stdlib 的 combine：第二个分量的个数 × 第一个 + 第二个）
  toState27 p       = (p₀, p₁, p₂) 的 Fin 写法；st27-code (a, b, c) = 9a + 3b + c
  high4→st81 q      = (q₀, (q₁, q₂, q₃))；st81-code (a, s) = 27a + st27-code s
逐条核对（长度 ≤ 6 的全部路径；每一条都对应 TernaryTrie4 里的一条定理）：
  C1 trie-walk-full / trie4-leaf      满树里任何路径都走得通，走到的是满的子树（深度 4 的走到叶子）
  C2 path-code-injective              等长路径的码两两不同（第 k 层恰有 3^k 个结点：3, 9, 27, 81）
  C3 lin-split / code-compose-ℕ       前缀分解律：码(前缀 ++ 后缀) = 码(前缀)·3^n + 码(后缀)
  C4 code-split-*                     闭深度的 Fin 版：1+1、2+1、3+1、1+3、3+3、4+2（combine 的合成）
  C5 lin-bound                        任何路径的码 < 3^(长度)
  C6 prefix-lower / prefix-upper      前缀 p 下面的叶子码落在 [码(p)·3^m, (码(p)+1)·3^m)；各前缀的段恰好铺满
  C7 prefix-separate                  不同前缀下面没有公共叶子
  C8 code₃-st27 / lin3-lin27          前三层的路径码 = State27 的编码 / 读数
  C9 level₄                           第 4 层：State27 编码 × 3 + 家 = 叶子的 Fin 81 编码
  C10 st81-code-trie / bracketings    「(前三层, 家)」与「(方, (州, 部, 家))」两种括号读法同一个编码
用法：python3 -I engineering/kernel_checks/probe-tryte729/gen_trie4.py [--write-check <检查件>] [--write-neg <neg 目录>]
不带参数只对账并打印检查件、负控制用的实例数值。
"""
import itertools
import os
import re
import sys
import time

T0 = time.time()
MAXDEPTH = 6


def paths(k):
    return list(itertools.product(range(3), repeat=k))


# ---------- 内核定义的镜像 ----------
def full(n):
    return None if n == 0 else (full(n - 1), full(n - 1), full(n - 1))


FULL = {n: full(n) for n in range(MAXDEPTH + 1)}


def step(x, t):
    """trie-step：一位地址选一棵子树。"""
    return t[x]


def walk(p, t):
    """trie-walk：沿路径从根往下走。空树（叶子）没有分支，走到叶子再走就是错的。"""
    for x in p:
        t = step(x, t)
    return t


def lin(v):
    """Tryte729Split.lin：位置读数（= vec→fin 的 toℕ）。"""
    k = 0
    for x in v:
        k = 3 * k + x
    return k


def combine(i, j, n):
    """stdlib 的 combine i j : Fin (m * n)，读数 n·i + j。"""
    return n * i + j


def st27_code(s):
    a, b, c = s
    return 9 * a + 3 * b + c


def st81_code(hi):
    a, s = hi
    return 27 * a + st27_code(s)


def high4_to_st81(q):
    return (q[0], (q[1], q[2], q[3]))


# ---------- 对账 ----------
c = itertools.count()


def ok(cond, what):
    assert cond, what
    next(c)


# C1 满树里任何路径都走得通
for k in range(MAXDEPTH + 1):
    for n in range(MAXDEPTH - k + 1):
        for p in paths(k):
            ok(walk(p, FULL[k + n]) == FULL[n], ("walk-full", k, n, p))
for p in paths(4):
    ok(walk(p, FULL[4]) is None, ("walk-leaf", p))

# C2 等长路径的码两两不同；各层结点数 3, 9, 27, 81
LEVELS = []
for k in range(MAXDEPTH + 1):
    codes = sorted(lin(p) for p in paths(k))
    ok(codes == list(range(3 ** k)), ("code-injective", k))
    LEVELS.append(len(codes))
ok(LEVELS[1:5] == [3, 9, 27, 81], "level sizes")

# C3 前缀分解律（任意切点）
for k in range(MAXDEPTH + 1):
    for n in range(MAXDEPTH - k + 1):
        for p in paths(k):
            for r in paths(n):
                ok(lin(p + r) == lin(p) * 3 ** n + lin(r), ("lin-split", k, n, p, r))

# C4 闭深度的 Fin 版
for k, n in ((1, 1), (2, 1), (3, 1), (1, 3), (3, 3), (4, 2)):      # = 模块里的 code-split-*
    for p in paths(k):
        for r in paths(n):
            ok(lin(p + r) == combine(lin(p), lin(r), 3 ** n), ("code-split", k, n, p, r))

# C5 码 < 3^(长度)
for n in range(MAXDEPTH + 1):
    for v in paths(n):
        ok(lin(v) < 3 ** n, ("lin-bound", v))

# C6 前缀下面的叶子是一整段；各前缀的段恰好铺满
for k in range(5):
    m = 4 - k
    seen = []
    for p in paths(k):
        blk = range(lin(p) * 3 ** m, (lin(p) + 1) * 3 ** m)
        got = [lin(p + r) for r in paths(m)]
        ok(sorted(got) == list(blk), ("prefix-block", k, p))
        ok(len(got) == len(set(got)) == 3 ** m, ("prefix-size", k, p))
        seen += got
    ok(sorted(seen) == list(range(81)), ("blocks-partition", k))

# C7 不同前缀下面没有公共叶子
for k in range(MAXDEPTH + 1):
    for m in range(MAXDEPTH - k + 1):
        ps = paths(k)
        for p in ps:
            for q in ps:
                if p != q:
                    ext_p = {p + r for r in paths(m)}
                    ext_q = {q + s for s in paths(m)}
                    ok(ext_p.isdisjoint(ext_q), ("prefix-separate", k, m, p, q))

# C8 前三层的路径码 = State27 的编码
for p in paths(3):
    ok(st27_code(p) == lin(p), ("code₃-st27", p))

# C9 第 4 层
for p in paths(3):
    for d in range(3):
        ok(lin(p + (d,)) == combine(st27_code(p), d, 3), ("level₄", p, d))

# C10 两种括号读法
for q in paths(4):
    trie_reading = combine(st27_code(q[:3]), q[3], 3)
    state81_reading = st81_code(high4_to_st81(q))
    ok(trie_reading == state81_reading == lin(q), ("bracketings", q))
print(f"对账 OK：长度 ≤ {MAXDEPTH} 的全部路径上 C1–C10 全部成立（{next(c)} 次断言）")
print(f"各层结点数：{LEVELS[1:5]}")


# ---------- 检查件与负控制用的实例 ----------
TRI = ("T₀", "T₁", "T₂")
FINI = ("i₀", "i₁", "i₂")            # 检查件里带类型标注的 Fin 3（字面量 fzero / fsuc fzero 的隐式下标没有约束去定）


def icombine(m, n, i, j):
    """显式给出两个下标的 combine。"""
    return f"combine {{{m}}} {{{n}}} {FINI[i]} {FINI[j]}"


def ivec(v):
    return " ∷ ".join(TRI[x] for x in v) + " ∷ []"


def fvec(v):
    return " ∷ ".join(FINI[x] for x in v) + " ∷ []"


def ist27(v):
    return "(" + " , ".join(FINI[x] for x in v) + ")"


def iv(v):
    """作实参的向量字面量：必须带括号（函数应用比 ∷ 结合紧）。"""
    return "(" + ivec(v) + ")"


def signatures(src):
    """模块源文件里的顶层签名：顶格的「名字 : 类型」，类型可以续行（续行有缩进，并入同一行）；
    外加 data 块里的构造子。where 块里的局部定义有缩进、且前面没有顶层签名挂着，不会进来。"""
    out, cur, in_data = [], None, False
    for line in src.splitlines():
        if line.startswith("--"):
            continue
        if re.match(r"^data \S+ .* where$", line):
            in_data, cur = True, None
            continue
        m = re.match(r"^(\S+) : (.+)$", line)
        if m:
            cur = [m.group(1), m.group(2).rstrip()]
            out.append(cur)
        elif in_data and line.startswith(" "):
            mc = re.match(r"^\s+(\S+) : (.+)$", line)       # data 块里的构造子
            if mc:
                out.append((mc.group(1), mc.group(2).strip()))
        elif cur is not None and line.startswith(" "):
            cur[1] += " " + line.strip()
        elif line.strip():
            cur, in_data = None, False
    return [tuple(x) for x in out]


HERE = os.path.dirname(os.path.abspath(__file__))
TRIE_SRC = os.path.join(HERE, "..", "..", "..", "src", "Sovereign", "Logic", "TernaryTrie4.agda")

Q = (1, 0, 2, 1)            # 叶子 34：前三层 (1,0,2) = 11，家 = 1
P3 = (1, 0, 2)              # 前三层，码 11
P10 = (1, 0)                # 第 2 层的 4 号结点，码 3；深度 4 下面的叶子是 27..35
R21 = (2, 1)                # 码 7：3·9 + 7 = 34
assert lin(Q) == 34 and lin(P3) == 11 and lin(P10) == 3 and lin(R21) == 7
assert [lin(P10 + r) for r in paths(2)] == list(range(27, 36))
assert lin((0, 1, 2)) == 5 and lin((1, 0, 2)) == 11

CHECK_HEAD = """{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTernaryTrie4 —— Logic.TernaryTrie4 的独立检查件
--
-- 【机器生成，勿手改】由 engineering/kernel_checks/probe-tryte729/gen_trie4.py 生成（--write-check）。
-- §1 把模块的每一条顶层签名重述一遍（chk-名字：类型逐字取自模块源文件）——名字存在，且类型与模块里的一致；
-- §2 是内核直接归约的实例，数值由同一脚本的 Python 镜像算出（不是手打）：
--     叶子 (1,0,2,1) = 34；前三层 (1,0,2) = 11；前缀 (1,0) 的码是 3，深度 4 下面的叶子是 27..35。
-- 全称的结论（前缀分解律、前缀段、前缀分离、与 State27 / Fin 81 的桥）在模块里已经证完，这里不重证。
-- 负控制在 probe-tryte729/neg/（neg_control.sh）。本文件只做检查，不新增 postulate / hole / REWRITE 规则。
module CheckTernaryTrie4 where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_)
open import Data.Fin using (Fin; combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; tritToℕ; tritToFin3)
open import Sovereign.Algebra.FieldTower.GF27 using (GF27)
open import Sovereign.Logic.State27 using (State27; lin27; st27-code; st27-toGF; gfTo-st27)
open import Sovereign.Logic.Tryte729Split using (vec→fin; fin→vec; lin; State81; lin81; st81-code; high4→st81)
open import Sovereign.Logic.TernaryTrie4
"""


def ifin(v):
    """Trit 串的 Fin 字面量：每一步 combine 的两个下标都显式给（与 st27-code 同形，第一位在最外层）。
    不显式给的话，字面量 fzero / fsuc fzero 的隐式下标在检查件里没有约束去定。"""
    acc, n = FINI[v[-1]], 3
    for x in reversed(v[1:-1]):
        acc = f"combine {{3}} {{{n}}} {FINI[x]} ({acc})"
        n *= 3
    if len(v) > 1:
        acc = f"combine {{3}} {{{n}}} {FINI[v[0]]} ({acc})"
    return acc


def inst_text():
    L = []

    def add(name, typ, body):
        L.append(f"{name} : {typ}\n{name} = {body}\n\n")

    L.append("\n-- ===== §0 Fin 3 的三个值（带类型标注，下标由类型定） =====\n")
    for k, lit in enumerate(("fzero", "fsuc fzero", "fsuc (fsuc fzero)")):
        L.append(f"{FINI[k]} : Fin 3\n{FINI[k]} = {lit}\n\n")

    L.append("-- ===== §2a 寻址 =====\n")
    add("inst-trie-step-2", "trie-step T₂ (fullTrie 2) ≡ fullTrie 1", "refl")
    add("inst-trie-step-0", "trie-step T₀ (fullTrie 4) ≡ fullTrie 3", "refl")
    add("inst-trie-walk-22", f"trie-walk 2 2 {iv(P10)} trie4 ≡ fullTrie 2", "refl")
    add("inst-trie-walk-13", f"trie-walk 1 3 {iv(Q[:1])} trie4 ≡ fullTrie 3", "refl")
    add("inst-trie-walk-leaf", f"trie-walk 4 zero {iv(Q)} trie4 ≡ trie-leaf", "refl")
    add("inst-trie-unique-4", "trie-unique 4 trie4 ≡ refl", "refl")

    L.append("-- ===== §2b 编码：各层与 Fin 81 =====\n")
    L.append(f"q : TriePath 4\nq = {ivec(Q)}\n\n")
    L.append(f"p3 : TriePath 3\np3 = {ivec(P3)}\n\n")
    L.append(f"k34 : Fin 81\nk34 = {ifin(Q)}\n\n")
    add("inst-code₁", f"code₁ {iv(Q[3:])} ≡ {FINI[1]}", "refl")
    add("inst-code₂", f"code₂ {iv(P10)} ≡ {ifin(P10)}", "refl")
    add("inst-code₃", f"code₃ {iv(P3)} ≡ {ifin(P3)}", "refl")
    add("inst-leaf-of", "leaf-of (code₄ q) ≡ q", "refl")
    add("inst-code₄-leaf-of", "code₄ (leaf-of k34) ≡ k34", "refl")
    add("inst-toℕ-code₄", "toℕ (code₄ q) ≡ 34", "refl")
    add("inst-toℕ-code₃", "toℕ (code₃ p3) ≡ 11", "refl")
    add("inst-lin3-lin27", "lin 3 p3 ≡ lin27 (toState27 p3)", "refl")
    add("inst-lin4-lin81", "lin81 (high4→st81 q) ≡ lin 4 q", "refl")

    L.append("-- ===== §2c 前缀分解律的实例（Fin 级） =====\n")
    add("inst-code-split-3+1", f"vec→fin 4 {iv(P3 + Q[3:])} ≡ combine (code₃ p3) (tritToFin3 T₁)", "refl")
    add("inst-code-split-1+3", f"vec→fin 4 {iv(Q[:1] + P3)} ≡ combine (tritToFin3 T₁) (code₃ p3)", "refl")
    add("inst-code-split-3+3", f"vec→fin 6 {iv(P3 + P3)} ≡ combine (code₃ p3) (code₃ p3)", "refl")
    add("inst-code-split-4+2", f"vec→fin 6 {iv(Q + R21)} ≡ combine (code₄ q) (vec→fin 2 {iv(R21)})", "refl")
    add("inst-lin-split-1021", f"lin 4 {iv(P10 + R21)} ≡ 34", "refl")

    L.append("-- ===== §2d 前缀下面是哪一段：类型归约后的断言 =====\n")
    add("inst-lin-bound-21", f"lin 2 {iv(R21)} < 9", f"lin-bound 2 {iv(R21)}")
    add("inst-prefix-lower-1021", f"27 ≤ lin 4 {iv(P10 + R21)}", f"prefix-lower 2 2 {iv(P10)} {iv(R21)}")
    add("inst-prefix-upper-1021", f"lin 4 {iv(P10 + R21)} < 36", f"prefix-upper 2 2 {iv(P10)} {iv(R21)}")
    add("inst-prefix-cover-10", f"lin 4 ({iv(P10)} ++ (fin→vec 2 ({ifin(R21)}))) ≡ 27 + 7",
        f"prefix-cover 2 2 {iv(P10)} ({ifin(R21)})")
    add("inst-prefix-separate", f"prefix-separate 2 2 {iv(P10)} {iv(P10)} {iv(R21)} {iv(R21)} refl ≡ refl", "refl")

    L.append("-- ===== §2e 与 State27 / Fin 81 的桥 =====\n")
    add("inst-toState27", f"toState27 p3 ≡ {ist27(P3)}", "refl")
    add("inst-toPath3", f"toPath3 {ist27(P3)} ≡ p3", "refl")
    add("inst-code₃-st27", "st27-code (toState27 p3) ≡ code₃ p3", "refl")
    add("inst-level₄", f"vec→fin 4 {iv(P3 + Q[3:])} ≡ combine (st27-code (toState27 p3)) (tritToFin3 T₁)", "refl")
    add("inst-st81-code-trie", "st81-code (high4→st81 q) ≡ code₄ q", "refl")
    add("inst-bracketings-agree",
        "combine (st27-code (toState27 (front3 q))) (tritToFin3 (last4 q)) ≡ st81-code (high4→st81 q)", "refl")
    return "".join(L)


def check_text():
    src = open(TRIE_SRC, encoding="utf-8").read()
    sigs = signatures(src)
    out = [CHECK_HEAD, f"\n-- ===== §1 Logic.TernaryTrie4：{len(sigs)} 条顶层签名 =====\n\n"]
    for name, typ in sigs:
        out.append(f"chk-{name} : {typ}\nchk-{name} = {name}\n\n")
    out.append(inst_text())
    return "".join(out), len(sigs)


# ---------- 负控制 ----------
# 每份控制件断言一个错误的陈述，内核必须以恰好一个 [UnequalTerms] 拒绝；错误值先在这里核对「≠ 真值」。
# Trie 值上做不出负控制：Trie n 只有满树一种取值（trie-unique）——所以控制件都落在编码与桥上。
NEG_HEAD = """{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module @MOD@ where

open import Data.Nat using (_+_; _*_; _^_)
open import Data.Fin using (combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; tritToFin3)
open import Sovereign.Logic.State27 using (st27-code)
open import Sovereign.Logic.Tryte729Split using (vec→fin; lin; st81-code; high4→st81)
open import Sovereign.Logic.TernaryTrie4 using (code₃; code₄; level₄; toState27)

"""

NEGS = []


def neg(mod, comment, name, lhs, rhs, mirror_lhs, mirror_rhs):
    assert mirror_lhs != mirror_rhs, (mod, "控制件的陈述在镜像里为真", mirror_lhs, mirror_rhs)
    NEGS.append((mod, NEG_HEAD.replace("@MOD@", mod) + "".join(f"-- {line}\n" for line in comment)
                 + f"{name} : {lhs} ≡ {rhs}\n{name} = refl\n"))


A102 = (1, 0, 2)
A110 = (1, 1, 0)
neg("NegTrie4WrongCode3",
    ["错误的断言：第 3 层的路径 (1,0,2) 与 (1,1,0) 编码相同（11 与 12）。",
     "Logic.TernaryTrie4.path-code-injective 说等长路径码相同就是同一条路径。内核必须报否，恰好一个 [UnequalTerms]。"],
    "wrong-code₃", f"code₃ ({ivec(A102)})", f"code₃ ({ivec(A110)})", lin(A102), lin(A110))

neg("NegTrie4WrongBlock",
    ["错误的断言：长度 2 的前缀下面一块是 27 个叶子（权重写成 3^3），而不是 9 个（3^2）。",
     "对前缀 (1,0)、后缀 (2,1)：按 3^3 读是 3·27 + 7 = 88，按 3^2 读是 3·9 + 7 = 34（Logic.TernaryTrie4.lin-split）。",
     "内核必须报否，恰好一个 [UnequalTerms]。"],
    "wrong-block",
    f"lin 4 {iv(P10 + R21)}",
    f"lin 2 {iv(P10)} * 3 ^ 3 + lin 2 {iv(R21)}",
    lin(P10 + R21), lin(P10) * 27 + lin(R21))

neg("NegTrie4WrongLevel4",
    ["错误的断言：第 4 层展开时家的数字被换了——(1,0,2) 接 2 的编码，被写成 (1,0,2) 接 1 的（34，而真是 35）。",
     "Logic.TernaryTrie4.level₄：前三层的 State27 编码 × 3 + 家。内核必须报否，恰好一个 [UnequalTerms]。"],
    "wrong-level₄",
    f"vec→fin 4 {iv(A102 + (2,))}",
    f"combine (st27-code (toState27 ({ivec(A102)}))) (tritToFin3 T₁)",
    lin(A102 + (2,)), combine(st27_code(A102), 1, 3))

neg("NegTrie4WrongState81",
    ["错误的断言：State81 (1, (0,2,1)) 的编码等于叶子 (1,0,2,2) 的编码（34 被写成 35）。",
     "Logic.TernaryTrie4.st81-code-trie：State81 的编码就是叶子的 Fin 81 编码。内核必须报否，恰好一个 [UnequalTerms]。"],
    "wrong-state81",
    f"st81-code (high4→st81 ({ivec(Q)}))",
    f"code₄ ({ivec((1, 0, 2, 2))})",
    st81_code(high4_to_st81(Q)), lin((1, 0, 2, 2)))

neg("NegTrie4PrefixShared",
    ["错误的断言：前缀 (0,1) 与 (1,0) 有公共叶子（接同一个后缀 (2,) 之后是同一个 3 位路径）。",
     "Logic.TernaryTrie4.prefix-separate：公共叶子的两条路径前缀相同。(0,1,2) 是 5，(1,0,2) 是 11。",
     "内核必须报否，恰好一个 [UnequalTerms]。"],
    "wrong-shared-leaf",
    f"{iv((0, 1))} ++ {iv((2,))}",
    f"{iv((1, 0))} ++ {iv((2,))}",
    (0, 1, 2), (1, 0, 2))

neg("NegTrie4Split4+2",
    ["错误的断言：4+2 分解律里低 2 位的码被换了（后缀 (2,1) = 7 被写成 (2,2) = 8）：313 被写成 314。",
     "Logic.TernaryTrie4.code-split-4+2：vec→fin 6 (p ++ r) = combine (vec→fin 4 p) (vec→fin 2 r)。",
     "内核必须报否，恰好一个 [UnequalTerms]。"],
    "wrong-split-4+2",
    f"vec→fin 6 {iv(Q + R21)}",
    f"combine (vec→fin 4 {iv(Q)}) (vec→fin 2 {iv((2, 2))})",
    lin(Q + R21), combine(lin(Q), lin((2, 2)), 9))


if "--write-check" in sys.argv:
    out = sys.argv[sys.argv.index("--write-check") + 1]
    ct, n = check_text()
    open(out, "w", encoding="utf-8").write(ct)
    print(f"已生成 {out}：{ct.count(chr(10))} 行，{len(ct)} 字符；引用 {n} 条顶层签名")

if "--write-neg" in sys.argv:
    out = sys.argv[sys.argv.index("--write-neg") + 1]
    for mod, txt in NEGS:
        open(os.path.join(out, mod + ".agda"), "w", encoding="utf-8").write(txt)
    print(f"已生成 {len(NEGS)} 份负控制到 {out}/NegTrie4*.agda（每份的错误陈述在镜像里都核对过为假）")

print(f"实例：叶子 {Q} 的码 {lin(Q)}；前缀 {P10} 的码 {lin(P10)}，深度 4 下面的叶子码 27..35")
print(f"ALL_OK  用时 {time.time() - T0:.1f} 秒")
