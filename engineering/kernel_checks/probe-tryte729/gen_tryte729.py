#!/usr/bin/env python3
"""Tryte（6 trit，729 态）的 4+2 拆分与进位链——按内核定义逐步镜像的全枚举对账，并生成 Tryte729Table.agda。

对应 Logic.Tryte729Split 的定义（数字大头在前：头一位是最高位）：
  vec→fin n (x ∷ xs) = combine (tritToFin3 x) (vec→fin n xs)          combine i j 读作 3^n·i + j
  fin→vec n k        = (k / 3^n 的个位) ∷ fin→vec n (k % 3^n)
  st9-code (x , y)   = 3x + y；st81-code (a , s) = 27a + st27-code s；st27-code (a , b , c) = 9a + 3b + c
  split729 k         = (st81-decode (k / 9) , st9-decode (k % 9))；join729 (首 , 赞) = 9·首 + 赞
  incT / ripple      = 进位链（给最后一位加 1，2 加 1 归零并进位，一路往上传）；inc9、inc81、inc-split、inc729；
  incTryte t         = ripple 6 t 丢掉进位（数字串上的写法）
  lin n v            = Σ 位值 × 3^(n-1-i)
逐条核对（全部 729 个 Tryte、9 个 State9、81 个 State81；每一条都对应 Tryte729Table 里的一行 refl）：
  E2 split-trite     split729 (trite→fin t) = (首 t , 赞 t)            —— 4+2 拆分就是按数字读
  E3 inc9-toℕ        lin9 (新) + 9·进位 = 1 + lin9 (原)；inc81-toℕ 同形（81）
  E4 inc729-toℕ      toℕ (inc729 k) = (k + 1) % 729                   —— 进位链与算术增量一致
  E5 incTryte-inc729 trite→fin (incTryte t) = inc729 (trite→fin t)      —— 6 位数字串上的行波进位，编码后就是拆分上的增量
  E6 pair27-trite    combine (前 3 位的编码) (后 3 位的编码) = trite→fin t —— 与 State27 的 3+3 读法一致
  E7 trite→T6-pair   换成 T6Vec 6 再对半拆（BridgeT6State27）= 先按 Trit 对半拆（head27 / tail27）
往返（toℕ-trite→fin、split↔join、fin↔trite）在模块里是结构证明，不在这里枚举。
用法：python3 -I engineering/kernel_checks/probe-tryte729/gen_tryte729.py [--write <Tryte729Table.agda>] [--write-check <CheckTryte729Split.agda>] [--write-neg <neg 目录>]
不带参数只对账并打印检查件、负控制用的实例数值。
--write-check 生成检查件：§1 把两个模块的每一条顶层签名重述一遍（类型逐字取自模块源文件），
§2 的实例数值由上面的镜像算出——检查件里没有手打的数值。
--write-neg 生成负控制（10 份）：每份的错误陈述先在镜像里核对过「为假」。
"""
import itertools
import os
import re
import sys
import time

T0 = time.time()
TRITS = list(itertools.product(range(3), repeat=6))        # t[0] 是最高位（方）
assert len(TRITS) == 729


# ---------- 内核定义的镜像 ----------
def vec_to_fin(v):
    """Tryte729Split.vec→fin。"""
    k = 0
    for t in v:
        k = 3 * k + t
    return k


def fin_to_vec(n, k):
    """Tryte729Split.fin→vec。"""
    assert 0 <= k < 3 ** n
    return tuple((k // 3 ** i) % 3 for i in range(n - 1, -1, -1))


def lin(v):
    """Tryte729Split.lin：位置读数。"""
    return vec_to_fin(v)


def st27_code(s):
    a, b, c = s
    return 9 * a + 3 * b + c


def st81_code(hi):
    a, s = hi
    return 27 * a + st27_code(s)


def st9_code(lo):
    x, y = lo
    return 3 * x + y


def st81_decode(q):
    """remQuot {3} 27：先取方，再对剩下的做 st27-decode。"""
    r = q % 27
    return (q // 27, (r // 9, (r % 9) // 3, r % 3))


def st9_decode(r):
    return (r // 3, r % 3)


def split729(k):
    q, r = k // 9, k % 9
    return st81_decode(q), st9_decode(r)


def join729(hi, lo):
    return 9 * st81_code(hi) + st9_code(lo)


def inc_t(t):
    """incT：一位加 1，返回 (进位 , 新数字)。"""
    return [(False, 1), (False, 2), (True, 0)][t]


def ripple(v):
    """ripple：给最后一位加 1，再往上进位，返回 (进位输出 , 新数字串)；空串的进位输入直接输出。"""
    if not v:
        return True, ()
    c, rest = ripple(v[1:])
    if not c:
        return False, (v[0],) + rest
    c2, x = inc_t(v[0])
    return c2, (x,) + rest


def inc9(lo):
    c, v = ripple(lo)
    return c, v


def inc81(hi):
    a, (b, cc, d) = hi
    c, v = ripple((a, b, cc, d))
    return c, (v[0], (v[1], v[2], v[3]))


def inc_split(hi, lo):
    """inc-split：先加低 2 trit，满 9 向高 4 trit 进位；最高位的进位丢掉。"""
    c, lo2 = inc9(lo)
    if not c:
        return hi, lo2
    return inc81(hi)[1], lo2


def inc729(k):
    hi, lo = split729(k)
    return join729(*inc_split(hi, lo))


def t6_pair27(v):
    """BridgeT6State27.t6Vec6-to-pair27：T6Vec 6（按位换成 Fin 3 的 Trit 串）对半拆。"""
    return (tuple(v[:3]), tuple(v[3:]))


def carry(b):
    return 1 if b else 0


# ---------- 对账 ----------
c = itertools.count()
for n in range(7):                                   # 往返：全部长度 ≤ 6 的 Trit 串
    for v in itertools.product(range(3), repeat=n):
        k = vec_to_fin(v)
        assert fin_to_vec(n, k) == v
        assert vec_to_fin(fin_to_vec(n, k)) == k
        assert k == lin(v)
        next(c)
assert next(c) == (3 ** 7 - 1) // 2

for lo in itertools.product(range(3), repeat=2):     # E3：inc9
    ci, lo2 = inc9(lo)
    assert st9_code(lo2) + 9 * carry(ci) == 1 + st9_code(lo), (lo, ci, lo2)
    next(c)
for hi in itertools.product(range(3), repeat=4):     # E3：inc81
    h = (hi[0], (hi[1], hi[2], hi[3]))
    ci, h2 = inc81(h)
    assert st81_code(h2) + 81 * carry(ci) == 1 + st81_code(h), (h, ci, h2)
    next(c)
for t in TRITS:
    k = vec_to_fin(t)
    hi, lo = split729(k)
    assert join729(hi, lo) == k
    assert hi == (t[0], (t[1], t[2], t[3])) and lo == (t[4], t[5]), (t, hi, lo)          # E2
    assert inc729(k) == (k + 1) % 729, (t, k, inc729(k))                                 # E4
    assert vec_to_fin(ripple(t)[1]) == inc729(k), t                                      # E5
    assert 27 * vec_to_fin(t[:3]) + vec_to_fin(t[3:]) == k, t                            # E6
    assert t6_pair27(list(t)) == (t[:3], t[3:]), t                                       # E7
    next(c)
print(f"对账 OK：往返 1,093 个 Trit 串、inc9 9 个、inc81 81 个、729 个 Tryte 上 E2 / E4 / E5 / E6 / E7 全部成立（{next(c)} 次断言组）")

# ---------- 检查件与负控制用的实例 ----------
T242 = (0, 2, 2, 2, 2, 2)
T100 = (0, 1, 0, 2, 0, 1)
T728 = (2, 2, 2, 2, 2, 2)
T720 = (2, 2, 2, 2, 0, 0)
INSTANCES = (("242", "低 2 trit 满 8，加 1 向首进位", T242), ("100", "不进位", T100),
             ("728", "全 2，加 1 回绕到 0", T728), ("720", "首 = 80、赞 = 0", T720))


def show(name, note, t):
    k = vec_to_fin(t)
    hi, lo = split729(k)
    hi2, lo2 = split729(inc729(k))
    print(f"实例 {name}（{note}）: t = {t}  k = {k}  split = {hi} {lo}  inc = {inc729(k)}  "
          f"split(inc) = {hi2} {lo2}  incTryte = {ripple(t)[1]}")


for name, note, t in INSTANCES:
    show(name, note, t)
assert split729(242) == ((0, (2, 2, 2)), (2, 2)) and inc729(242) == 243
assert split729(243) == ((1, (0, 0, 0)), (0, 0))
assert split729(100) == ((0, (1, 0, 2)), (0, 1)) and inc729(100) == 101
assert inc729(728) == 0 and inc729(0) == 1

# ---------- 生成 Tryte729Table.agda ----------
TRI = ("T₀", "T₁", "T₂")
FIN = ("fin₀", "fin₁", "fin₂")


def vec(v):
    return " ∷ ".join(TRI[x] for x in v) + " ∷ []"


def st81(hi):
    a, (b, cc, d) = hi
    return f"({FIN[a]} , ({FIN[b]} , {FIN[cc]} , {FIN[d]}))"


def st9(lo):
    return f"({FIN[lo[0]]} , {FIN[lo[1]]})"


HEAD = """{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.Tryte729Table
-- 【机器生成，勿手改】由 engineering/kernel_checks/probe-tryte729/gen_tryte729.py 生成（2026-12-17）。
-- Logic.Tryte729Split 里的定理在有限状态空间上逐个归约的证明，每一行都是内核对一个具体状态的直接计算：
--   ★★ split-trite      729 个 Tryte：4+2 拆分 = 按数字读（首 = 前 4 位，赞 = 后 2 位）
--   ★★ inc9-toℕ           9 个 State9：低 2 trit 的进位链与算术增量一致
--   ★★ inc81-toℕ         81 个 State81：高 4 trit 的进位链与算术增量一致
--   ★★ inc729-toℕ       729 个 Tryte：inc729 与「加 1 模 729」一致
--   ★★ incTryte-inc729  729 个 Tryte：数字串上的行波进位（incTryte），编码后就是拆分上的增量（inc729）
--   ★  pair27-trite     729 个 Tryte：前 3 位与后 3 位各自按 State27 编码再 combine，就是整个 6 位的编码
--   ★★ inc729-toℕᶠ      推论：对每个 Fin 729，inc729 都是「加 1 模 729」（任何一个 k 都是某个 Tryte 的编码）
-- 状态空间是穷尽的（3⁶ = 729、3² = 9、3⁴ = 81），所以这些枚举是证明，不是抽查。
-- 生成前先在 Python 里按同一定义逐条对账（同一脚本）。
module Sovereign.Logic.Tryte729Table where

open import Data.Nat using (suc; _+_; _*_; _%_)
open import Data.Fin using (Fin; combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Bool using (Bool)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Logic.State27 using (State27; st27-code)
open import Sovereign.Logic.Tryte729Split
  using (State9; State81; lin9; lin81; carry→ℕ; split729; trite→fin; fin→trite; trite→fin-fin→trite;
         inc9; inc81; inc729; incTryte; ripple; front4; back2; high4→st81; low2→st9; head27; tail27; Tryte₆)

pattern fin₀ = fzero
pattern fin₁ = fsuc fzero
pattern fin₂ = fsuc (fsuc fzero)
"""


def block(title, name, typ, clause):
    out = [f"\n-- ★★ {title}\n{name} : {typ}\n"]
    out += [f"{name} {lhs} = refl" for lhs in clause]
    return "\n".join(out) + "\n"


parts = [HEAD]
parts.append(block("4+2 拆分 = 按数字读", "split-trite",
                   "∀ t → split729 (trite→fin t) ≡ (high4→st81 (front4 t) , low2→st9 (back2 t))",
                   [f"({vec(t)})" for t in TRITS]))
parts.append(block("低 2 trit 的进位链", "inc9-toℕ",
                   "∀ s → lin9 (proj₂ (inc9 s)) + 9 * carry→ℕ (proj₁ (inc9 s)) ≡ suc (lin9 s)",
                   [st9(lo) for lo in itertools.product(range(3), repeat=2)]))
parts.append(block("高 4 trit 的进位链", "inc81-toℕ",
                   "∀ s → lin81 (proj₂ (inc81 s)) + 81 * carry→ℕ (proj₁ (inc81 s)) ≡ suc (lin81 s)",
                   [st81((h[0], (h[1], h[2], h[3]))) for h in itertools.product(range(3), repeat=4)]))
parts.append(block("inc729 与「加 1 模 729」一致", "inc729-toℕ",
                   "∀ t → toℕ (inc729 (trite→fin t)) ≡ suc (toℕ (trite→fin t)) % 729",
                   [f"({vec(t)})" for t in TRITS]))
parts.append(block("数字串上的行波进位，编码后就是拆分上的增量", "incTryte-inc729",
                   "∀ t → trite→fin (incTryte t) ≡ inc729 (trite→fin t)",
                   [f"({vec(t)})" for t in TRITS]))
parts.append(block("前 3 位与后 3 位各自编码，就是整个 6 位的编码", "pair27-trite",
                   "∀ t → combine (st27-code (head27 t)) (st27-code (tail27 t)) ≡ trite→fin t",
                   [f"({vec(t)})" for t in TRITS]))
parts.append("""
-- ★★ 推论：对每个 Fin 729 都成立（任何一个 k 都是某个 Tryte 的编码）
inc729-toℕᶠ : ∀ k → toℕ (inc729 k) ≡ suc (toℕ k) % 729
inc729-toℕᶠ k =
  trans (trans (sym (cong toℕ (cong inc729 (trite→fin-fin→trite k))))
               (inc729-toℕ (fin→trite k)))
        (cong (λ z → suc (toℕ z) % 729) (trite→fin-fin→trite k))
""")

text = "".join(parts)
if "--write" in sys.argv:
    out = sys.argv[sys.argv.index("--write") + 1]
    open(out, "w", encoding="utf-8").write(text)
    print(f"已生成 {out}：{text.count(chr(10))} 行，{len(text)} 字符")

# ---------- 生成 CheckTryte729Split.agda ----------
# §1 把两个模块的每一条顶层签名重述一遍：类型逐字取自模块源文件，不在这里再抄。
# §2 的实例全部由上面的镜像算出；检查件里没有手打的数值。
HERE = os.path.dirname(os.path.abspath(__file__))
SPLIT_SRC = os.path.join(HERE, "..", "..", "..", "src", "Sovereign", "Logic", "Tryte729Split.agda")

CHECK_HEAD = """{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTryte729Split —— Logic.Tryte729Split / Logic.Tryte729Table 的独立检查件
--
-- 【机器生成，勿手改】由 engineering/kernel_checks/probe-tryte729/gen_tryte729.py 生成（--write-check）。
-- §1 把两个模块的每一条顶层签名重述一遍（chk-名字：类型逐字取自模块源文件）——名字存在，且类型与模块里的一致；
-- §2 是内核直接归约的实例，数值由同一脚本的 Python 镜像算出（不是手打）：
--     242 → 243（低 2 trit 满 8，加 1 向首进位）、100 → 101（不进位）、728 → 0（全 2，回绕）、720 → 721。
-- 全称的结论（往返、拆分 = 按数字读、进位链 = 算术增量）在两个模块里已经证完，这里不重证，只做引用与实例。
-- 负控制在 probe-tryte729/neg/（neg_control.sh）。本文件只做检查，不新增 postulate / hole / REWRITE 规则。
module CheckTryte729Split where

open import Data.Bool using (Bool; false; true)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_; _%_)
open import Data.Fin using (Fin; combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; tritToℕ; tritToFin3)
open import Sovereign.Logic.State27 using (State27; st27-code)
open import Sovereign.Synthesis.Homotopy.T6CayleyVec using (T6Vec)
open import Sovereign.Logic.BridgeT6State27 using (t6Vec6-to-pair27)
open import Sovereign.Logic.Tryte729Split
open import Sovereign.Logic.Tryte729Table
"""

FINI = ("fzero", "fsuc fzero", "fsuc (fsuc fzero)")


def ivec(v):
    return " ∷ ".join(TRI[x] for x in v) + " ∷ []"


def ist9(lo):
    return f"({FINI[lo[0]]} , {FINI[lo[1]]})"


def ist27(s):
    return "(" + " , ".join(FINI[x] for x in s) + ")"


def ist81(hi):
    a, (b, cc, d) = hi
    return f"({FINI[a]} , {ist27((b, cc, d))})"


def ipair(p):
    return f"({ist81(p[0])} , {ist9(p[1])})"


def signatures(src):
    """模块源文件里的顶层签名：顶格的「名字 : 类型」单行（where 块里的局部定义有缩进，不会进来）。"""
    out = []
    for line in src.splitlines():
        if line.startswith("--"):
            continue
        m = re.match(r"^(\S+) : (.+)$", line)
        if m:
            out.append((m.group(1), m.group(2)))
    return out


def inst_text():
    L = ["\n-- ===== §2a 四个实例：编码、拆分、增量、往返 =====\n"]

    def add(name, lhs, rhs):
        L.append(f"{name} : {lhs} ≡ {rhs}\n{name} = refl\n\n")

    for tag, _note, t in INSTANCES:
        k = vec_to_fin(t)
        p, p2 = split729(k), split729(inc729(k))
        L.append(f"t{tag} : Tryte₆\nt{tag} = {ivec(t)}\n\n")
        add(f"chk-toℕ-{tag}", f"toℕ (trite→fin t{tag})", str(k))
        add(f"chk-lin6-{tag}", f"lin6 t{tag}", str(k))
        add(f"chk-fin→trite-{tag}", f"fin→trite (trite→fin t{tag})", f"t{tag}")
        add(f"chk-front4-{tag}", f"front4 t{tag}", ivec(t[:4]))
        add(f"chk-back2-{tag}", f"back2 t{tag}", ivec(t[4:]))
        add(f"chk-split-{tag}", f"split729 (trite→fin t{tag})", ipair(p))
        add(f"chk-join-split-{tag}", f"join729 (split729 (trite→fin t{tag}))", f"trite→fin t{tag}")
        add(f"chk-split-join-{tag}", f"split729 (join729 {ipair(p)})", ipair(p))
        add(f"chk-inc-{tag}", f"split729 (inc729 (trite→fin t{tag}))", ipair(p2))
        add(f"chk-inc-split-{tag}", f"inc-split {ipair(p)}", ipair(p2))
        add(f"chk-incTryte-{tag}", f"incTryte t{tag}", ivec(ripple(t)[1]))
        add(f"chk-toℕ-incTryte-{tag}", f"toℕ (trite→fin (incTryte t{tag}))", str(inc729(k)))
        add(f"chk-ripple-{tag}", f"ripple 6 t{tag}", f"({'true' if ripple(t)[0] else 'false'} , {ivec(ripple(t)[1])})")
        add(f"chk-head27-{tag}", f"head27 t{tag}", ist27(t[:3]))
        add(f"chk-tail27-{tag}", f"tail27 t{tag}", ist27(t[3:]))
        add(f"chk-pair27-{tag}", f"combine (st27-code (head27 t{tag})) (st27-code (tail27 t{tag}))", f"trite→fin t{tag}")

    L.append("-- ===== §2b 进位链：一位、低 2 trit、高 4 trit =====\n")
    for x in range(3):
        c, y = inc_t(x)
        add(f"chk-incT-{x}", f"incT {TRI[x]}", f"({'true' if c else 'false'} , {TRI[y]})")
    add("chk-carry→ℕ-false", "carry→ℕ false", "zero")
    add("chk-carry→ℕ-true", "carry→ℕ true", "suc zero")
    for lo in ((0, 1), (2, 1), (2, 2)):
        c, lo2 = inc9(lo)
        add(f"chk-inc9-{lo[0]}{lo[1]}", f"inc9 {ist9(lo)}", f"({'true' if c else 'false'} , {ist9(lo2)})")
    for hi in ((0, (0, 0, 1)), (2, (2, 1, 2)), (2, (2, 2, 2))):
        h = (hi[0], hi[1])
        c, h2 = inc81(h)
        add("chk-inc81-" + str(hi[0]) + "".join(map(str, hi[1])), f"inc81 {ist81(h)}", f"({'true' if c else 'false'} , {ist81(h2)})")

    L.append("-- ===== §2c 任意长度：位置编码与位置读数 =====\n")
    for v in ((1, 0, 2), (2, 0, 1, 1, 0)):
        n = len(v)
        add(f"chk-vec→fin-{n}", f"toℕ (vec→fin {n} ({ivec(v)}))", str(vec_to_fin(v)))
        add(f"chk-fin→vec-{n}", f"fin→vec {n} (vec→fin {n} ({ivec(v)}))", ivec(v))
    return "".join(L)


def check_text():
    split_src = open(SPLIT_SRC, encoding="utf-8").read()
    out = [CHECK_HEAD]
    for title, src in (("§1a Logic.Tryte729Split", split_src), ("§1b Logic.Tryte729Table", text)):
        sigs = signatures(src)
        out.append(f"\n-- ===== {title}：{len(sigs)} 条顶层签名 =====\n\n")
        for name, typ in sigs:
            out.append(f"chk-{name} : {typ}\nchk-{name} = {name}\n\n")
    out.append(inst_text())
    return "".join(out)


if "--write-check" in sys.argv:
    out = sys.argv[sys.argv.index("--write-check") + 1]
    ct = check_text()
    open(out, "w", encoding="utf-8").write(ct)
    n = sum(len(signatures(s)) for s in (open(SPLIT_SRC, encoding="utf-8").read(), text))
    print(f"已生成 {out}：{ct.count(chr(10))} 行，{len(ct)} 字符；引用 {n} 条顶层签名")
# ---------- 负控制 ----------
# 每份控制件断言一个错误的陈述，内核必须以恰好一个 [UnequalTerms] 拒绝。
# 错误值在这里明确写出，并先在镜像里核对「错误值 ≠ 真值」——免得控制件是因为别的原因转红的。
NEG_HEAD = """{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module @MOD@ where

open import Data.Nat using (suc; _+_; _*_)
open import Data.Bool using (Bool; true; false)
open import Data.Fin using (Fin; combine; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Logic.State27 using (st27-code)
open import Sovereign.Logic.Tryte729Split
  using (State9; State81; lin9; lin81; carry→ℕ; split729; join729; trite→fin; fin→trite;
         inc9; inc81; inc729; incTryte; head27; tail27; Tryte₆)

"""

NEGS = []


def neg(mod, comment, name, lhs, rhs, mirror_lhs, mirror_rhs):
    assert mirror_lhs != mirror_rhs, (mod, "控制件的陈述在镜像里为真", mirror_lhs, mirror_rhs)
    NEGS.append((mod, NEG_HEAD.replace("@MOD@", mod) + "".join(f"-- {line}\n" for line in comment)
                 + f"{name} : {lhs} ≡ {rhs}\n{name} = refl\n"))


T81 = (1, 0, 0, 0, 0, 0)
T001 = (0, 0, 0, 0, 0, 1)
p242, p243 = split729(242), split729(243)
p81 = split729(vec_to_fin(T81))
s2222 = (2, (2, 2, 2))
s22 = (2, 2)

# 1 拆分：首的个位被改
neg("NegTryte729WrongSplit",
    ["错误的断言：242 的首是 (0 , 2,2,1)。真值是 (0 , 2,2,2)：242 = 9·26 + 8。",
     "Logic.Tryte729Split.split729 用 stdlib 的 Fin 乘积双射（首 = k / 9，赞 = k % 9），",
     "Logic.Tryte729Table.split-trite 对 729 个 Tryte 逐个证明「拆分就是按数字读」。",
     "内核必须报否，恰好一个 [UnequalTerms]。"],
    "wrong-split", f"split729 (trite→fin ({ivec(T242)}))", ipair(((0, (2, 2, 1)), (2, 2))), p242, ((0, (2, 2, 1)), (2, 2)))

# 2 拆分的边界：把首按 3 位读（3+3），而不是 4+2
neg("NegTryte729WrongBoundary",
    ["错误的断言：81 的首是 (0 , 1,0,0)，即把首当成 3 位、方位的权重当成 27。",
     "真值是 (1 , 0,0,0)：4+2 拆分里首是 4 位，方位的权重是 81。",
     "内核必须报否，恰好一个 [UnequalTerms]。"],
    "wrong-boundary", f"split729 (trite→fin ({ivec(T81)}))", ipair(((0, (1, 0, 0)), (0, 0))), p81, ((0, (1, 0, 0)), (0, 0)))

# 3 进位链：低 2 trit 满 8 加 1 之后没有向首进位
neg("NegTryte729WrongCarry",
    ["错误的断言：242 加 1 之后还是首 26、赞 0（即 234）。真值是首 27、赞 0（即 243）：赞满 9 要进到首。",
     "内核必须报否，恰好一个 [UnequalTerms]。"],
    "wrong-carry", f"split729 (inc729 (trite→fin ({ivec(T242)})))", ipair(((0, (2, 2, 2)), (0, 0))), p243, ((0, (2, 2, 2)), (0, 0)))

# 4 进位链：全 2 加 1 不回绕（停在 728）
neg("NegTryte729NoWrap",
    ["错误的断言：728（全 2）加 1 还是 728。真值是 0：最高位的进位丢掉，模 729 回绕。",
     "内核必须报否，恰好一个 [UnequalTerms]。"],
    "no-wrap", f"toℕ (inc729 (trite→fin ({ivec(T728)})))", "728", vec_to_fin(ripple(T728)[1]), 728)

# 5 与 State27 的接口：前后两半接反
neg("NegTryte729WrongPair27",
    ["错误的断言：combine (后 3 位的编码) (前 3 位的编码) = 整个 6 位的编码。",
     "真值里 combine 的第一个分量是前 3 位（权重 27）：对 1 来说是 combine 1 0 = 27，不是 1。",
     "内核必须报否，恰好一个 [UnequalTerms]。"],
    "wrong-pair27",
    f"combine (st27-code (tail27 ({ivec(T001)}))) (st27-code (head27 ({ivec(T001)})))",
    f"trite→fin ({ivec(T001)})",
    27 * st27_code(T001[3:]) + st27_code(T001[:3]), vec_to_fin(T001))

# 6 数字串上的增量：进错位
neg("NegTryte729WrongIncTryte",
    ["错误的断言：incTryte 给 100 的结果是 (0,1,0,2,1,1)（在倒数第二位上加 1）。真值是 (0,1,0,2,0,2)：加在最后一位。",
     "内核必须报否，恰好一个 [UnequalTerms]。"],
    "wrong-incTryte", f"incTryte ({ivec(T100)})", ivec((0, 1, 0, 2, 1, 1)), ripple(T100)[1], (0, 1, 0, 2, 1, 1))

# 7 高 4 trit 的进位输出丢了
neg("NegTryte729NoCarryOut",
    ["错误的断言：首 = 80（全 2）加 1 的进位输出是 false。真值是 true：高 4 trit 满 81 要向 729 进位。",
     "内核必须报否，恰好一个 [UnequalTerms]。"],
    "no-carry-out", f"proj₁ (inc81 {ist81(s2222)})", "false", inc81(s2222)[0], False)

# 8 解码：低 2 trit 接反
neg("NegTryte729WrongDecode",
    ["错误的断言：编码再解码，100 回来是 (0,1,0,2,0,2)。真值是原来的 (0,1,0,2,0,1)。",
     "内核必须报否，恰好一个 [UnequalTerms]。"],
    "wrong-decode", f"fin→trite (trite→fin ({ivec(T100)}))", ivec((0, 1, 0, 2, 0, 2)), T100, (0, 1, 0, 2, 0, 2))

# 9 低 2 trit 的进位权重写错（3 而不是 9）
neg("NegTryte729CarryWeight9",
    ["错误的断言：赞加 1 时「新读数 + 3·进位 = 原读数 + 1」。对赞 = 8：左边 0 + 3 = 3，右边 9。",
     "进位输出要按满 9 算（Logic.Tryte729Table.inc9-toℕ）。内核必须报否，恰好一个 [UnequalTerms]。"],
    "wrong-carry-weight-9",
    f"lin9 (proj₂ (inc9 {ist9(s22)})) + 3 * carry→ℕ (proj₁ (inc9 {ist9(s22)}))",
    f"suc (lin9 {ist9(s22)})",
    st9_code(inc9(s22)[1]) + 3 * carry(inc9(s22)[0]), 1 + st9_code(s22))

# 10 高 4 trit 的进位权重写错（9 而不是 81）
neg("NegTryte729CarryWeight81",
    ["错误的断言：首加 1 时「新读数 + 9·进位 = 原读数 + 1」。对首 = 80：左边 0 + 9 = 9，右边 81。",
     "进位输出要按满 81 算（Logic.Tryte729Table.inc81-toℕ）。内核必须报否，恰好一个 [UnequalTerms]。"],
    "wrong-carry-weight-81",
    f"lin81 (proj₂ (inc81 {ist81(s2222)})) + 9 * carry→ℕ (proj₁ (inc81 {ist81(s2222)}))",
    f"suc (lin81 {ist81(s2222)})",
    st81_code(inc81(s2222)[1]) + 9 * carry(inc81(s2222)[0]), 1 + st81_code(s2222))

if "--write-neg" in sys.argv:
    out = sys.argv[sys.argv.index("--write-neg") + 1]
    for mod, txt in NEGS:
        open(os.path.join(out, mod + ".agda"), "w", encoding="utf-8").write(txt)
    print(f"已生成 {len(NEGS)} 份负控制到 {out}/NegTryte729*.agda（每份的错误陈述在镜像里都核对过为假）")

print(f"ALL_OK  用时 {time.time() - T0:.1f} 秒")
