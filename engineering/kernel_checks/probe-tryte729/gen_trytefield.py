#!/usr/bin/env python3
"""21-trit 字的字段边界（Logic.TryteIsaField / Logic.TryteIsaFieldTable）——按内核定义逐步镜像的对账与生成。

镜像的定义（镜像函数取自 gen_tryte729.py 的定义段）：
  fields w              = (w[0:6], w[6:12], w[12:18], w[18:21])        四个字段：三个 tryte 加控制
  join21                = 四个字段按位置拼接
  word_code w           = ((码 t₁, 码 t₂), 码 t₃), 码 c                tryte → Fin 729（vec→fin 6），控制 → Fin 27（vec→fin 3）
  word_split w          = 三个 tryte 各自 split729（首 × 赞），控制字段按 State27 读
  inc_field w i         = 第 i 个字段加 1（tryte 走 ripple 6 丢进位，控制走 ripple 3 丢进位），其余字段不动
  lin21-split           = lin w = lin t₁·3^15 + (lin t₂·3^9 + (lin t₃·3^3 + lin c))
3^21 ≈ 1.05×10^10 个字没法全枚举，对账用结构化样本（3749 个）：全 0 / 全 1 / 全 2、恰一个非零位（42）、
恰两个非零位（840）、字段边界值 {0,1,100,242,364,728}³ × 控制 {0,1,13,26}（864）、2000 个确定性伪随机的字。
  F1 字段往返；F2 字段编码往返；F3 「首 × 赞 + 控制」往返；F4 lin21-split；F5 单字段增量不干扰其余字段、且与算术增量一致
  另外 inc27 在全部 Fin 27 上与「加 1 模 27」一致（穷尽）。
用法：python3 -I engineering/kernel_checks/probe-tryte729/gen_trytefield.py [--write-table <.agda>] [--write-check <检查件>] [--write-neg <neg 目录>]
不带参数只对账并打印检查件、负控制用的实例数值。
"""
import itertools
import os
import re
import sys
import time

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))

# ---------- 取 gen_tryte729.py 的定义段（镜像函数），不重跑它的对账 ----------
_src = open(os.path.join(HERE, "gen_tryte729.py"), encoding="utf-8").read()
exec(compile(_src[:_src.index("# ---------- 对账 ----------")], "gen_tryte729.py<定义段>", "exec"), globals())


# ---------- 本模块定义的镜像 ----------
WIDTH = (15, 9, 3, 0)            # 每个字段右边的位数
MOD = (729, 729, 729, 27)        # 每个字段的模
GET = ("tryte₁", "tryte₂", "tryte₃", "ctrl")
CODE = ("field-code₁", "field-code₂", "field-code₃", "field-codeC")
INC = ("inc₁", "inc₂", "inc₃", "incCtrl")


def fields(w):
    return (tuple(w[0:6]), tuple(w[6:12]), tuple(w[12:18]), tuple(w[18:21]))


def join21(t1, t2, t3, c):
    return t1 + t2 + t3 + c


def word_code(w):
    a, b, c, d = fields(w)
    return ((vec_to_fin(a), vec_to_fin(b), vec_to_fin(c)), vec_to_fin(d))


def flat(k):
    (k1, k2, k3), kc = k
    return (k1, k2, k3, kc)


def code_word(k):
    (k1, k2, k3), kc = k
    return fin_to_vec(6, k1) + fin_to_vec(6, k2) + fin_to_vec(6, k3) + fin_to_vec(3, kc)


def word_split(w):
    a, b, c, d = fields(w)
    return (split729(vec_to_fin(a)), split729(vec_to_fin(b)), split729(vec_to_fin(c))), d


def word_join(s):
    (s1, s2, s3), d = s
    return join21(fin_to_vec(6, join729(*s1)), fin_to_vec(6, join729(*s2)), fin_to_vec(6, join729(*s3)), d)


def inc_tryte(t):
    """incTryte：ripple 6 丢掉进位。"""
    return ripple(t)[1]


def inc_ctrl3(c):
    """incCtrl₃：ripple 3 丢掉进位。"""
    return ripple(c)[1]


def inc27(k):
    return vec_to_fin(inc_ctrl3(fin_to_vec(3, k)))


def inc_field(w, i):
    f = list(fields(w))
    f[i] = inc_tryte(f[i]) if i < 3 else inc_ctrl3(f[i])
    return join21(*f)


def word_lin_flat(kf):
    """lin21-fields 的右边：各字段编码的读数（平铺的四元组）按字段宽度合成。"""
    k1, k2, k3, kc = kf
    return k1 * 3 ** 15 + (k2 * 3 ** 9 + (k3 * 3 ** 3 + kc))


def word_lin(k):
    return word_lin_flat(flat(k))


# ---------- 样本 ----------
def samples():
    W = [tuple([0] * 21), tuple([1] * 21), tuple([2] * 21)]
    for i in range(21):
        for v in (1, 2):
            w = [0] * 21
            w[i] = v
            W.append(tuple(w))
    for i, j in itertools.combinations(range(21), 2):
        for v, u in itertools.product((1, 2), repeat=2):
            w = [0] * 21
            w[i], w[j] = v, u
            W.append(tuple(w))
    for a, b, c in itertools.product((0, 1, 100, 242, 364, 728), repeat=3):
        for d in (0, 1, 13, 26):
            W.append(fin_to_vec(6, a) + fin_to_vec(6, b) + fin_to_vec(6, c) + fin_to_vec(3, d))
    x = 20261217
    for _ in range(2000):
        w = []
        for _ in range(21):
            x = (6364136223846793005 * x + 1442695040888963407) % (1 << 64)
            w.append((x >> 33) % 3)
        W.append(tuple(w))
    assert len(W) == 3749 and all(len(w) == 21 for w in W)
    return W


# ---------- 对账 ----------
c = itertools.count()
for w in samples():
    f = fields(w)
    assert join21(*f) == w and fields(join21(*f)) == f                                   # F1
    k = word_code(w)
    assert code_word(k) == w and word_code(code_word(k)) == k                           # F2
    s = word_split(w)
    assert word_join(s) == w and word_split(word_join(s)) == s                          # F3
    assert lin(w) == lin(f[0]) * 3 ** 15 + (lin(f[1]) * 3 ** 9 + (lin(f[2]) * 3 ** 3 + lin(f[3])))   # F4
    assert lin(w) == word_lin(k)
    for i in range(4):                                                                    # F5
        fi = fields(inc_field(w, i))
        assert all(fi[j] == f[j] for j in range(4) if j != i)
        assert vec_to_fin(fi[i]) == (vec_to_fin(f[i]) + 1) % MOD[i]
        ki = flat(word_code(inc_field(w, i)))
        assert all(ki[j] == flat(k)[j] for j in range(4) if j != i)
        assert ki[i] == (flat(k)[i] + 1) % MOD[i]
        # 没回绕：整字读数多 3^宽度；回绕：那个字段从 模−1 回到 0，整字读数少 (模−1)·3^宽度
        assert word_lin_flat(ki) - word_lin(k) == (-(MOD[i] - 1) * 3 ** WIDTH[i] if ki[i] == 0 else 3 ** WIDTH[i])
    next(c)
for k in range(27):
    assert inc27(k) == (k + 1) % 27
print(f"对账 OK：{len(samples())} 个样本字上 F1–F5 全部成立（{next(c)} 个字）；inc27 在全部 Fin 27 上成立")

# ---------- 检查件与负控制用的实例 ----------
TRI = ("T₀", "T₁", "T₂")
FINI = ("fzero", "fsuc fzero", "fsuc (fsuc fzero)")    # Fin 3 的裸字面量（下标由所在的类型定）
F100, F242, F728 = (0, 1, 0, 2, 0, 1), (0, 2, 2, 2, 2, 2), (2, 2, 2, 2, 2, 2)
C201 = (2, 0, 1)
W0 = F100 + F242 + F728 + C201                            # 字段码 100、242、728，控制 19
W222 = (2,) * 21
assert vec_to_fin(F100) == 100 and vec_to_fin(F242) == 242 and vec_to_fin(F728) == 728 and vec_to_fin(C201) == 19
assert split729(100) == ((0, (1, 0, 2)), (0, 1)) and split729(242) == ((0, (2, 2, 2)), (2, 2))
assert split729(728) == ((2, (2, 2, 2)), (2, 2))
assert inc_tryte(F100) == (0, 1, 0, 2, 0, 2) and inc_tryte(F242) == (1, 0, 0, 0, 0, 0) and inc_tryte(F728) == (0,) * 6
assert inc_ctrl3(C201) == (2, 0, 2) and inc_ctrl3((2, 2, 2)) == (0, 0, 0)
assert inc27(4) == 5
S0 = word_split(W0)


def ivec(v):
    return " ∷ ".join(TRI[x] for x in v) + " ∷ []"


def iv(v):
    """作实参的向量字面量：必须带括号（函数应用比 ∷ 结合紧）。"""
    return "(" + ivec(v) + ")"


def fin(x):
    return FINI[x]


def pair(*xs):
    return "(" + " , ".join(xs) + ")"


def sp_lit(s):
    """State81 × State9 的字面量：((方 , (州 , 部 , 家)) , (表 , 赞))。"""
    (a, (b, cc, d)), (x, y) = s
    return pair(pair(fin(a), pair(fin(b), fin(cc), fin(d))), pair(fin(x), fin(y)))


def st27_lit(v):
    return pair(*[fin(x) for x in v])


def ws_lit(ws):
    (s1, s2, s3), st = ws
    return pair(pair(sp_lit(s1), sp_lit(s2), sp_lit(s3)), st27_lit(st))


def fs_lit(fs):
    return pair(*[iv(f) for f in fs])


def pat21(keep):
    """21 位的模式：keep 里的位置写变量名，其余位写 _。"""
    return " ∷ ".join(keep.get(i, "_") for i in range(21)) + " ∷ []"


def signatures(src):
    """模块源文件里的顶层签名：顶格的「名字 : 类型」（可以一行写几个名字；类型可以续行，续行有缩进，并入同一行）。
    名字与类型在第一个「 : 」处分开（类型里的量词绑定 (t : Tryte₆) 自己也带冒号，不能贪心）。
    where 块里的局部定义有缩进、且前面没有顶层签名挂着，不会进来。"""
    out, cur = [], None
    for line in src.splitlines():
        if line.startswith("--"):
            continue
        if line.startswith(" "):                       # 续行并入上一条签名；where 块里的局部签名不收
            if cur is not None:
                cur[1] += " " + line.strip()
            continue
        m = re.match(r"^(.+?) : (.+)$", line)
        if m and "(" not in m.group(1):
            cur = [m.group(1).split(), m.group(2).rstrip()]
            out.append(cur)
        elif line.strip():
            cur = None
    return [(name, typ) for names, typ in out for name in names]


ROOT = os.path.join(HERE, "..", "..", "..")
FIELD_SRC = os.path.join(ROOT, "src", "Sovereign", "Logic", "TryteIsaField.agda")


# ---------- 生成 TryteIsaFieldTable.agda ----------
def table_text():
    L = ["""{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.TryteIsaFieldTable
-- 【机器生成，勿手改】由 engineering/kernel_checks/probe-tryte729/gen_trytefield.py 生成（2026-12-17）。
-- Logic.TryteIsaField 里与数值有关的定理，每一行 refl 都是内核对一个具体状态的直接计算：
--   ★★ inc27-toℕ        27 个控制字段的数字串：进位链与「加 1 模 27」一致（状态空间穷尽，所以枚举是证明）
--   ★★ inc27-toℕᶠ       推论：对每个 Fin 27 都成立
--   ★★ field-codeᵢ-incⱼ  哪个字段加了 1，只有哪个字段的编码变；变的那一个就是它自己的增量（16 条）
--   ★★ inc-toℕ          各字段的增量与算术增量一致（4 条）
-- 生成前先在 Python 里按同一定义对账（同一脚本）。
module Sovereign.Logic.TryteIsaFieldTable where

open import Data.Nat using (suc; _%_)
open import Data.Fin using (toℕ)
open import Data.Vec using ([]; _∷_)
open import Data.Product using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Logic.Tryte729Split
  using (Tryte₆; vec→fin; fin→vec; fin→vec-vec→fin; vec→fin-fin→vec; trite→fin; inc729; incTryte)
open import Sovereign.Logic.Tryte729Table using (inc729-toℕᶠ; incTryte-inc729)
open import Sovereign.Logic.TryteIsaField

-- ★★ 控制字段的进位链与「加 1 模 27」一致（27 个数字串全枚举）
inc27-toℕ : ∀ c → toℕ (inc27 (vec→fin 3 c)) ≡ suc (toℕ (vec→fin 3 c)) % 27

"""]
    for cc in itertools.product(range(3), repeat=3):
        L.append(f"inc27-toℕ ({ivec(cc)}) = refl\n")
    L.append("""
-- ★★ 推论：对每个 Fin 27 都成立（任何一个 k 都是某个数字串的编码）
inc27-toℕᶠ : ∀ k → toℕ (inc27 k) ≡ suc (toℕ k) % 27
inc27-toℕᶠ k =
  trans (trans (sym (cong toℕ (cong inc27 (vec→fin-fin→vec 3 k))))
               (inc27-toℕ (fin→vec 3 k)))
        (cong (λ z → suc (toℕ z) % 27) (vec→fin-fin→vec 3 k))

-- inc27 作用在「某个数字串的编码」上，就是那个数字串自己加 1
inc27-vec : ∀ c → inc27 (vec→fin 3 c) ≡ vec→fin 3 (incCtrl₃ c)
inc27-vec c = cong (λ z → vec→fin 3 (incCtrl₃ z)) (fin→vec-vec→fin 3 c)

""")
    # WordFields 是右结合的四元组 a , (b , (c , d))：第 j 个分量是对 z 的 j 层 proj
    pick = ("proj₁ z", "proj₁ (proj₂ z)", "proj₁ (proj₂ (proj₂ z))", "proj₂ (proj₂ (proj₂ z))")
    for i in range(4):
        L.append(f"\n-- ★★ {INC[i]}：第 {i + 1} 个字段加 1——只有它自己的编码变，变的正是它自己的增量\n")
        for j in range(4):
            name = f"{CODE[j]}-{INC[i]}"
            proj = pick[j]
            step = (f"cong (λ z → trite→fin ({proj})) (fields-{INC[i]} w)" if j < 3 else
                    f"cong (λ z → vec→fin 3 ({proj})) (fields-{INC[i]} w)")
            if j == i:
                tail = f"incTryte-inc729 ({GET[i]} w)" if i < 3 else "sym (inc27-vec (ctrl w))"
                typ = f"∀ w → {CODE[j]} ({INC[i]} w) ≡ {'inc729' if i < 3 else 'inc27'} ({CODE[j]} w)"
                L.append(f"{name} : {typ}\n{name} w =\n  trans ({step})\n    ({tail})\n\n")
            else:
                L.append(f"{name} : ∀ w → {CODE[j]} ({INC[i]} w) ≡ {CODE[j]} w\n{name} w = {step}\n\n")
    L.append("""
-- ★★ 各字段的增量与算术增量一致
inc₁-toℕ : ∀ w → toℕ (field-code₁ (inc₁ w)) ≡ suc (toℕ (field-code₁ w)) % 729
inc₁-toℕ w = trans (cong toℕ (field-code₁-inc₁ w)) (inc729-toℕᶠ (field-code₁ w))

inc₂-toℕ : ∀ w → toℕ (field-code₂ (inc₂ w)) ≡ suc (toℕ (field-code₂ w)) % 729
inc₂-toℕ w = trans (cong toℕ (field-code₂-inc₂ w)) (inc729-toℕᶠ (field-code₂ w))

inc₃-toℕ : ∀ w → toℕ (field-code₃ (inc₃ w)) ≡ suc (toℕ (field-code₃ w)) % 729
inc₃-toℕ w = trans (cong toℕ (field-code₃-inc₃ w)) (inc729-toℕᶠ (field-code₃ w))

incCtrl-toℕ : ∀ w → toℕ (field-codeC (incCtrl w)) ≡ suc (toℕ (field-codeC w)) % 27
incCtrl-toℕ w = trans (cong toℕ (field-codeC-incCtrl w)) (inc27-toℕᶠ (field-codeC w))
""")
    return "".join(L)


# ---------- 生成 CheckTryteIsaField.agda ----------
CHECK_HEAD = """{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTryteIsaField —— Logic.TryteIsaField / Logic.TryteIsaFieldTable 的独立检查件
--
-- 【机器生成，勿手改】由 engineering/kernel_checks/probe-tryte729/gen_trytefield.py 生成（--write-check）。
-- §1 把两个模块的每一条顶层签名重述一遍（chk-名字：类型逐字取自模块源文件）——名字存在，且类型与模块里的一致；
-- §2 是内核直接归约的实例，数值由同一脚本的 Python 镜像算出（不是手打）：字段码 100、242、728、控制 19 的一个字。
-- 3^21 个字没法全枚举：Python 对账用结构化样本，全称结论在模块里证完，这里不重证。
-- lin21-split / lin21-fields / word→fin 只引用不取值：实测用 vec→fin 取一个 14 位全 2 串的编码就要 3.3 GB（模块头 §6 之前那段），
-- 21 位取不动；能取值的是各字段的编码（实例都落在字段上）。
-- 负控制在 probe-tryte729/neg/（neg_control.sh）。本文件只做检查，不新增 postulate / hole / REWRITE 规则。
module CheckTryteIsaField where

open import Data.Nat using (suc; _+_; _*_; _^_; _%_)
open import Data.Fin using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_,_)
open import Data.Vec using ([]; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (T₀; T₁; T₂)
open import Sovereign.Logic.Tryte729Split
  using (Tryte₆; vec→fin; trite→fin; fin→trite; lin; split729; join729; inc729; incTryte)
open import Sovereign.Logic.TryteIsaField
open import Sovereign.Logic.TryteIsaFieldTable
"""


def inst_text():
    L = []

    def add(name, typ, body):
        L.append(f"{name} : {typ}\n{name} = {body}\n\n")

    F0 = fields(W0)
    K0 = flat(word_code(W0))
    L.append("\n-- ===== §0 两个字：w0 的字段码是 100、242、728，控制是 19；w222 全 2 =====\n")
    L.append(f"w0 : Word₂₁\nw0 = {ivec(W0)}\n\n")
    L.append(f"w222 : Word₂₁\nw222 = {ivec(W222)}\n\n")
    L.append("k0 : FieldCodes\nk0 = "
             + pair(pair("trite→fin " + iv(F100), "trite→fin " + iv(F242), "trite→fin " + iv(F728)),
                    "vec→fin 3 " + iv(C201)) + "\n\n")
    L.append(f"s0 : WordSplit\ns0 = {ws_lit(S0)}\n\n")

    L.append("-- ===== §2a 字与它的四个字段 =====\n")
    for i in range(4):
        add(f"inst-{GET[i]}-w0", f"{GET[i]} w0 ≡ {iv(F0[i])}", "refl")
    add("inst-fields-w0", f"fields w0 ≡ {fs_lit(F0)}", "refl")
    add("inst-join21-w0", "join21 (fields w0) ≡ w0", "refl")
    add("inst-tryte₂-join21", f"tryte₂ (join21 (fields w0)) ≡ {iv(F0[1])}", "refl")

    L.append("-- ===== §2b 字段的编码 =====\n")
    for nm, i in (("₁", 0), ("₂", 1), ("₃", 2), ("C", 3)):
        add(f"inst-toℕ-field-code{nm}", f"toℕ ({CODE[i]} w0) ≡ {K0[i]}", "refl")
    add("inst-code→word-w0", "code→word (word→code w0) ≡ w0", "refl")
    add("inst-word→code-k0", "word→code (code→word k0) ≡ k0", "refl")

    L.append("-- ===== §2c 三个「首 × 赞」+ 控制 =====\n")
    add("inst-word-split-w0", f"word-split w0 ≡ {ws_lit(S0)}", "refl")
    add("inst-word-join-w0", "word-join (word-split w0) ≡ w0", "refl")
    add("inst-word-split-join", "word-split (word-join s0) ≡ s0", "refl")

    L.append("-- ===== §2d 单个字段加 1：变的只是自己那个字段 =====\n")
    for i in range(4):
        add(f"inst-{INC[i]}-w0", f"{INC[i]} w0 ≡ {iv(inc_field(W0, i))}", "refl")
        add(f"inst-toℕ-{CODE[i]}-{INC[i]}", f"toℕ ({CODE[i]} ({INC[i]} w0)) ≡ {(K0[i] + 1) % MOD[i]}", "refl")
    add("inst-inc₁-keeps-tryte₂", "tryte₂ (inc₁ w0) ≡ tryte₂ w0", "refl")
    add("inst-incCtrl-keeps-tryte₁", "tryte₁ (incCtrl w0) ≡ tryte₁ w0", "refl")
    add("inst-incCtrl-wrap", "ctrl (incCtrl w222) ≡ (T₀ ∷ T₀ ∷ T₀ ∷ [])", "refl")
    add("inst-inc27-wrap", "toℕ (inc27 (vec→fin 3 (T₂ ∷ T₂ ∷ T₂ ∷ []))) ≡ 0", "refl")
    add("inst-inc27-mid", "toℕ (inc27 (vec→fin 3 (T₀ ∷ T₁ ∷ T₁ ∷ []))) ≡ 5", "refl")
    return "".join(L)


BARE = (("++", "_++_"), ("∷", "_∷_"), ("×", "_×_"), ("≡", "_≡_"), ("+", "_+_"), ("*", "_*_"), ("^", "_^_"), ("%", "_%_"))
WORDS = {"∀", "→", "Set", "refl", "where", "λ", "module", "open", "import", "using", "renaming", "to", "in"}
BINDER = re.compile(r"^[A-Za-z]{1,2}[₀-₉0-9]*$")     # 量词 / λ 绑定的短变量（可带下标）


def scope_missing(text, exported):
    """静态名字检查（作用域错误在导入了 3 GB 的闭包之后才报，每错一次白等近一分钟）：
    import 段之后出现的每个名字，要么是本文件自己定义的，要么在 using / renaming 清单里，
    要么是不带 using 打开的那个模块的顶层签名里。裸写的中缀运算符（++、∷、×、+、*、^、%）折回带下划线的名字。"""
    body = text[text.index("\n\n", text.index("open import ")) + 2:]
    have = set()
    for m in re.finditer(r"^open import (\S+)(?:\s+using \(([^)]*)\))?(?:\s+renaming \(([^)]*)\))?", text, re.M):
        have |= {x.strip() for x in (m.group(2) or "").split(";") if x.strip()}
        have |= {x.strip().split()[-1] for x in (m.group(3) or "").split(";") if x.strip()}
        if not m.group(2):
            have |= exported[m.group(1)]
    defined = set(re.findall(r"^(\S+) : ", body, re.M))
    code = "\n".join(ln for ln in body.splitlines() if not ln.lstrip().startswith("--"))
    ops = set(re.findall(r"_[^\w\s]+_", code))              # 带下划线写法的运算符：_++_、_%_ …
    code = re.sub(r"_[^\w\s]+_", " ", code)                  # 先摘掉，免得裸符号的替换把它们拆坏
    for bare, name in BARE:
        code = code.replace(bare, f" {name} ")
    used = set(re.findall(r"[\w′→]+(?:[-→][\w′→]+)*", code)) | ops
    return sorted(t for t in used - have - defined - WORDS
                  if not t.isdigit() and not BINDER.match(t) and t != "_")


def check_text():
    sf = signatures(open(FIELD_SRC, encoding="utf-8").read())
    st = signatures(table_text())
    out = [CHECK_HEAD, f"\n-- ===== §1a Logic.TryteIsaField：{len(sf)} 条顶层签名 =====\n\n"]
    out += [f"chk-{name} : {typ}\nchk-{name} = {name}\n\n" for name, typ in sf]
    out.append(f"\n-- ===== §1b Logic.TryteIsaFieldTable：{len(st)} 条顶层签名 =====\n\n")
    out += [f"chk-{name} : {typ}\nchk-{name} = {name}\n\n" for name, typ in st]
    out.append(inst_text())
    text = "".join(out)
    miss = scope_missing(text, {"Sovereign.Logic.TryteIsaField": {n for n, _ in sf},
                                "Sovereign.Logic.TryteIsaFieldTable": {n for n, _ in st}})
    assert not miss, ("检查件里有名字不在作用域里", miss)
    return text, len(sf), len(st)


# ---------- 负控制 ----------
# 每份控制件断言一个错误的陈述，内核必须以恰好一个 [UnequalTerms] 拒绝；错误值先在这里核对「≠ 真值」。
NEG_HEAD = """{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module @MOD@ where

@IMPORTS@
"""

NEGS = []

PROP = "open import Relation.Binary.PropositionalEquality using (_≡_; refl)\n"     # 每份控制件都要（≡ 与 refl）
VEC = "open import Data.Vec using ([]; _∷_)\n"
TRIT = "open import Sovereign.Base.Trit using (T₀; T₁; T₂)\n"
FIELD = "open import Sovereign.Logic.TryteIsaField\n"


def neg(mod, imports, comment, defs, name, lhs, rhs, mirror_lhs, mirror_rhs):
    assert mirror_lhs != mirror_rhs, (mod, "控制件的陈述在镜像里为真", mirror_lhs, mirror_rhs)
    NEGS.append((mod, NEG_HEAD.replace("@MOD@", mod).replace("@IMPORTS@", PROP + imports)
                 + "".join(f"-- {line}\n" for line in comment) + defs
                 + f"{name} : {lhs} ≡ {rhs}\n{name} = refl\n"))


W0_DEF = f"w0 : Word₂₁\nw0 = {ivec(W0)}\n\n"

shifted = W0[5:11]
assert shifted != W0[6:12]
neg("NegFieldWrongBoundary", VEC + TRIT + "open import Sovereign.Logic.Tryte729Split using (Tryte₆)\n" + FIELD,
    ["错误的断言：第 2 个字段从第 5 位开始读（边界左移一位），读出来与 tryte₂ 一样。",
     "Logic.TryteIsaField.tryte₂：第 2 个字段是第 6–11 位。内核必须报否，恰好一个 [UnequalTerms]。"],
    f"tryte₂′ : Word₂₁ → Tryte₆\ntryte₂′ ({pat21({5: 'g', 6: 'h', 7: 'i', 8: 'j', 9: 'k', 10: 'l'})}) = g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ []\n\n"
    + W0_DEF,
    "wrong-boundary", "tryte₂′ w0", "tryte₂ w0", shifted, W0[6:12])

assert vec_to_fin(F100) != 101
neg("NegFieldWrongCode", VEC + TRIT + "open import Sovereign.Logic.Tryte729Split using (trite→fin)\n" + FIELD,
    ["错误的断言：字 w0 第 1 个字段的编码是 101（真值是 100：数字串 010201）。",
     "Logic.TryteIsaField.field-code₁：字段的编码就是它的数字串的 Fin 729 编码。内核必须报否，恰好一个 [UnequalTerms]。"],
    W0_DEF, "wrong-code", "field-code₁ w0", f"trite→fin {iv((0, 1, 0, 2, 1, 1))}",
    vec_to_fin(F100), 101)

assert W0[0:3] != W0[18:21]
neg("NegFieldCtrlNotLast",
    "open import Data.Vec using (Vec; []; _∷_)\nopen import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)\n" + FIELD,
    ["错误的断言：控制字段是字的头 3 位（而不是末 3 位），读出来与 ctrl 一样。",
     "Logic.TryteIsaField.ctrl：控制字段是第 18–20 位。内核必须报否，恰好一个 [UnequalTerms]。"],
    f"ctrl′ : Word₂₁ → Vec Trit 3\nctrl′ ({pat21({0: 'a', 1: 'b', 2: 'c'})}) = a ∷ b ∷ c ∷ []\n\n" + W0_DEF,
    "wrong-ctrl", "ctrl′ w0", "ctrl w0", W0[0:3], W0[18:21])

assert fields(inc_field(W0, 0))[1] != inc_tryte(F242)
neg("NegFieldIncSpills", VEC + TRIT + "open import Sovereign.Logic.Tryte729Split using (incTryte)\n" + FIELD,
    ["错误的断言：给第 1 个字段加 1，第 2 个字段也跟着加了 1（进位越过了字段边界）。",
     "Logic.TryteIsaField.fields-inc₁：只有第 1 个字段变。内核必须报否，恰好一个 [UnequalTerms]。"],
    W0_DEF, "wrong-spill", "tryte₂ (inc₁ w0)", f"incTryte {iv(F242)}",
    fields(inc_field(W0, 0))[1], inc_tryte(F242))

assert vec_to_fin(inc_ctrl3((2, 2, 2))) != 27
neg("NegFieldCtrlIncNoWrap",
    "open import Data.Fin using (toℕ)\n" + VEC + TRIT
    + "open import Sovereign.Logic.Tryte729Split using (vec→fin)\nopen import Sovereign.Logic.TryteIsaField using (incCtrl₃)\n",
    ["错误的断言：控制字段 (2,2,2) 加 1 得到 27（不回绕）。控制字段只有 3 位，满 27 归零。",
     "Logic.TryteIsaFieldTable.inc27-toℕ：增量与「加 1 模 27」一致。内核必须报否，恰好一个 [UnequalTerms]。"],
    "", "no-wrap", "toℕ (vec→fin 3 (incCtrl₃ (T₂ ∷ T₂ ∷ T₂ ∷ [])))", "27",
    vec_to_fin(inc_ctrl3((2, 2, 2))), 27)

s2 = S0[0][1]                                      # 第 2 个字段的「首 × 赞」：((0, (2, 2, 2)), (2, 2))
s2_bad = (s2[0], (2, 1))                           # 赞改成 (2, 1)
tampered = ((S0[0][0], s2_bad, S0[0][2]), S0[1])
assert tampered != S0 and s2[1] == (2, 2)
neg("NegFieldWordSplitTampered",
    "open import Data.Fin renaming (zero to fzero; suc to fsuc)\nopen import Data.Product using (_,_)\n" + VEC + TRIT + FIELD,
    ["错误的断言：字 w0 的第 2 个字段（码 242）拆出的「赞」是 (2,1)（真值是 (2,2)：242 = 26·9 + 8）。",
     "Logic.TryteIsaField.word-split：每个 tryte 字段各自按 4+2 拆分（Logic.Tryte729Split.split729）。内核必须报否，恰好一个 [UnequalTerms]。"],
    W0_DEF, "wrong-split", "word-split w0", ws_lit(tampered), S0, tampered)

print(f"实例：w0 = {W0}（字段码 100、242、728，控制 19）；word-split w0 = {S0}")
if "--write-table" in sys.argv:
    out = sys.argv[sys.argv.index("--write-table") + 1]
    t = table_text()
    open(out, "w", encoding="utf-8").write(t)
    print(f"已生成 {out}：{t.count(chr(10))} 行，{len(signatures(t))} 条顶层签名")
if "--write-check" in sys.argv:
    out = sys.argv[sys.argv.index("--write-check") + 1]
    ct, nf, nt = check_text()
    open(out, "w", encoding="utf-8").write(ct)
    print(f"已生成 {out}：{ct.count(chr(10))} 行，{len(ct)} 字符；引用 {nf} + {nt} 条顶层签名，"
          f"{ct.count(' = refl')} 个归约实例")
if "--write-neg" in sys.argv:
    out = sys.argv[sys.argv.index("--write-neg") + 1]
    for mod, txt in NEGS:
        open(os.path.join(out, mod + ".agda"), "w", encoding="utf-8").write(txt)
    print(f"已生成 {len(NEGS)} 份负控制到 {out}/NegField*.agda（每份的错误陈述在镜像里都核对过为假）")
print(f"ALL_OK  用时 {time.time() - T0:.1f} 秒")
