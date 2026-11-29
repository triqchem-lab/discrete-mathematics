#!/usr/bin/env python3
# 记忆同步（M38 / M39 完成: F-T6c / F-T6d 进内核; 新坑）。DRY=1 只检查锚点。COMMIT 环境变量给提交哈希（可空）。
import os

DRY = os.environ.get('DRY') == '1'
COMMIT = os.environ.get('COMMIT', '')
MEM = '/Users/zesheng/.zcode/cli/memories/projects/discrete-mathematics-5a211bdbb803d7ed/memory'


def rw(name, pairs, append=None):
    path = os.path.join(MEM, name)
    s = open(path, encoding='utf-8').read()
    if DRY:
        for old, new in pairs:
            c = s.count(old)
            print(('OK   ' if c == 1 else 'FAIL ') + '%s ×%d: %s' % (name, c, old[:40]))
        if append:
            print(('OK   ' if append[0] not in s else 'FAIL ') + '%s append-marker present=%s' % (name, append[0] in s))
        return
    n0 = len(s.encode('utf-8'))
    for old, new in pairs:
        assert s.count(old) == 1, (name, old[:50], s.count(old))
        s = s.replace(old, new)
    if append:
        marker, txt = append
        assert marker not in s, (name, '已追加过')
        s = s.rstrip('\n') + '\n\n' + txt + '\n'
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(s)
    print('%s: %d → %d 字节' % (name, n0, len(s.encode('utf-8'))))


WHERE = ('本地提交%s未推送; PROVEN §二十八' % ((' `' + COMMIT + '`') if COMMIT else ''))

PROGRESS = (
    "**F-T6c ✅ = M38 `Matrix3SubspaceGF3.agda`（453 行）与 F-T6d ✅ = M39 `Matrix3SliceRankGF3.agda`（478 行）, 2026-11-28, "
    + WHERE + "**: M38 ★ `sub-le`（单射线性参数化 par B 的每个非零取值至少 n+1 个秩一项 ⟹ 切片族至少 (u+1)+n 项, 鸽笼与 M36/M37 同构）、"
    "★★ `cap-sub`（`#{P-项} + (u+1+n) ≤ r`, P-项的首因子落在与 par B 的像正交的 W 里; rank-drops + par-orth）、`cap₃`、`full-le11′`（= M37 的 11）; "
    "M39 ★★ `SL-sum-rank`（`SliceSum A m → 3·rk (rankF A) ≤ m`）、★★ `SL-det≥9`（可逆矩阵切片至少 9 项）、★ `rows-le`、★ `SL-rows`、"
    "★ `row-wit`（与 M33 rankF 同形的三步搜索, 靠 rk ≤ n 连接）、`row-dep→sum₂`（行相关 ⟹ 两片; 库里没有伴随矩阵恒等式）、"
    "`rk-ᵀ` / `det-ᵀ` / `xminor-ᵀ`。**合起来的具体实例**（检查件 `chk-traceless-9`）: 任何 r 项分解里首因子迹为零的项数 N 满足 N + 9 ≤ r"
    "（M36 是「落在直线里的项 + 10」; 这里是「落在超平面里的项 + 9」, 限制到 span{I₃}）; Laderman 上 N = 12（我原先猜 14, 算出来不是）, 21 ≤ 23。"
    "检查件 `~/work/checks/CheckMatrix3Subspace.agda` / `CheckMatrix3SliceRank.agda` exit=0（E₀₀ 的 3 项切片分解取等 3 ≤ 3; E₀₀ 的 2 项、I₃ 的 8 项 ⟹ ⊥）; "
    "oracle `engineering/oracle_matrix_subspace_gf3.py` ALL_PASS（见证搜索全枚举 n = rk(A)、嵌入切片后 3n 行无关且 = rank(切片); 负对照「取 A 的行」2600 个矩阵失败）"
    "+ 测试 8 项。**都不改进内核下界数字**（仍 11）。**关键事实: 切片的行 (a, b) 对应 Aᵀ 的行 = A 的列**——我在 Agda 和 oracle 里同一天各读错一次"
    "（Agda 被类型检查纠正: `A j (σₜ)` 对不上 `A (σₜ) j`; oracle 报 8450 个「不独立」）。"
    "**下一步候选（等用户定, 都不改进数字）**: M40 具体子空间实例（span{I, N, N²} 全可逆 ⟹ 含它的超平面/平面上 N + 11 ≤ r [未验证·路线推测]）或 F-T7s 试验田。"
)

PIT = (
    "- **（M38 / M39, 2026-11-28: 一般子空间容量 + 切片秩）**: ① `TritSolver` 只证整系数环恒等式、**不知道 3 = 0**（TritStdlibRing 头注写着）——"
    "要化简 3·x = 0 的消元恒等式过不了 `refl`; 改写成只用交换律的 `d₀·Δ − E₁·y + E₂·b = 0`, 再用小引理 `⊕-absorb`（z ≡ T₀ ⟹ g ≡ g ⊕ z）把为零的项补进去。"
    "② 求解器的目标式要与陈述**逐字同序**（乘积因子的次序也不能换: `det-ᵀ` 里 `(c e g)` 写成 `(g e c)` 就 unify 不上）; "
    "字面量写 `conₜ T₀`; `:- (X :+ Y)) :+ Z` 这种括号错位总数不变, 分块自检抓不到——长链一律用生成器的 T/S/C 构造并对每个 step 单独 assert 平衡。"
    "③ `with` 不能作用于**父子句模式绑定的变量**（where 块里看不见的 `i₀`: WithOnFreeVariable）——拆成以它为模式变量的顶层函数; "
    "顶层函数的 `with` 子句顶格写, where 里的要缩进, 否则 MissingWithClauses / ParseError; `with` 之后子句体里要写**具体模式**（`ℓ₂ c fzero k fzero`）, 原来的抽象变量不出现在目标里。"
    "④ 类型级定义里的绑定子一律标类型（`∀ (c : Fin k → Trit)`）, 否则 UnsolvedMetaVariables 且报错位置有误导性; 显式变量进不了定义体时要写成模式 `{r}`。"
    "⑤ `combine-surjective` / `remQuot` 的隐式维数要从 `Fin (3 * n)` 解出来时解不出（先归约成 n + (n + (n + 0))）, 显式给 `{3}`。"
    "⑥ 方向与签名: `sumFin-zero'` 的第一个显式参数是函数本身（`sumFin-zero' _ h`）; `⊗-zero-cancel a x` 得出第二个因子为零; "
    "`sumFin-scale k u : Σ (k ⊗ u) ≡ k ⊗ Σ u`（不要 sym）; `sumFin-scale₃ k u c : Σ (k ⊗ (u ⊗ c)) ≡ k ⊗ Σ (u ⊗ c)`; "
    "`sumFin-swap₃ m r g c : Σᵢ (Σ_q g q i) ⊗ c i ≡ Σ_q Σᵢ (g q i ⊗ c i)`（公因子在右且只依赖外层指标）; "
    "`⊗-assoc a b c : (a ⊗ b) ⊗ c ≡ a ⊗ (b ⊗ c)`; `⊕T₂ x : x ⊕ T₂ ⊗ x ≡ T₀`; `⊖-zero→≡ X Y : (X ⊕ negate Y) ≡ T₀ → X ≡ Y`（配 `neg≡T₂⊗`, 不要 sym）; "
    "`*-monoˡ-≤ k le` 在这版 stdlib 给 `m * k ≤ n * k`, 要 `k * m ≤ k * n` 用 `*-monoʳ-≤`; `<⇒≱` 的隐式名是 `x y`, `2 < 3` 就是 `≤-refl`; "
    "`inSpan g a` 的 g 是 `Fin m → X → Trit`（基的**读数**, 如 `λ s → at₃ (w s)`）, 不是基本身; `RankLE` 的第一个类型参数是系数向量的函数类型。"
    "⑦ `Trit` 的 ⊕⊗ 无 fixity: 三项链与混合链都要括号; `_ , _` 不 import 就解析不了 `(a , b)` 模式。"
    "⑧ 数值先算再写: Laderman 里迹为零的首因子我猜 14, 实测 12; oracle 自己也会错（行 (a, b) 的序号写成 3b + a）——「甲」的前提数不为零且有负对照, 才看得出错在哪一边。"
)

rw('matrix-rank-proof-line-c.md', [], append=('F-T6c ✅ = M38', PROGRESS))
rw('agda-29-nightly-cubical-pitfalls.md', [], append=('（M38 / M39, 2026-11-28: 一般子空间容量 + 切片秩）', PIT))
rw('MEMORY.md', [
    ("**F-T7 前置分析已做**: ",
     "**F-T6c ✅ M38 / F-T6d ✅ M39（2026-11-28, 未推送; PROVEN §二十八）**: ★ sub-le / ★★ cap-sub（#{P-项} + (u+1+n) ≤ r）/ ★★ SL-sum-rank（切片至少 3·rk 项）/ SL-det≥9; "
     "具体实例「迹为零的首因子 N + 9 ≤ r」, Laderman 上 N = 12; **切片的行对应 A 的列**（我在 Agda 与 oracle 里各读错一次）; 都不改进数字; 余 M40（F27 实例）或 F-T7s。"
     "**F-T7 前置分析已做**: "),
    ("教训: 枚举完备性论证要查单调方向 / 子进程管道分批 / 测试失败先怀疑测试 / 配置行从权威来源取别手打 / 手算的数值结论先过程序再进对话（曾把 L=12 类型误称正则幂零束, 外部贴文照搬了）; 查码表用 WebFetch 直接取 codetables.de BKLC",
     "教训: 枚举完备性论证要查单调方向 / 子进程管道分批 / 测试失败先怀疑测试 / 配置行从权威来源取别手打 / 手算的数值结论先过程序再进对话（曾把 L=12 类型误称正则幂零束, 外部贴文照搬了）; 查码表用 WebFetch 直接取 codetables.de BKLC; **M38/M39**: TritSolver 不知 3 = 0（消元恒等式只用交换律 + ⊕-absorb）/ 求解器目标式与陈述逐字同序 / with 不能作用于父子句模式变量（拆顶层函数, 子句顶格）/ 类型级定义的绑定子一律标类型 / combine-surjective·remQuot 隐式维数显式给 {3} / sumFin-zero′ 第一个参数是函数 / Laderman 迹为零首因子实测 12（我猜 14）"),
])
