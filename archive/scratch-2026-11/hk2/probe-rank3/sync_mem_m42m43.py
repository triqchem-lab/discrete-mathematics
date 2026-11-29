#!/usr/bin/env python3
# 记忆同步（M42 / M43 完成: forced product 通用骨架 + 轨道 20; 新坑）。DRY=1 只检查锚点。COMMIT 环境变量给提交哈希（可空）。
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


WHERE = ('本地提交%s未推送; PROVEN §三十一' % ((' `' + COMMIT + '`') if COMMIT else ''))

PROGRESS = (
    "**M42 / M43 ✅（2026-11-29, " + WHERE + "）**: 用户要求「接着做轨道 20（验证骨架能否复用）」。"
    "**M42 `TensorRankForcedGenGF3.agda`（188 行, 通用骨架）**: `arith₃ : suc d ≤ r ∸ 3 → suc d + 3 ≤ r` / ★ `span-bound`（SpanGen 的坐标嵌入接上 lin-dim）/ "
    "`G¹ G² R¹ R² Res`（余项的通用定义, 按切片读法 f g ζ 参数化）/ ★ `module Normalize3`（normalize: 三个单积切片 ⟹ 余项 r ∸ 3 项; 见证值任意 t ≠ 0）。"
    "**M43 `TensorRankForced3bGF3.agda`（294 行）**: ★★ `V₂₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ r → 12 ≤ r`——证书另一条 forced 条目轨道 20"
    "（余维 6, V₂₀ = span{E₁₂ + 2·E₂₀, E₂₁, E₂₂} = 第 0 行为 0 的矩阵; 26 个非零元全部奇异 8 个秩 1 + 18 个秩 2; 初等机制只到 5 / 6）。"
    "切片轴已在第三位: z = (1,k) 三个单积切片, z = (2,k) 秩 3, z = (0,k) 零; 余项闭式 [b=k]·m(a,x) − [a=2][x=0]·E（13 原子环恒等式）; "
    "**与轨道 5 结构同构、只是三行**: 未知量只进入 x = 0 那一行, 靠 x = 2 行上的修正项 ΣE 消掉（M41 的 6 个也不是「干净」切片, 同样的消法）, 得 9 个独立的 y-切片（★★ res-bound₂₀）; 单靠干净切片在这里只得 1。我先把散文写成「轨道 5 靠干净切片、这里才需要修正项」, 回看 M41 的 row₀ / Wemb 后改正。"
    "检查件 `~/work/checks/CheckTensorRankForced3b.agda` exit=0（Laderman 限制到 V₂₀: 12 ≤ 23; 11 项 ⟹ ⊥; 初等 LowerBound 5 无异议; "
    "⑤ **同一个 Normalize3 接受轨道 5 的读法, 结论与 M41 的 normalize₅ 逐字相同**）; oracle 己 ALL_PASS（2 秒; 3⁹ 个 E 的 y-展平秩全 9; 框架式枚举 19683 组最小界 12; 负对照 225 / 450）; 测试加到 15 项。"
    "**复用读数（实测行数）**: M41 里通用性的约 135 行（规范化 101 + 计数拼接 23 + 算术 11）在 M43 里是约 16 行接线; "
    "实例自己的约 190 行（数据 52 + 显式形状 18 + 张成嵌入 120）——张成嵌入没有复用, 取决于余项显式形状 [把它做成通用件: 未验证·路线推测]。"
    "M41 仍是内联版本（没回改）。**forced 2 条至此全部进内核; 不改进全空间内核下界（仍 11）**。"
)

OLD_NEXT = ("M40、M41（F-T7s）均已完成（见下）。**下一步候选（等用户定）**: F-T8 证书内核化是否启动——"
            "成本读数 [未验证·路线推测]: forced 2 条（已做 1）、flatten 15 条（形状 = M39 的 SL-sum-rank 一类）已有原型, backtracking 339 条、degenerate 380 条的 Agda 形状还没有原型。")
NEW_NEXT = ("M40、M41、M42 / M43（F-T7s 及其续: 轨道 5 与 20）均已完成（见下）。**下一步候选（等用户定）**: F-T8 证书内核化是否启动——"
            "forced 2 条已全部进内核; flatten 15 条有原型形状（M39 的 SL-sum-rank 一类）[未验证·路线推测]; backtracking 339 条、degenerate 380 条的 Agda 形状还没有原型。")
OLD_UNDONE = "证书的另一条 forced 条目（轨道 20, 余维 6, 界 12）未做; 骨架能否复用未验证。"
NEW_UNDONE = "证书的另一条 forced 条目（轨道 20）已于同日完成, 骨架抽成了 M42（见下 M42 / M43）。"

PIT = (
    "- **（M42 / M43, 2026-11-29: forced product 通用骨架 + 轨道 20）**: ① **`TritSolver.solve n (λ … → lhs := rhs) refl args` 的 lhs / rhs 必须与目标两侧定义等价**"
    "（结论类型是 `⟦lhs⟧ ≡ ⟦rhs⟧`, 环求解器只管归一形相等）: 结合顺序不能改（`sum₃ f = f 0 ⊕ (f 1 ⊕ f 2)` 是右嵌）、`c₀ ⊗ (x ⊕ y)` 不能分配、"
    "`(T₂ ⊗ T₁) ⊗ e` 不能写成 `T₂ ⊗ (T₁ ⊗ e)`。生成器里两道自检很值: 每个求解器调用左右式先当**整系数多项式**代随机整数对账（带负对照; 抓到 3 处真错: 外层该乘写成了加、E 没展开、右式漏因子）"
    "+ 「Trit 层语句与 cong 的 λ 体里不许出现环层算符 `:*` `:+` `conₜ`」（抓到 4 处）。"
    "② 多项式恒等式在**原子**上判断: 会归约的闭项（`f₂₀ (δc fzero)` = 1, `row₂₀ (δc x) a` 在 x = 0/1/2 处的值）必须直接写成归约形或 `conₜ`, 不能当原子传进去。"
    "③ `δc a 2` 与 `δc 2 a` 是不同的原子（只命题相等, δc-sym）: 语句里 δ 的参数顺序必须与定义一致; `sumFin-δ f i` 的形式是 `Σ_j δc i j ⊗ f j`（固定指标在前）——"
    "对 k 求和、b 固定时形式本来就是 `δc b k`, 不需要 δc-sym（我多绕了一步, 编译器报 `b 与 k 不等` 才发现）。"
    "④ Trit 的 `_⊗_` 先在第二变元上分裂（子句顺序 `_ ⊗ T₀` 在 `T₁ ⊗ x` 之前）: **`T₁ ⊗ x = x` 对卡住的 x 不归约**（`refl` 被拒, 走求解器）; `_⊕_` 没有 `x ⊕ T₀ = x`。"
    "⑤ **主定理的 `with` 抽象跑不完**: `V₂₀-bound r ρ with normalize₂₀ r ρ`（normalize₂₀ = 模块应用 `N₃.normalize r ρ`）类型检查 25 分钟不结束; 显式投影 `arith₃ 8 r (res-bound₂₀ … (proj₂ n))` 3 秒。"
    "M41 的 `with normalize₅ r ρ`（内联定义）没这个问题, 原因未查明 [未验证]。**二分定位法**: 把文件截成几段做探针（/tmp/hk2/chk 下按模块路径放, 带检查件那行 OPTIONS —— 否则报的是 InfectiveImport）, 分别计时: 截到 Wemb 3 秒、截到 res-bound₂₀ 3 秒、加最后一行 7 分钟不止。"
    "⑥ 布局: 求解器调用第一行括号闭合完整之后, 下一行的 `refl …` 被当成新声明（报 `solve 3 (λ …)` 的类型是 Eqʰ）——调用写在一行。"
    "⑦ `Normalize3` 的切片读法把 y 当一个参数（`∀ b c y → …`）: 实例要写成 `slice₂₀ k c (a , b)`, M41 的 `slice₅` 得包一层。"
    "⑧ `rank-pull` 只沿第一变元拉回: 限制 z 轴要先 rank-rot + rank-swap 把 z 换到首位。"
    "⑨ `arith₃ d r : suc d ≤ pred³ r → suc d + 3 ≤ r`: 「6 ≤ r₃ ⟹ 9 ≤ r」是 d = 5（我写成 6, 编译器报 10 ≠ 9）。"
    "⑩ 求解器只证整系数恒等式: `2·c₀ = c₀` 证不了, 乘 2 可消去走 `⊗-cancel T₂ T₂≢T₀ a b`（因子在左: `T₂ ⊗ a ≡ T₂ ⊗ b`）。"
    "⑪ `T₁≢T₀` 库里已有六份（早于查重闸门, dupscan 的「完全相同的签名」会拦）→ 内联 `λ h → T₀≢T₁ (sym h)`（DiscreteFibonacci）。"
    "⑫ 读数先算后写（又两次）: T₂₀ 取 2 的位置我写成 y = (2,0), 实为 (0,0)（y = (a,b) 的 a 是 A 的**列**, z = (k′,k) 的 k′ 是 A 的**行**）; "
    "「x = 1 处的干净切片」我写在 a = 2 上, 实为 a = 1。都是程序读数抓到的——检查件与测试里的每个数值读数都先让程序打印再回填。"
    "⑬ 手写补丁脚本里的括号与引号也错了很多次（Python 的三元表达式、切片、转义）: 改动一律落成脚本文件（cat > x.py）而不是内联 heredoc 里再嵌转义; 写之前 compile()。"
)

rw('matrix-rank-proof-line-c.md', [(OLD_NEXT, NEW_NEXT), (OLD_UNDONE, NEW_UNDONE)], append=('**M42 / M43 ✅', PROGRESS))
rw('agda-29-nightly-cubical-pitfalls.md', [], append=('（M42 / M43, 2026-11-29: forced product 通用骨架 + 轨道 20）', PIT))
rw('MEMORY.md', [(
    "单位成本 418 行 = 数据读法 91 + normalize₅ 72 + 骨架 150; 轨道 20 未做; 余 F-T8 是否启动（等用户定）。",
    "单位成本 418 行 = 数据读法 91 + normalize₅ 72 + 骨架 150; "
    "**M42 / M43 ✅（2026-11-29, 未推送; PROVEN §三十一）**: forced product 通用骨架（arith₃ / ★ span-bound / ★ module Normalize3）+ 证书轨道 20 上的 ★★ V₂₀-bound（12 ≤ r; 初等 5 / 6）; "
    "复用读数: 通用约 135 行 → 约 16 行接线, 张成嵌入约 120 行每轨道自己写; 同一个 Normalize3 也接受轨道 5 的读法; forced 2 条全部进内核; 余 F-T8 是否启动（等用户定）。")])
