#!/usr/bin/env python3
# 记忆同步（M36, F-T6 完成; 本地提交 e3ab09f3 未推送）。DRY=1 只检查锚点。
import os

DRY = os.environ.get('DRY') == '1'
MEM = '/Users/zesheng/.zcode/cli/memories/projects/discrete-mathematics-5a211bdbb803d7ed/memory'


def rw(name, pairs, append=None):
    path = os.path.join(MEM, name)
    s = open(path, encoding='utf-8').read()
    if DRY:
        for old, new in pairs:
            c = s.count(old)
            print(('OK   ' if c == 1 else 'FAIL ') + '%s ×%d: %s' % (name, c, old[:40]))
        return
    n0 = len(s.encode('utf-8'))
    for old, new in pairs:
        assert s.count(old) == 1, (name, old[:50], s.count(old))
        s = s.replace(old, new)
    if append is not None:
        marker, text = append
        assert s.count(marker) == 1, (name, 'marker', s.count(marker))
        s = s.replace(marker, marker + text)
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(s)
    print('%s: %d → %d 字节' % (name, n0, len(s.encode('utf-8'))))


# ---------------------------------------------------------------- MEMORY.md 索引
OLD_I = ("十个本地提交（2259f808…d14b4b1c）未推送, 工作区干净; 下一步 F-T6 直线容量; ★★ with 抽象跑不完、Trit 归约事实见坑集 #14; "
         "下一步 F-T5b 秩函数+上界一侧（公式已过 oracle 全枚举; 行列式恒等式带符号 (−1)^{r+c}）→ 5c 聚合 → F-T6 直线容量**;")
NEW_I = ("本地提交均未推送（用户认可改计划: 「就行」）; **F-T6 ✅ = M36 `Matrix3HyperplaneGF3`（795 行, e3ab09f3）**: 直线容量的正确形式是 N + 10 ≤ r"
         "（立项书原式「≤ r − 3·rank(a₀)」是错的: 3·rank(a₀) 是切片自身的秩; 已改正）, ★ SL-not-2（非零 A 的切片不是两个秩一项之和, 用 M29 det₃-sum₂）"
         "→ ★ rank-slice / hyp-decomp（限制到超平面项数不变）→ ★★ hyp-le10（限制后至少 10 项 = dim V + 3 − 1, Φₕ 单射 + 鸽笼）→ ★★ line-capacity;"
         "不改进数字（证书给 16 未进内核; Laderman 的 23 个首因子两两不成比例, N ≤ 1）; 只用到 F-T1 与 F-T5a;"
         "十一个本地提交（2259f808…e3ab09f3）未推送, 工作区干净; 下一步 F-T7 平面容量（很大, 建议等探针方向 [未验证·路线推测]）;"
         "★★ with 抽象跑不完、Trit 归约事实见坑集 #14, M36 的坑见坑集 #15;")
OLD_K = "8 ≤ 3 不是空类型 / (λ u → 只有一个括号）\n"
NEW_K = ("8 ≤ 3 不是空类型 / (λ u → 只有一个括号） + 坑 #14（Trit ⊕⊗ 无 fixity: 三项链要加括号 / TritSolver 一次吃 12 变量 / 检查件编译命令 / 长等式链用脚本构造）"
         " + 坑 #15（M36: 每步证明方向「左边 = 上一步到达的项」/ cong₂ 拆两步 / 别的错掩盖未解元变量 / 前向引用不行 / j+2 不归约 / "
         "sumFin-δ 固定指标在前 / 模式 λ 元变量 / at₃ 桥接 / inSpan 的 m 要标注 / 别凭印象写数量）\n")

# ---------------------------------------------------------------- 项目记忆
OLD_M = ("下一步 F-T6 直线容量（未做, 大）: capacity-span（W = span{a₀}, V = a₀ 的核）+ 切片张量 tr(a₀ b c) 的下界 3·rank(a₀)（M23 `SpanGen.bound` 一类）; "
         "不改进数字。核对前先读 TensorRankHK2GF3 里 2×2 的对应论证 [未验证·路线推测]。旧任务: C-T3 不做, 阶段 2 不做, 阶段 3 = F-T6/F-T7。")
NEW_M = ("**F-T6 ✅ = M36 `Matrix3HyperplaneGF3.agda`（795 行; PROVEN §二十六; 本地提交 `e3ab09f3` 未推送, 本地领先 origin 11 个提交, 工作区干净）**。"
         "直线容量的正确形式是 **N + 10 ≤ r**（N = 首因子与 a₀ 成比例的项数, 可判定判据 `LineProp` = 主元处成比例, ⟺ M25 的 inSpan {a₀}）; "
         "立项书原式「≤ r − 3·rank(a₀)」是错的（3·rank(a₀) 是切片 a₀ᵀ ⊗ I₃ 自身的秩; capacity-span 的 ι 只能映位置, 套不到矩阵空间的超平面）, 已改正。"
         "链: 切片 SL（★ SL-eval: SL A (a,b) (k',k) = [b=k]·A_{k'a}; SL 吃的是系数矩阵, `SL E_x = mm 3 x`, `SL I₃ = Σᵢ mm 3 (i,i)`）→ "
         "★ SL-not-2（非零 A 的切片不是两个秩一项之和: 3×3 块 = A_{ij}·I, 行列式 A_{ij}³ ≠ 0, 用 M29 det₃-sum₂）→ "
         "投影 prj ν = a₀(i₀ j₀)·ν − ⟨a₀,ν⟩·E(i₀ j₀)（不用除法; prj-kernel / prj-inj / prj-lin / prj-ne）→ "
         "★ rank-slice（M22 rank-restrict 的位置对版本）/ hyp-decomp → ★★ hyp-le10（限制后至少 10 项 = dim V + 3 − 1; Φₕ = 主元坐标 + 第 2 项起的系数, "
         "单射靠差分只剩被丢掉的前两项 + 主元坐标; 鸽笼 3⁹ ≤ 3^{k−1}）→ ★★ line-capacity（接 M25 的 rank-drops）。"
         "只用到 F-T1 与 F-T5a, 没有用到 5b / 5c。**不改进数字**（10 不是最优: 证书给 16 未进内核; Laderman 上 N ≤ 1）。"
         "实测事实: Laderman 的 23 个首因子两两不成比例, 9 个标准基矩阵都是它的首因子; 离线例子用 E(0,1)+E(1,0)。"
         "oracle `engineering/oracle_matrix_hyperplane_gf3.py`（甲–丁, 24 秒）+ 测试 9 项; 检查件 `~/work/checks/CheckMatrix3Hyperplane.agda` exit=0; 全量 213 项 OK。"
         "**下一步 F-T7 平面容量（未做, 很大）**: 立项书建议等容量–剖面探针给出方向 [未验证·路线推测: 同一机制换成余维 2 的子空间, "
         "但「非零切片不是 3 个 / 4 个秩一项之和」这类最小秩事实要另证; 核对动作: 先在 oracle 里对 dim 6 子空间抽样算切片的最小片数]。"
         "旧任务: C-T3 不做, 阶段 2 不做。")

# ---------------------------------------------------------------- 坑集
OLD_D = " / 生成的块先进探针 / 检查件编译命令）"
NEW_D = " / 生成的块先进探针 / 检查件编译命令） + 坑 #15（M36: 检查器推断顺序·每步证明方向「左边 = 上一步到达的项」/ 别的错掩盖未解元变量 / j+2 不归约 / 模式 λ 元变量 / at₃ 桥接 / 别凭印象写数量）"
MARK_P = "用 Edit 锚点替换时 old 字符串要从 Read 的输出逐字拷（我凭记忆敲了三次都对不上, 断言拦住了, 没写坏文件）。\n"
ADD_P = ("- **（M36）检查器的推断顺序**: `cong₂ (λ x y → x ⊕ y) p q` 和嵌套 `trans` 里, 证明参数的类型含未赋值的元变量 → 检查器转去推断 → 结构比较失败; "
         "有时又会先把 cong 结果的左边对到已知类型上。规律: **每一步的证明方向让「左边 = 上一步已到达的项」**（必要时 sym）; cong₂ 拆成两步 cong; "
         "大证明拆成带显式签名的小引理（这次同类错 5 回, 全是报错后改方向）。别的类型错会掩盖 UnsolvedMetaVariables——清干净后才暴露签名里未用参数的维度没被定下来"
         "（`∀ A i a k' c → …` 这种）, 显式写类型。前向引用不行, 按依赖排序。`j + 2` 不归约成 `suc (suc j)`（加法递归在左参数）→ 要拆项就用 M25 的 "
         "rank-tail / head-tail 在头部拆, 避开指标运算。`sumFin-δ` 的和是 `δc i j ⊗ f j`（固定指标在前; 求解器把 δ 挪到最前后要 δc-sym）。"
         "模式 λ `λ { (p , q) → refl }` 在元变量未定时不能检查 → 带签名的逐点引理 + 分量外延引理。柯里化的 Mat₃ 在位置变元 x 处 `at₃ A x` 不归约 → 桥接引理。"
         "`inSpan (λ _ → a₀) a` 的生成元个数要写成 `λ (_ : Fin 1) →`。包装脚本把报错截到 10 行会切掉关键的「when checking … has type …」"
         "（用打全的版本 ag_full.sh）。别凭印象写数量: 3⁹≠81、`SL I₃ ≠ mm 3`（SL 吃系数矩阵, `SL E_x = mm 3 x`）、「13 条直线」实为 23、"
         "9 个标准基矩阵都是 Laderman 首因子; 归约事实（`j + 2`）先在探针里试。\n")

rw('MEMORY.md', [(OLD_I, NEW_I), (OLD_K, NEW_K)])
rw('matrix-rank-proof-line-c.md', [(OLD_M, NEW_M)])
rw('agda-29-nightly-cubical-pitfalls.md', [(OLD_D, NEW_D)], append=(MARK_P, ADD_P))

# ---------------------------------------------------------------- 反馈记忆: py 预核对先行
PY_ADD = ("\n**2026-11-28 追加（M36 直线容量, F-T6）**:\n"
          "- 写 Agda 之前的新 oracle 当场拦下三个凭印象的东西:「`mm 3 = SL I₃`」（SL 吃的是系数矩阵, `SL E_x = mm 3 x`）、"
          "「Laderman 的首因子落在 13 条直线上」（实为 23, 两两不成比例）、「3×3 矩阵 81 个」（那是 2×2; 3×3 是 3⁹ = 19683, "
          "全枚举 a₀×ν 是 35 亿组做不了, 得靠线性性抽样）。\n"
          "- 检查件里又写错一条「E(0,0) 不在 23 条直线上」, 被内核否掉（数出 1: 9 个标准基矩阵都是 Laderman 首因子）。\n"
          "- 教训同上且更广: **数量、计数、「某个元素不在某集合里」这类事实**也是手算直觉, 先过程序再进对话与文档; "
          "oracle 的负对照要设计成抽样真能产生的反例（随机 ν 永远落不进 span{E}, 那一层的负对照断言是我硬加的, 白挂一次）。\n")


def append_py():
    path = os.path.join(MEM, 'py-enumerate-before-agda-clauses.md')
    t = open(path, encoding='utf-8').read()
    if DRY:
        print('OK   py-enumerate-before-agda-clauses.md 当前 %d 字节, 末尾换行: %s' % (len(t.encode('utf-8')), t.endswith('\n')))
        return
    n0 = len(t.encode('utf-8'))
    assert '2026-11-28 追加（M36' not in t
    if not t.endswith('\n'):
        t += '\n'
    t += PY_ADD
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(t)
    print('py-enumerate-before-agda-clauses.md: %d → %d 字节' % (n0, len(t.encode('utf-8'))))


append_py()
