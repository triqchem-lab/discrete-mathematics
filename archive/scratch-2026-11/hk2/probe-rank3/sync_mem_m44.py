#!/usr/bin/env python3
# 记忆同步（M44 完成: 两片 forced 叶子的精确秩; 新坑）。DRY=1 只检查锚点。COMMIT 环境变量给提交哈希（可空）。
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


WHERE = ('本地提交%s未推送; PROVEN §三十二' % ((' `' + COMMIT + '`') if COMMIT else ''))

PROGRESS = (
    "**M44 ✅ = `TensorRankForcedExactGF3.agda`（212 行, 2026-11-29, " + WHERE + "）**: 用户要求「算 T₂₀ 的真实秩」"
    "（M41 / M43 只给了下界 9 / 12, 真实秩留作未验证）。**结论: T₂₀ 的秩恰为 12, T₅ 的秩恰为 9 —— 证书这两片 forced 叶子的界都是紧的**。"
    "做法: 限制到 V ⊆ Mat₃ 的张量按 Y、Z 的列切开, 每列上是同一个 3×3×3 小张量 𝒯(c; u; v) = Σ (par B c)(k′,a)·u(a)·v(k′); "
    "V 的基矩阵都是秩 1 块的线性组合（V₂₀ 四块: (系数,行,列,基矩阵) = (1,1,2,0) (2,2,0,0) (1,2,1,1) (1,2,2,2); V₅ 三块）⟹ 𝒯 有 P 项、整个张量有 3P 项。"
    "★ module DiagBlock.dec（通用件: 基矩阵是秩 1 块的线性组合 ⟹ TB B 有 P·3 项分解; 指标 Fin (P·3) 经 combine 读成 (块, 列); "
    "链: sumFin-combine → remQuot-combine 读因子 → 一项的环恒等式 → inner（Σ_j C ⊗ ([b=j] ⊗ [k=j]) = C ⊗ [b=k]）→ sumFin-⊗ʳ → SL-eval）; "
    "dec₂₀ : RankLE … T₂₀ 12、★★ T₂₀-min = 12（下界分量 = M43 的 V₂₀-bound）; dec₅、★★ T₅-min = 9。"
    "「至少 4 / 3 块」只是构造里块数的下限（V₂₀ 的秩 1 元全在 c₀ = 0 的平面上, 3 个张不成）, 不是秩的下界。"
    "检查件 `~/work/checks/CheckTensorRankForcedExact.agda` exit=0（读数由内核归约; 12 项存在 vs 11 项 ⟹ ⊥ 并排）; oracle 庚 ALL_PASS; 测试加到 17 项。"
    "M41 / M43 文件头的「真实秩 [直觉·未验证]」已改为指向 M44。对照: Laderman 23 项限制到 V₂₀ 还剩 16 项。**不改进全空间内核下界（仍 11）**。"
)

OLD_NEXT = ("M40、M41、M42 / M43（F-T7s 及其续: 轨道 5 与 20）均已完成（见下）。**下一步候选（等用户定）**: F-T8 证书内核化是否启动——"
            "forced 2 条已全部进内核; flatten 15 条有原型形状（M39 的 SL-sum-rank 一类）[未验证·路线推测]; backtracking 339 条、degenerate 380 条的 Agda 形状还没有原型。")
NEW_NEXT = ("M40、M41、M42 / M43、M44（F-T7s 及其续: 轨道 5 与 20 的下界与精确秩）均已完成（见下）。**下一步候选（等用户定）**: F-T8 证书内核化是否启动——"
            "forced 2 条已全部进内核且界是紧的（9、12）; flatten 15 条有原型形状（M39 的 SL-sum-rank 一类）[未验证·路线推测]; backtracking 339 条、degenerate 380 条的 Agda 形状还没有原型。")

PIT = (
    "- **（M44, 2026-11-29: forced 两片叶子的精确秩）**: ① **列求和先写错**: 我把块内求和写成 Σ_k [b=k]·[k=k] = 1, 实为 Σ_j [b=j]·[k=j] = [b=k]"
    "（两项都要求和项等于 j）——生成器里「左右式当整系数多项式代随机整数对账」的自检当场拦下（右式多一个因子）; 这是那道自检第一次直接拦下**证明思路**里的错。"
    "② **每一步写成带类型签名的具名引理再串**（term-read / term-eq / block / core-eq）: 把求解器内联在 trans 里的版本只报「函数类型不匹配」, 拆开后一步一处; "
    "签名与函数体的括号全部由构造器生成（这一块手写括号错了四次, 全在编译前拦下; 手数 ((a ⊗ b) ⊗ c) 这类嵌套不可靠, 一律用 TA/TP 构造 + 逐行深度追踪）。"
    "③ `sumFin` 在 Fin P 上展开是右嵌的、末尾带零尾 ⊕ T₀（`x ⊗/⊕ T₀` 对卡住的 x 不归约）, 环表达式要照实镜像 `(t₃ :+ conₜ T₀)`; 左端先经 sumFin-sum₃ / sumFin-sum₂ 去掉尾巴。"
    "④ 手抄秩 1 块的表时行、列写反一次: E₁₂ 的 1 在第 1 行第 2 列 —— 行给 Z 的指标 k′、列给 Y 的指标 a（同「切片的行对应 A 的列」）; 数值对账抓到（216 处失配）, 留作测试负对照。"
    "⑤ Fin (P·3) 上的指标: `combine p k` 写入, `remQuot {P} 3 i` 读出, 桥是 `remQuot-combine p k`（stdlib: remQuot k (combine i j) ≡ (i , j)）; 求和拆开用 TensorRankPowGF3 的 `sumFin-combine`。"
    "⑥ 主链里 `block` 要部分应用 `(block c a b k′ k)` —— p 由后面的 λ 绑定。"
    "⑦ 检查件里数值读数也要先让程序算（我把轨道 5 第 0 项在 c 全 1 处的读数写成 0, 实为 1; 换成了有意义的零读数 [a = 2] 在 a = 0 处）; 测试里把项的次序写成按列为外层（实为按块为外层, terms_from_pieces 块是外层循环）, 全量测试抓到。"
)

rw('matrix-rank-proof-line-c.md', [(OLD_NEXT, NEW_NEXT)], append=('**M44 ✅', PROGRESS))
rw('agda-29-nightly-cubical-pitfalls.md', [], append=('（M44, 2026-11-29: forced 两片叶子的精确秩）', PIT))
rw('MEMORY.md', [(
    "forced 2 条全部进内核; 余 F-T8 是否启动（等用户定）。",
    "forced 2 条全部进内核; **M44 ✅ 精确秩**（2026-11-29, 未推送; PROVEN §三十二）: T₂₀ 的秩恰为 12、T₅ 的秩恰为 9"
    "（★ module DiagBlock: 基矩阵是 P 个秩 1 块 ⟹ P·3 项分解; 与 forced product 的下界相合 ⟹ 证书这两片叶子的界是紧的）; 余 F-T8 是否启动（等用户定）。")])
