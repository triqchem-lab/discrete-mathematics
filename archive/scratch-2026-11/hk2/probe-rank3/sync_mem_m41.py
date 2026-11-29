#!/usr/bin/env python3
# 记忆同步（M41 完成: forced product 试验田; 新坑）。DRY=1 只检查锚点。COMMIT 环境变量给提交哈希（可空）。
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


WHERE = ('本地提交%s未推送; PROVEN §三十' % ((' `' + COMMIT + '`') if COMMIT else ''))

PROGRESS = (
    "**F-T7s ✅ = M41 `TensorRankForced3GF3.agda`（418 行）, 2026-11-29, " + WHERE + "**: 证书轨道 5（余维 7, V₅ = span{E₁₂ + 2·E₂₁, E₂₂}）上的张量至少 9 项"
    "（★★ V₅-bound）——库内第一片「强叶子」（初等机制在 V₅ 上只到 4 直接 / 6 E 表; 证书 9）。做法与 M24 的 K-bound 同构、全用 M23 通用件: "
    "沿第二因子三个单积切片 y = (1,b) → 三次 ★★ slice-normalize（★ normalize₅）⟹ 余项 r ∸ 3 项; 余项限制到 c = 基向量、y = (2,b) 后的显式形状是一条 14 原子环恒等式"
    "（★ S₅-eval: [b=k]·(c₀[k′=1] + c₁[k′=2]) − [k′=2]·c₀·E(b,k), 未知量只通过 E 进入）; 用 (c,b) 的线性组合把 E 消掉, 6 个独立 z-切片 ⟹ 6 ≤ r ∸ 3"
    "（★★ res-bound₅: SpanGen + lin-dim）。**单位成本（实测）**: 轨道数据与读法 91 行 + normalize₅ 72 行（照这个轨道写的）+ 约 150 行骨架。"
    "检查件 `~/work/checks/CheckTensorRankForced3.agda` exit=0（Laderman 限制到 V₅: 9 ≤ 23; 8 项 ⟹ ⊥; 初等机制 LowerBound T₅ 4 对 8 项无异议）; "
    "oracle 戊 ALL_PASS（完整 3⁹ 枚举 3.7 秒 = 9; 闭式 vs 直接算零失配; 负对照: 我的错误模型失配 112 处）+ 测试加到 12 项。"
    "证书的另一条 forced 条目（轨道 20, 余维 6, 界 12）未做; 骨架能否复用未验证。**不改进全空间内核下界（仍 11）**。"
)

OLD_NEXT = "M40 已于同日完成（见下）。**下一步候选（等用户定, 都不改进数字）**: F-T7s forced product 试验田, 或 F-T8（含强版 F-T7, 大且不确定）。"
NEW_NEXT = ("M40、M41（F-T7s）均已完成（见下）。**下一步候选（等用户定）**: F-T8 证书内核化是否启动——"
            "成本读数 [未验证·路线推测]: forced 2 条（已做 1）、flatten 15 条（形状 = M39 的 SL-sum-rank 一类）已有原型, backtracking 339 条、degenerate 380 条的 Agda 形状还没有原型。")

PIT = (
    "- **（M41, 2026-11-28/29: 3×3 forced product 试验田）**: ① **数值模型自己验自己**: 我先写了一个「强制项在 k ≠ b 处为零」的余项模型, "
    "再用按同一模型手写的代码「验证」它; 写第三块前重推才发现第一个单积切片的第二因子含 [k = 0]。之后 oracle 里用两个独立编码互相对账"
    "（直接按定义算余项 vs 闭式）, 并把错误模型留作负对照（随机未知量上失配 112 处）。"
    "② **符号**: 消去未知量要用 β ⊕ ΣE 不是 β ⊕ −ΣE（−2x ≠ x）; TritSolver 只证整系数恒等式, 这一步反而拦下了算术错。"
    "③ **手数括号这一块错了十来次**（⊕ ⊗ 无结合律与优先级, 三项链必须括起来）。有效的两道自检: 生成器里「去注释后逐空行分块数括号」+「逐行深度追踪」"
    "（打印每行起止深度）; 反复错的原因是我凭眼睛数 `(fsuc (fsuc fzero))` 这种尾巴。规则: 多行 trans 链先定结构再写括号, 写完必跑深度追踪。"
    "④ `combine fzero b` 里 fzero 会被推成 Fin 1 → 显式 `combine {2} {3}`; `combine-surjective {2} {3} j` 返回三层嵌套 Σ（模式 `x , k , hij`）; "
    "`with` 抽出的 x 在子句的 where 里仍是抽象变量, 要读系数就对一个「以该 Σ 为参数、按模式匹配」的内层函数做。"
    "⑤ 模块参数名 `v`（module ResSpan₅ (u v w …)）与局部 `λ v →` 撞名: 函数 v 被当成 Trit, 报错位置有误导性。参数名避开 u v w x y z 这类单字母。"
    "⑥ (x,y,z) ↦ (x,z,y) 是 rank-swap 再 rank-rot（对调前两个、再轮回一次）, 不是四个轮换。"
    "⑦ 算术引理 arith₉: `suc d ≤ 6` = `s≤s` 套 (5−d) 层 `≤-step` 套 `≤-refl`; `≤-step` 是一元函数要加括号嵌套; M24 的 `s≤s` 嵌套只在那组数字下恰好对。"
    "⑧ 求解器调用占位符 `(SOLVE := RHS) refl args`: λ 要一直开到 RHS 之后; 生成器里左右括号约定要一次定死（这次三种约定混用过）。"
    "⑨ 检查件里的「对照」要真能对照: `LowerBound T₅ 4` 对 8 项分解给 4 ≤ 8（无异议）, 新定理给 ⊥——两边都写出来才算。"
)

rw('matrix-rank-proof-line-c.md', [(OLD_NEXT, NEW_NEXT)], append=('F-T7s ✅ = M41', PROGRESS))
rw('agda-29-nightly-cubical-pitfalls.md', [], append=('（M41, 2026-11-28/29: 3×3 forced product 试验田）', PIT))
rw('MEMORY.md', [(
    "「W-eq = F27^⊥」只做了数值核对）; 余 F-T7s 试验田（等用户定）。",
    "「W-eq = F27^⊥」只做了数值核对）; **F-T7s ✅ M41**（2026-11-29, 未推送; PROVEN §三十）: forced product 试验田——证书轨道 5（余维 7）上的张量至少 9 项"
    "（★★ V₅-bound; 库内第一片强叶子; 初等机制只到 4/6）; 做法同 M24 K-bound: 三个单积切片 + 三次 slice-normalize + 余项 14 原子环恒等式 + 6 个独立 z-切片; "
    "单位成本 418 行 = 数据读法 91 + normalize₅ 72 + 骨架 150; 轨道 20 未做; 余 F-T8 是否启动（等用户定）。")])
