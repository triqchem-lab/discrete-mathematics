#!/usr/bin/env python3
# 记忆同步（F-T7 前置分析, 2026-11-28, 本地提交 6c70645b 未推送）。DRY=1 只检查锚点。
import os

DRY = os.environ.get('DRY') == '1'
MEM = '/Users/zesheng/.zcode/cli/memories/projects/discrete-mathematics-5a211bdbb803d7ed/memory'


def rw(name, pairs, append_after=None):
    path = os.path.join(MEM, name)
    s = open(path, encoding='utf-8').read()
    if DRY:
        for old, new in pairs:
            c = s.count(old)
            print(('OK   ' if c == 1 else 'FAIL ') + '%s ×%d: %s' % (name, c, old[:40]))
        if append_after:
            m = append_after[0]
            print(('OK   ' if s.count(m) == 1 else 'FAIL ') + '%s marker ×%d' % (name, s.count(m)))
        return
    n0 = len(s.encode('utf-8'))
    for old, new in pairs:
        assert s.count(old) == 1, (name, old[:50], s.count(old))
        s = s.replace(old, new)
    if append_after:
        m, txt = append_after
        assert s.count(m) == 1 and txt not in s, (name, 'marker', s.count(m))
        s = s.replace(m, m + txt)
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(s)
    print('%s: %d → %d 字节' % (name, n0, len(s.encode('utf-8'))))


# ---------------------------------------------------------------- 项目记忆
OLD_M = ("**下一步 F-T7 平面容量（未做, 很大）**: 立项书建议等容量–剖面探针给出方向 [未验证·路线推测: 同一机制换成余维 2 的子空间, "
         "但「非零切片不是 3 个 / 4 个秩一项之和」这类最小秩事实要另证; 核对动作: 先在 oracle 里对 dim 6 子空间抽样算切片的最小片数]。"
         "旧任务: C-T3 不做, 阶段 2 不做。")
NEW_M = ("**F-T7 前置分析已做（2026-11-28, 本地提交 `6c70645b` 未推送; 脚本在仓库外 `~/work/checks/probe-ft7/`, 有 README）**: "
         "初等机制（M36 鸽笼论证取最大 E(V) = max_{U ⊆ V} (dim U + 3·minrank(U) − 1)）在证书 736 个轨道上的可达界: 全空间 ≥ 11（贪心 d₂ 6 / d₃ 3; 穷举上界未跑完）、"
         "超平面 10/11/11、余维 2 是 9/10/11、直线 3/6/9; 证书 17/16/15。强界靠「带重数的代换」（M25 capacity-bound 的递归使用 = 框架的回溯, README §5.3）"
         "+ 小维强叶子（flatten 15 / forced 2 / degenerate 380 / backtracking 339）; 一次只消一项的递归顶层只到 11/10/9–15; 证书只存 proof_size、不存证明树。"
         "**任务顺序已重排**: F-T6b 全空间 ≥ 11（快; M36 §5 的论证取 U = 全空间, 把内核下界 9 → 11）→ F-T6c `sub-le` + F-T6d `SL-sum-rank`（按需; 只把超平面两型与余维 2 提高 1–2）"
         "→ F-T7s forced product 试验田 → F-T8（强版 F-T7 并入其中, 不单独立项）。**下一步 = F-T6b**。"
         "我上一轮「余维 2 还需最小秩事实」的说法不准确（证了只多 1–2）。旧任务: C-T3 不做, 阶段 2 不做。")

# ---------------------------------------------------------------- MEMORY.md 索引
OLD_I = ("十一个本地提交（2259f808…e3ab09f3）未推送, 工作区干净; 下一步 F-T7 平面容量（很大, 建议等探针方向 [未验证·路线推测]）;")
NEW_I = ("十二个本地提交（2259f808…6c70645b）未推送, 工作区干净; **F-T7 前置分析已做**: 初等机制的天花板是 全空间 ≥ 11 / 超平面 10–11 / 余维 2 9–11（证书 17/16/15）, "
         "强界靠带重数的代换; 任务重排 → **下一步 F-T6b 全空间 ≥ 11**（把内核下界 9 → 11）, F-T7 强版并入 F-T8;")
OLD_K = "sumFin-δ 固定指标在前 / 模式 λ 元变量 / at₃ 桥接 / inSpan 的 m 要标注 / 别凭印象写数量）\n"
NEW_K = ("sumFin-δ 固定指标在前 / 模式 λ 元变量 / at₃ 桥接 / inSpan 的 m 要标注 / 别凭印象写数量）"
         " + 自检要有区分力（F-T7 分析: 系数 0 当成 2 倍 / 查表方向反 / 「跑得太快」是信号）\n")

# ---------------------------------------------------------------- 坑集
MARK_P = "9 个标准基矩阵都是 Laderman 首因子; 归约事实（`j + 2`）先在探针里试。\n"
ADD_P = ("- **（F-T7 前置分析, 2026-11-28）自检必须有区分力**: `e_bound.cc` 首版把系数里的 0 当成 2 倍, 元素集是错的, 搜索根本没往深处走"
         "（0.5 秒「跑完」736 个轨道）, E 表整体作废——是写文档前核 d₂ / d₃（全可逆平面有 80 万个, d₃ 不可能是 1）才发现; "
         "`dp_techniques.py` 首版查表方向反了（喂了 V 的基而不是 W 的基）, 自检拿证书界比证书界, 恒真。补的自检: 秩分布 1/338/8112/11232、"
         "元素个数 = 3^dim 且互不相同且含 0、查表返回轨道的余维 = 父节点余维 + 1。**「跑得太快」本身是可疑信号; 写进文档前抽两个能独立判断的量去核**; "
         "引用数字前回头确认它出自哪一版输出（forced 轨道的描述我差点引用作废那版）。查表件 `orbit_lookup` 要的行是 **W 的基（约束行）**, 返回 L(W^⊥)——"
         "要与 M36 / 框架同一口径（W = 首因子所在的子空间, V = W^⊥）。`pkill -f` 的模式会匹配到自己所在的 shell 命令行, 用带 `[ ]` 的模式避开。\n")

# ---------------------------------------------------------------- 反馈: py 预核对先行
MARK_E = "oracle 的负对照要设计成抽样真能产生的反例（随机 ν 永远落不进 span{E}, 那一层的负对照断言是我硬加的, 白挂一次）。\n"
ADD_E = ("**同日追加（F-T7 前置分析）**: 分析程序自己出了 bug（系数 0 当成 2 倍）, 整张 E 表作废; 拦下它的不是「跑了程序」, 而是**写文档前拿一个能独立判断的量去核**"
         "（全可逆平面 808,704 个 ⟹ 全空间的 d₃ ≥ 2, 而程序给 1）。教训: 程序输出 ≠ 核对; 每个分析结论至少配一个「答案已知」的抽检; "
         "「0.5 秒跑完一个本该很慢的穷举」要当成 bug 信号而不是好消息。\n")

rw('matrix-rank-proof-line-c.md', [(OLD_M, NEW_M)])
rw('MEMORY.md', [(OLD_I, NEW_I), (OLD_K, NEW_K)])
rw('agda-29-nightly-cubical-pitfalls.md', [], append_after=(MARK_P, ADD_P))
rw('py-enumerate-before-agda-clauses.md', [], append_after=(MARK_E, ADD_E))
