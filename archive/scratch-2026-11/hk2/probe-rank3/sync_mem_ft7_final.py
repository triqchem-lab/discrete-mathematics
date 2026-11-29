#!/usr/bin/env python3
# 记忆同步（F-T7 前置分析收尾: 全空间 E 恰为 11; 教训「长穷举前先估规模、先找论证」）。DRY=1 只检查锚点。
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
            print(('OK   ' if s.count(append_after[0]) == 1 else 'FAIL ') + '%s marker ×%d' % (name, s.count(append_after[0])))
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


ARG = ("上界是两条初等维数论证——dim ≥ 7 的子空间必含秩 1 矩阵（正交补 ≤ 2 维, 任取 u ≠ 0 取 v ↦ (uᵀAv) 的核向量, uvᵀ ∈ U）、"
       "非零元全可逆的子空间 ≤ 3 维（固定 v ≠ 0, X ↦ Xv 必须单射）; 一般地 E(V) ≤ max(dim V + 3·minrank − 1, 11); 都没进内核")

rw('matrix-rank-proof-line-c.md', [
 ("全空间 ≥ 11（贪心 d₂ 6 / d₃ 3; 穷举上界未跑完）", "全空间 11（恰为 11: " + ARG + "）"),
])
rw('MEMORY.md', [
 ("初等机制的天花板是 全空间 ≥ 11 / 超平面 10–11 / 余维 2 9–11（证书 17/16/15）",
  "初等机制的天花板是 全空间 11（恰; 上界是两条一行式的维数论证）/ 超平面 10–11 / 余维 2 9–11（证书 17/16/15）"),
 ("尝试只走一小步可核对的，并说明它不改进什么\n",
  "尝试只走一小步可核对的，并说明它不改进什么；长穷举前先估规模、先找一行论证（全空间 E 的穷举白跑了约 6.5 CPU-小时）\n"),
])
rw('plan-inventory-think-then-try.md', [], append_after=(
 "5. **尝试只走一小步**: 选一个当次能编译、能独立核对、且是后续任何路线都要用的件（这次 M22: 泛型谓词 + 结构引理 + 目标陈述）, 如实说明它**不改进**什么。\n",
 "\n**2026-11-28 追加一条（第 6 条, 长穷举前先估规模、先找论证）**: F-T7 前置分析里我想靠穷举确认「全空间 E = 11」, 开了 8 个分片, 各跑 49 分钟 CPU 没跑完（约 6.5 CPU-小时, 还占着机器拖慢测试）; "
 "被后台超时的通知打断、停下来想, 才发现两个上界各是一行式的维数论证（" + ARG + "）。见 [[matrix-rank-proof-line-c]]、[[self-truncating-write-incident]] 同源的「exit=0 / 跑完了 ≠ 核对了」。\n"
 "**How to apply**: 启动长搜索前先估节点数量级; 先花五分钟问「有没有一行论证能替代」; 程序跑得久和跑得快一样是信号。\n"))
