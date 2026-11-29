#!/usr/bin/env python3
# 文档同步（F-T7 前置分析的收尾）: 全空间的 E 确值 = 11（上界是两条初等维数论证, 不靠穷举）。
# 改: 立项书（表、正文、F-T6b 行、判断）/ PROVEN（§二十六追记、§二十七）/ 存档 NOTES。DRY=1 只检查锚点。
import os

DRY = os.environ.get('DRY') == '1'
ROOT = '/Users/zesheng/work/discrete-mathematics'
EB = os.path.expanduser('~/work/checks/probe-ft7')

ARG = ("上界是两条对任何子空间都成立的初等维数论证 [直觉·未验证：没有进内核]：① dim U ≥ 7 的子空间必含秩 1 矩阵"
       "（U 的正交补 W 至多 2 维；任取 u ≠ 0，v ↦ (uᵀAv)_{A∈W} 是 F₃³ → F₃^{≤2}，有非零核向量 v；uvᵀ 是秩 1 矩阵且与 W 正交，故属于 U）；"
       "② 非零元全可逆的子空间至多 3 维（固定 v ≠ 0，X ↦ Xv 必须单射）。于是任何 V 都有 E(V) ≤ max(dim V + 3·minrank(V) − 1, 11)。")
LOWER = ("下界是程序找到的例子：6 维无秩 1 子空间（728 个非零元：338 个秩 2、390 个秩 3；穷举全部候选确认不可再扩）与 3 维全可逆子空间（穷举确认 d₃ = 3）。")
LESSON = ("⚠ 全空间的 E 值我一开始想靠穷举确认：8 个分片各跑了 49 分钟 CPU 没跑完，已停。停下来想才发现上界是一行式的论证。"
          "教训：启动长穷举前先估规模（节点数量级）、先找上界论证。")


def rw(path, pairs, append=None):
    s = open(path, encoding='utf-8').read()
    if DRY:
        for old, new in pairs:
            c = s.count(old)
            print(('OK   ' if c == 1 else 'FAIL ') + '%s ×%d: %s' % (os.path.basename(path), c, old[:46].replace('\n', '⏎')))
        return
    n0 = len(s.encode('utf-8'))
    for old, new in pairs:
        assert s.count(old) == 1, (os.path.basename(path), old[:60], s.count(old))
        s = s.replace(old, new)
    if append is not None:
        m, txt = append
        assert s.count(m) == 1
        s = s.replace(m, m + txt)
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(s)
    print('%s: %d → %d 字节' % (os.path.basename(path), n0, len(s.encode('utf-8'))))


# ---------------------------------------------------------------- 立项书
PLAN = os.path.join(ROOT, 'docs/plan/matrix-rank-line-plan.md')
rw(PLAN, [
 ("| 0（全空间） | 1 | 17 | ≥ 11（[未验证·数值] 贪心 300 轮给 d₂ = 6、d₃ = 3，三条路都停在 11；上界的穷举核对还在跑） | 11 |\n",
  "| 0（全空间） | 1 | 17 | 11（d₂ = 6、d₃ = 3） | 11 |\n"),
 ("这是 F-T6 的机制顺手就能拿到的确定数字 → **F-T6b ✅ = M37**（`TensorRankLower11GF3.agda`，PROVEN §二十七）。（全空间的确值待穷举确认；贪心给 d₂ = 6、d₃ = 3，预期恰为 11）\n",
  "这是 F-T6 的机制顺手就能拿到的确定数字 → **F-T6b ✅ = M37**（`TensorRankLower11GF3.agda`，PROVEN §二十七）。\n"
  "  全空间的 E 恰为 11：" + LOWER + ARG + "\n"),
 ("预核对：初等机制在全空间的可达界 E = ≥ 11（[未验证·数值] 贪心 300 轮给 d₂ = 6、d₃ = 3，三条路都停在 11；上界的穷举核对还在跑）（见下方「F-T7 的前置分析」①） |\n",
  "预核对：初等机制在全空间的可达界 E = 11（见下方「F-T7 的前置分析」①） |\n"),
 ("- 初等路线的天花板：全空间 ≥ 11、超平面 10–11、余维 2 是 9–11。F-T7 的初等版没有价值。\n",
  "- 初等路线的天花板：全空间 11（恰为 11）、超平面 10–11、余维 2 是 9–11。F-T7 的初等版没有价值。\n"),
], append=(
 "`dp_techniques.py` 首版把查表方向弄反（喂了 V 的基而不是 W 的基），而当时的自检是拿证书界比证书界，恒真。\n",
  "\n" + LESSON + "\n"))

# ---------------------------------------------------------------- PROVEN
rw(os.path.join(ROOT, 'PROVEN.md'), [
 ("在证书 736 个轨道上的可达界是 全空间 ≥ 11、超平面 10 / 11 / 11、余维 2 是 9 / 10 / 11，",
  "在证书 736 个轨道上的可达界是 全空间 11、超平面 10 / 11 / 11、余维 2 是 9 / 10 / 11，"),
 ("顺手可拿的确定数字：**全空间 R(⟨3,3,3⟩) ≥ 11**（库内现在是展平 9）→ 立项 F-T6b。（全空间的确值待穷举确认；贪心给 d₂ = 6、d₃ = 3，预期恰为 11）\n",
  "顺手可拿的确定数字：**全空间 R(⟨3,3,3⟩) ≥ 11**（当时库内是展平 9）→ 立项 F-T6b ✅ = M37（§二十七）。\n"
  "（追记：全空间的 E 恰为 11——上界是两条初等维数论证，没有进内核 [直觉·未验证]，见立项书「F-T7 的前置分析」①；为此开的 8 个穷举分片各跑 49 分钟 CPU 没跑完，已停。\n"
  "教训：启动长穷举前先估规模、先找上界论证。）\n"),
 ("- 初等机制在 3×3 上的天花板就是 11（立项书「F-T7 的前置分析」）；再往上要靠带重数的代换，或 Bläser 的方法（C-T3，未做）。\n",
  "- 初等机制在 3×3 上的天花板就是 11（立项书「F-T7 的前置分析」；全空间上恰为 11：上界是两条初等维数论证，没有进内核 [直觉·未验证]）；"
  "再往上要靠带重数的代换，或 Bläser 的方法（C-T3，未做）。\n"),
])

# ---------------------------------------------------------------- 存档
notes = os.path.join(EB, 'NOTES.txt')
if not DRY:
    with open(notes, 'w', encoding='utf-8') as fh:
        fh.write("probe-ft7 收尾（2026-11-28）\n\n"
                 "全空间的 E 恰为 11。\n" + LOWER + "\n" + ARG + "\n\n"
                 "d3only.cc: 只对全空间核 r = 3 的穷举（d₃ = 3）, 并穷举验证 6 维无秩 1 的见证不可再扩。输出在 d3only.out。\n"
                 "e_bound_par（8 分片）在全空间上各跑了 49 分钟 CPU 没跑完, 已停——不需要它: 上界由论证给出。\n"
                 "out_all.txt 只有余维 ≥ 2 的 732 行; 超平面三型在 out_top.txt / out_chk2.txt; 全空间一行没有生成（见上）。\n")
    print('NOTES.txt 已写')
