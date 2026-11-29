#!/usr/bin/env python3
# 记忆同步（M37, F-T6b 完成, 本地提交 fe189d7c 未推送）。DRY=1 只检查锚点。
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


# ---------------------------------------------------------------- 项目记忆
P = 'matrix-rank-proof-line-c.md'
rw(P, [
 ("库内 n = 3 的下界只有展平 r ≥ 9（`TensorRankFlattenGF3`）;",
  "库内 n = 3 的下界: **2026-11-28 起是 ≥ 11**（M37 `TensorRankLower11GF3` ★★ rank-lower-11₃; 此前只有展平 r ≥ 9（`TensorRankFlattenGF3`））;"),
 ("n = 3 不变（库内 r ≥ 9）。", "n = 3 当时不变（库内 r ≥ 9; 2026-11-28 起为 ≥ 11, M37）。"),
 ("**都不改进任何下界**（n = 3 仍是展平 9 + 证书 17）。",
  "**都不改进任何下界**（当时 n = 3 是展平 9 + 证书 17; 2026-11-28 起为 11 + 证书 17, M37）。"),
 ("**下一步 = F-T6b**。",
  "**F-T6b ✅ = M37 `TensorRankLower11GF3.agda`（250 行; 本地提交 `fe189d7c` 未推送; PROVEN §二十七）**: ★★ rank-lower-11₃ / rank-lower-11 / full-le11, ★ Ψ-inj; "
  "检查件 `~/work/checks/CheckTensorRankLower11.agda` exit=0（负对照 chk-flatten-accepts-9: 展平对 9 项分解给 9 ≤ 9; chk-no-9 / chk-no-10: 新界导出 ⊥）; 全量 214 项 OK。"
  "**库内 n = 3 的下界现为 11**（M22 / M24 / Laderman 件的文件头已加追记）。证明主体是生成脚本从 M36 的 Φₕ-inj 逐字抽取（57 行, 4 处替换）, 没抽成公共引理。"
  "不是新的数学: 「鸽笼 + 非零切片至少 3 项」的直接推论; 一般形式 R(⟨n,n,n⟩) ≥ n² + n − 1 [直觉·未验证]。"
  "**下一步（都不改进数字, 等用户定）**: F-T6c `sub-le` + F-T6d `SL-sum-rank`（按需, 只把超平面两型与余维 2 提高 1–2）或 F-T7s forced product 试验田; "
  "F-T8（含强版 F-T7）大且不确定; 全空间更强下界的人证路线只有 C-T3 Bläser 19（用户先前决定不做）。"),
])

# ---------------------------------------------------------------- MEMORY.md 索引
rw('MEMORY.md', [
 ("任务重排 → **下一步 F-T6b 全空间 ≥ 11**（把内核下界 9 → 11）, F-T7 强版并入 F-T8;",
  "**F-T6b ✅ = M37 TensorRankLower11GF3（fe189d7c）: ★★ rank-lower-11₃, 库内 n = 3 的下界从展平 9 提到 11**; F-T7 强版并入 F-T8; "
  "后续（F-T6c / F-T6d / F-T7s）都不改进数字, 等用户定;"),
 ("十二个本地提交（2259f808…6c70645b）未推送", "十三个本地提交（2259f808…fe189d7c）未推送"),
])

# ---------------------------------------------------------------- 坑集
MARK_P = "要与 M36 / 框架同一口径（W = 首因子所在的子空间, V = W^⊥）。`pkill -f` 的模式会匹配到自己所在的 shell 命令行, 用带 `[ ]` 的模式避开。\n"
ADD_P = ("- **（M37, 2026-11-28）从已编译的证明块逐字抽取, 比手抄稳**: 生成脚本从 M36 抽 57 行, 断言「替换命中数」——我数的 3 实为 4（断言拦下）, 注释里的残留也查; "
         "替换后的禁区词表（HT / a₀ / prj / Φ）必须为空。`SL-diff` 的陈述方向是 `SL (A + 2·B) ≡ SL A + 2·SL B`（我记反一次）; "
         "`<⇒≱ {x} {y}` 的第一个参数要 `x < y`: `9 < 11` 是 `≤-step ≤-refl`（= 10 ≤ 11）, `10 < 11` 是 `≤-refl`（= 11 ≤ 11）——首稿我在这里拼了个假证明, 编译前自查才发现; "
         "检查件首稿也要通读一遍再编。改库内模块头的注释后, 那几个模块要重编（接口不变也要编）。后台重任务占满 CPU 时把它的 nice 降到 20 再跑测试。\n")
rw('agda-29-nightly-cubical-pitfalls.md', [], append_after=(MARK_P, ADD_P))
