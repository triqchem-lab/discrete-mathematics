#!/usr/bin/env python3
# 文档同步（M37, F-T6b 全空间下界 11）: PROVEN 新增 §二十七 + §二十六 追记 / 立项书 F-T6b ✅ 与推荐顺序 / 检查件 README。
# NT = 全量测试的项数（从日志读, 不手填）。DRY=1 只检查锚点。
import os
import re

DRY = os.environ.get('DRY') == '1'
ROOT = '/Users/zesheng/work/discrete-mathematics'
LOG = '/tmp/hk2/probe-rank3/full_test_m37.log'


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
        tail, text = append
        assert s.rstrip('\n').endswith(tail), 'PROVEN 末尾不是预期的那一句'
        s = s.rstrip('\n') + '\n\n' + text.rstrip('\n') + '\n'
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(s)
    print('%s: %d → %d 字节' % (os.path.basename(path), n0, len(s.encode('utf-8'))))


# ---- 全量测试的项数与结论 ----
log = open(LOG, encoding='utf-8').read() if os.path.exists(LOG) else ''
m = re.search(r'^Ran (\d+) tests in ([0-9.]+)s\s*\n\s*\n(OK \((?:skipped=\d+)?\)|FAILED.*)$', log, re.M)
DONE = ('exit=' in log) and m is not None
if DONE:
    NT, TSEC, RES = m.group(1), m.group(2), m.group(3)
    assert RES.startswith('OK') and log.rstrip().endswith('exit=0'), RES
    print('全量测试: %s 项, %s 秒, %s' % (NT, TSEC, RES))
else:
    NT, TSEC, RES = '（待填）', '（待填）', '（待填）'
    print('全量测试还没跑完')

SEC = r'''## 二十七、矩阵乘法指数线 M37——全空间下界 11：GF(3) 上 ⟨3,3,3⟩ 的秩至少 11（`TensorRankLower11GF3.agda`，250 行，2026-11-28 登记；立项书 F-T6b）

**结果**：★★ `rank-lower-11₃ : ∀ r → RankLE₃ 3 r → 11 ≤ r`（RankLE 的写法是 ★★ `rank-lower-11`）。
库内 n = 3 的下界此前只有展平的 9（`TensorRankFlattenGF3.rank-lower`）。**这是库内第一次把 ⟨3,3,3⟩ 的下界数字往上提。**
此前各节与几个模块头里「n = 3 的下界仍是展平 9」的句子自本节起过时（M22 / M24 / Laderman 件的文件头已加追记）。
仍然远非最优：工程证书 17（§二十一）、Bläser 19（库内只有陈述层 `bläser₃-boundary`）。

**做法**（F-T7 前置分析里认定的「顺手可拿」，M36 的鸽笼论证取 U = 全空间；0 postulate / 0 REWRITE 规则 / 0 洞）：
- `FT ν y z = SL ν y z`（M36 的切片张量去掉投影）。0、1 项分解不存在（`full-zero`、`full-one`：至多一项的双线性型是两个秩一项之和，
  ★ `SL-not-2` 给出基矩阵恒零，矛盾）。
- k = j + 2 项分解：Ψ(ν) = 第 2 项起的 j 个系数。★ `Ψ-inj`：系数相同 ⟹ 差分只剩前两项，是两个秩一项之和，由 ★ `SL-not-2` 差为零。
  鸽笼 3⁹ ≤ 3ʲ（`full-ge9`：9 ≤ j）⟹ k ≥ 11（★★ `full-le11`）。不需要投影，也不需要主元坐标。
- 搬回 `mm 3`：★ `rank-slice`（M36）沿恒等映射缩合，再 `rank-cong`。
- 相容性：`check-lower-laderman-11 : 11 ≤ 23`；`bläser₃→11`（Bläser 的界蕴含这一条，说明陈述没有写反）。

**核对**：
- 检查件 `~/work/checks/CheckTensorRankLower11.agda`（exit=0）：主签名重述；Laderman 上 11 ≤ 23；
  **负对照**：`chk-flatten-accepts-9 : RankLE₃ 3 9 → 9 ≤ 9`（展平下界对「9 项分解」毫无异议）与 `chk-no-9 : RankLE₃ 3 9 → ⊥`、
  `chk-no-10 : RankLE₃ 3 10 → ⊥`（新界说它不存在）；`chk-11→flatten`（新界蕴含展平）。
- 数值内容就是 M36 oracle 的乙（全部 19683 个矩阵上切片的秩 = 3·rank(A)，非零 A 的切片秩 ≥ 3）。本件没有新 oracle。
- 测试 `test_oracle_matrix_hyperplane_gf3.py` 加了 1 项（共 10 项）。全量 NT 项，TSEC 秒，RES。
- 查重：无重复签名。

**诚实边界**：
- 11 不是新的数学：这是「鸽笼 + 非零切片至少 3 项」在 n = 3 的直接推论。
  一般形式 R(⟨n,n,n⟩) ≥ n² + n − 1 [直觉·未验证：一般 n 没有进内核，库内只有 n = 3 的实例]。
- 初等机制在 3×3 上的天花板就是 11（立项书「F-T7 的前置分析」）；再往上要靠带重数的代换，或 Bläser 的方法（C-T3，未做）。
- 与 M36 是同一机制的两个实例：证明主体是照抄改写的（生成脚本从 M36 逐字抽取 57 行，只做 4 处替换），没有抽成公共引理。
- 对 F-T7 强版（并入 F-T8）没有帮助。

**新坑（这一块）**：
- `SL-diff` 的方向我记反了一次（它的陈述本身就是 `SL (A + 2·B) ≡ SL A + 2·SL B`）；手写尾段里一处括号错位（把 `i` 括进了函数参数里）。都是一次改对。
- 生成脚本的三处自检断言（抽取块里 `HT` 出现 4 次而不是我数的 3 次、注释里残留的 `HT`、引号）各拦下一次错。
- 检查件首稿里 `<⇒≱` 的第一个参数我胡乱拼了一个「证明」（`≤-refl , m≤m+n 1 1`），编译前自查发现并重写：
  `9 < 11` 是 `≤-step ≤-refl`（即 10 ≤ 11），`10 < 11` 是 `≤-refl`（即 11 ≤ 11）。

**它不改进什么**：相对库外没有超过任何已知的界；只是把库内下界从 9 提到 11。
**下一步**：按立项书重排后的顺序——F-T6c `sub-le`、F-T6d `SL-sum-rank`（按需）、F-T7s 试验田；都不改进内核下界数字。
'''.replace('NT', NT).replace('TSEC', TSEC).replace('RES', RES)

# ---------------------------------------------------------------- PROVEN
OLD_P26 = ("- 不改进任何下界数字（n = 3 仍是展平 9 + 工程证书 17）。这只是第一条带具体下界的容量约束进了内核。\n")
NEW_P26 = ("- 不改进任何下界数字（当时 n = 3 是展平 9 + 工程证书 17；追记：全空间 ≥ 11 已由 M37 进内核，见 §二十七）。"
           "这只是第一条带具体下界的容量约束进了内核。\n")
TAIL_P = "**它不改进什么**：没有新的下界数字；F-T6 的结论（N + 10 ≤ r）对库内已知的分解（Laderman）只给出 N ≤ 13。"

# ---------------------------------------------------------------- 立项书
OLD_R1 = (" | M36 | 未做。小（估 150–250 行 [估计]）。**会改进内核下界数字**：n = 3 从展平 9（`rank-lower`）到 11。")
NEW_R1 = (" | M36 | ✅ **M37** `TensorRankLower11GF3.agda`（250 行，PROVEN §二十七，本地提交未推送）：★★ `rank-lower-11₃`。"
          "**内核下界数字改进**：n = 3 从展平 9（`rank-lower`）到 11。实际 250 行，估 150–250 行，估对了。")
OLD_R2 = ("这是 F-T6 的机制顺手就能拿到的确定数字 → **F-T6b**。")
NEW_R2 = ("这是 F-T6 的机制顺手就能拿到的确定数字 → **F-T6b ✅ = M37**（`TensorRankLower11GF3.agda`，PROVEN §二十七）。")
OLD_R3 = ("→ **F-T6b 全空间 ≥ 11**（快；把 n = 3 的内核下界从 9 提到 11）")
NEW_R3 = ("→ **F-T6b ✅（M37：全空间 ≥ 11，n = 3 的内核下界从 9 提到 11）**")
OLD_R4 = ("F-T6b 做成之前，n = 3 的内核下界仍是展平 9 + 工程证书 17；域泛型已知 19 在内核里只有陈述层 `bläser₃-boundary`。"
          "除 F-T6b 外，上面的每一步都不改进内核下界数字。\n")
NEW_R4 = ("n = 3 的内核下界现为 11（M37）+ 工程证书 17；域泛型已知 19 在内核里只有陈述层 `bläser₃-boundary`。"
          "F-T6b 之后，上面的每一步都不改进内核下界数字。\n")

# ---------------------------------------------------------------- 检查件 README
OLD_M = ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3Hyperplane.agda   "
         "# PROVEN §二十六 追加 (M36 直线容量: Laderman 上 N = 1, 1 + 10 ≤ 23; 离线 N = 0; 9 项 → ⊥)\n")
NEW_M = OLD_M + ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckTensorRankLower11.agda   "
                 "# PROVEN §二十七 追加 (M37 全空间下界 11: Laderman 11 ≤ 23; 展平对 9 项无异议而新界导出矛盾)\n")

if not DRY:
    assert DONE, '全量测试还没跑完, 不写文档'
rw(os.path.join(ROOT, 'PROVEN.md'), [(OLD_P26, NEW_P26)], append=(TAIL_P, SEC))
rw(os.path.join(ROOT, 'docs/plan/matrix-rank-line-plan.md'), [(OLD_R1, NEW_R1), (OLD_R2, NEW_R2), (OLD_R3, NEW_R3), (OLD_R4, NEW_R4)])
rw('/Users/zesheng/work/checks/README.txt', [(OLD_M, NEW_M)])
