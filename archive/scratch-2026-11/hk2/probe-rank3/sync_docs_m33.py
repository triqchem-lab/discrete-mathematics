#!/usr/bin/env python3
# 文档同步: PROVEN §二十五 追加 M33; 立项书 5b ④ 标 ✅（5b 完成）; 检查件 README 加一行; 记忆同步
import os

DRY = os.environ.get('DRY') == '1'      # DRY=1: 只检查每个 old 串是否恰出现一次, 不写文件

ROOT = '/Users/zesheng/work/discrete-mathematics'
MEM = '/Users/zesheng/.zcode/cli/memories/projects/discrete-mathematics-5a211bdbb803d7ed/memory'


def rw(path, pairs):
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
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(s)
    print('%s: %d → %d 字节' % (os.path.basename(path), n0, len(s.encode('utf-8'))))


# ---------------------------------------------------------------- PROVEN
OLD_P = (
    "**下一步（F-T5 余下的部分；机制与核对动作见立项书「F-T5 的三小步」）**：5b 余下：搜索与秩记录 `RankF`（rk / upper / lower），\n"
    "并在内核里对 Laderman 23 个首因子算 rk；5c 对片数归纳做聚合 `Σₜ rk (a t) ≤ N`（拼接引理已入库，还差 `RankF` 与「只改一点的和」的 ℕ 引理）。\n")
NEW_P = (
    "**追加（同日）：M33 `Matrix3RankGF3.agda`（185 行；exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）**——3×3 矩阵的秩，写成「计算 + 证据」的记录（F-T5b ④；**5b 至此完成**）：\n"
    "\n"
    "- 记录 **`RankF A`**：`rk : ℕ`、`upper : SumOf rk A`（能用 rk 片拼成）、`lower : ∀ k → SumOf k A → rk ≤ k`（用更少的片拼不成）。\n"
    "  这里的「秩」就是「能写成的秩一片数的最小值」；没有另立数值定义再去证引理。\n"
    "- ★★ **`rankF : ∀ A → RankF A`**，三步搜索（Dec 与 ⊎ 当参数传给辅助函数，不用 with）：det ≠ 0 ⟹ rk = 3（列分解 `col-decomp₃`）；\n"
    "  否则找非零元 (r, c)，找不到 ⟹ rk = 0；以 (r, c) 为主元看 9 个交叉子式，全为零 ⟹ rk = 1（`factor₁`），否则 rk = 2（`factor₂₃`）。\n"
    "  下界一侧用的都是已入库的定理：`lower3`（至多两片 ⟹ det = 0）、`lower2`（至多一片 ⟹ 全部二阶子式为零，而交叉子式就是二阶子式）、`lower1`（零片 ⟹ 矩阵为零）。\n"
    "- 辅助：`≮→≥`（¬(k < n) ⟹ n ≤ k，库内与 stdlib 都没有这个方向）、`≤0→≡0`、`nz?`、`≢-no`、`find₁` / `find₂`、`col-sum₃`。\n"
    "- 检查件 `~/work/checks/CheckMatrix3Rank.agda` exit=0（43 条）：零矩阵 / 秩一 / 秩二 / 单位阵的秩为 0 / 1 / 2 / 3；秩一矩阵那一片的左右向量恰是原向量；\n"
    "  负对照（`lower` 用起来）：秩二矩阵不是一片、单位阵不是两片也不是零片；**Laderman 23 个首因子**：第 4、14 项秩为 3，第 6、11、15、16 项秩为 2，\n"
    "  其余 17 项逐项秩为 1，秩的和 = 31——全部由内核计算。测试并入 `test_oracle_matrix_rank3_gf3.py`（共 20 项）。\n"
    "\n"
    "**诚实边界**：没有「Σ 秩 ≤ 片数」（5c）；没有证「秩 = 行空间维数」「秩在行变换下不变」这类等价刻画；不改进任何下界。\n"
    "「Laderman 分解的 Δ = 4」还差最后一步：把 M28 的 31 片与 Σ 秩 = 31 用 5c 接起来。\n"
    "\n"
    "**新坑（这一块）**：`n ≢ T₀` 的否定形式是 `¬ (x ≢ T₀)`, 用它证 `x ≡ T₀` 时传入的是「荒谬函数」`λ ()` 而不是 `refl`；\n"
    "`1 ≤ 0` 的荒谬子句是 `()`（整体就是空类型），不是 `(s≤s ())`；`sumFin-δ` 的形状是 Σⱼ δ(i,j)·f(j) = f(i)（δ 的目标指标在后），右因子取 `λ k j → δc j k` 就正好对上；\n"
    "数字字面量在这里被当成 ℕ 而不是 `Fin 23`（`using (Fin)` 没把 Number 实例带进来），要写 fsuc 链——\n"
    "我用脚本生成链时写成了 `fsuc ((((fzero))))`（加了冗余括号的第 1 项），内核算出「第 4 项的秩 = 1」，与 oracle 的 3 不符；\n"
    "对着 Agda 表与 oracle 的矩阵逐项核对后确认是生成脚本的错（两边矩阵相同、行列式都非零）。**数值结论先核对输入再怀疑内核**。\n"
    "通用名 `col-decomp` / `col-sum` 与别处同名不同型（查重报出），加了下标 ₃。\n"
    "\n"
    "**下一步**：5c 聚合 `Pieces 3 N r a ⟹ Σₜ rk (a t) ≤ N`（拼接引理 ★ `sumOf-++` 与 `RankF` 都已入库，还差「只改一点的和」的 ℕ 引理），\n"
    "之后「Laderman 分解的 Δ = 4」与「真实分解的 Σ 秩 ≥ 27」才从 oracle 事实变成内核定理。\n")

# ---------------------------------------------------------------- 立项书
OLD_L1 = "  ⑤ 在内核里对 Laderman 23 个首因子算 `rk (rankF (raL t))`，应得 17 / 4 / 2。④–⑤ 未做。"
NEW_L1 = ("  ⑤ 在内核里对 Laderman 23 个首因子算 `rk (rankF (raL t))`，应得 17 / 4 / 2。\n"
          "  **④–⑤ ✅**：M33 `Matrix3RankGF3.agda`（185 行；记录 `RankF`：rk / upper / lower；★★ `rankF : ∀ A → RankF A`；PROVEN §二十五追加）；\n"
          "  检查件里内核算出 17 / 4 / 2、Σ 秩 = 31。**5b 至此完成**（M30 第二块 + M31 + M32 + M33）。")
OLD_L2 = "**5b / 5c 未做**（"
NEW_L2 = "**5b ✅ / 5c 未做**（"
OLD_L3 = "5b ③ ✅ = M32 `Matrix3Factor23GF3.agda`（★ factor₂₃）; "
NEW_L3 = OLD_L3 + "5b ④ ✅ = M33 `Matrix3RankGF3.agda`（★★ rankF）; "
OLD_L4 = "→ F-T5b（秩函数 + 上界一侧; ① ✅ M30 第二块, ② ✅ M31, ③ ✅ M32）→"
NEW_L4 = "→ F-T5b ✅（秩函数 + 上界一侧: ① M30 第二块, ② M31, ③ M32, ④ M33）→"
OLD_L5 = "**5b 秩函数 + 上界一侧**（未做；估计中等偏大，300–450 行 [估计，未验证]）。机制："
NEW_L5 = "**5b 秩函数 + 上界一侧 ✅**（M30 第二块 + M31 + M32 + M33，四件共约 800 行；原先估 300–450 行，估少了）。机制（已实现）："

rw(os.path.join(ROOT, 'PROVEN.md'), [(OLD_P, NEW_P)])
rw(os.path.join(ROOT, 'docs/plan/matrix-rank-line-plan.md'), [(OLD_L1, NEW_L1), (OLD_L2, NEW_L2), (OLD_L3, NEW_L3), (OLD_L4, NEW_L4), (OLD_L5, NEW_L5)])

OLD_R = ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3Factor23.agda  "
         "# PROVEN §二十五 追加 (M32 factor₂₃)\n")
NEW_R = OLD_R + ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3Rank.agda      "
                 "# PROVEN §二十五 追加 (M33 RankF / rankF; Laderman 17/4/2, Σ = 31)\n")
rw('/Users/zesheng/work/checks/README.txt', [(OLD_R, NEW_R)])

# ---------------------------------------------------------------- 记忆: 项目
OLD_M1 = "情形分解不用 with 而是把 ⊎ 传给辅助函数 go）**;"
NEW_M1 = (OLD_M1 + " **5b ④ ✅ = M33 `Matrix3RankGF3.agda`（185 行; 记录 RankF: rk / upper : SumOf rk A / lower : ∀ k → SumOf k A → rk ≤ k; "
          "★★ rankF : ∀ A → RankF A, 三步搜索 det≠0→3 / 找非零主元 / 主元的 9 个交叉子式全零→1 否则→2; 检查件 CheckMatrix3Rank 里内核算出 Laderman 23 个首因子 17/4/2、Σ rk = 31）**; "
          "**5b 至此完成**;")
OLD_M2 = "下一步是 5b 余下两件（立项书 ④–⑤）: "
NEW_M2 = "下一步是 5c（立项书 F-T5c; 拼接引理 sumOf-++ 与 RankF 都已入库, 只差「只改一点的和」的 ℕ 引理与对片数 N 的归纳）: "
rw(os.path.join(MEM, 'matrix-rank-proof-line-c.md'), [(OLD_M1, NEW_M1), (OLD_M2, NEW_M2)])

OLD_I = "M32 Matrix3Factor23 ★factor₂₃（主元非零 + det=0 ⟹ 两片）—— 本地提交均未推送（用户认可改计划: 「就行」）;"
NEW_I = ("M32 Matrix3Factor23 ★factor₂₃（主元非零 + det=0 ⟹ 两片）, M33 Matrix3Rank RankF + ★★ rankF（5b 完成; 内核算出 Laderman 17/4/2, Σ rk = 31）"
         "—— 本地提交均未推送（用户认可改计划: 「就行」）; 下一步 5c 聚合;")
rw(os.path.join(MEM, 'MEMORY.md'), [(OLD_I, NEW_I)])

# ---------------------------------------------------------------- 记忆: 坑集
OLD_K = "- 写文件连出两次「半截草稿」（检查件、测试文件）"
NEW_K = (
    "- （M33）`n : ¬ (x ≢ T₀)` 配 `⊥-elim` 时传 `n (λ ())` 不是 `n refl`; `1 ≤ 0` 的荒谬子句是 `()`; `sumFin-δ` 是 Σⱼ δ(i,j)·f(j) = f(i)（δ 目标指标在后）; "
    "数字字面量在检查件里被当成 ℕ 而非 `Fin 23`, 要写 fsuc 链; **脚本生成 fsuc 链时我写成 `fsuc ((((fzero))))`（= 第 1 项）, 内核「算错」其实是输入错——数值结论先核对输入再怀疑内核**。\n"
    + OLD_K)
rw(os.path.join(MEM, 'agda-29-nightly-cubical-pitfalls.md'), [(OLD_K, NEW_K)])
