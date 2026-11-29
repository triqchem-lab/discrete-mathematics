#!/usr/bin/env python3
# 文档同步: PROVEN §二十五 追加 M32; 立项书 5b ③ 标 ✅; 检查件 README 加一行; 记忆同步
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
    "**下一步（F-T5 余下的部分；机制与核对动作见立项书「F-T5 的三小步」）**：5b 余下的两件（上面一行）；5c 对片数归纳做聚合 `Σₜ rk (a t) ≤ N`\n"
    "（拼接引理已入库，还差 `RankF` 与「只改一点的和」的 ℕ 引理）。\n")
NEW_P = (
    "**追加（同日）：M32 `Matrix3Factor23GF3.agda`（248 行；exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）**——主元非零且 det A = 0 ⟹ 至多两片（F-T5b ③）：\n"
    "\n"
    "- ★ **`factor₂₃`**：`A(r,c) ≠ 0`、`det₃ A ≡ T₀` ⟹ `SumOf 2 A`。构造：k i = (1 − δ(r,i))·A(i,c)·a⁻¹，消元块 `blk(p,q) = A(p,q) − k_p·A(r,q)`；\n"
    "  `blk-inv`（p ≠ r 时 blk = a⁻¹·交叉子式）、`det-blk`（2×2 块行列式为零：四项换成 a⁻¹·交叉子式后就是 ★★ `cross-det-0` 乘 (a⁻¹)²）、\n"
    "  `factor₂` 给出 2×2 块的秩一分解、嵌回 3×3（`emb-blk`），最后按 i ≟ r、j ≟ c 三个情形逐项核对（`case-r` / `case-r-c` / `case-ij`）。\n"
    "- 辅助：`dec⊎`（Dec → ⊎）、`δ-pick`（δ 挑选）、`o₀≢` / `o₁≢` / `o₀≢o₁`、`≢→o`（不在 {r} 里的指标是 `o₀ r` 或 `o₁ r`）。\n"
    "- 检查件 `~/work/checks/CheckMatrix3Factor23.agda`（19 条）exit=0：秩 2 的矩阵 R2 在主元 (0,0) 上两片由内核算出——\n"
    "  (1,0,1) ⊗ (1,0,0) 与 (0,1,1) ⊗ (0,1,0)，合起来逐项等于 R2（我第一版把第一片的左向量写成 e₀，是检查件抓到的：它是 e₀ + k）；\n"
    "  主元在 (0,1) 的秩一例子；负对照：单位阵只差 det = 0 这一个前提。测试并入 `test_oracle_matrix_rank3_gf3.py`（共 19 项）。\n"
    "\n"
    "**诚实边界**：没有定义「秩」，不改进任何下界；`factor₂₃` 不分辨秩 1 与秩 2。5b 余下：搜索（找主元、分辨秩 1 与 2）与秩记录 `RankF`。\n"
    "\n"
    "**新坑（这一块，四条都实测过）**：\n"
    "\n"
    "- **with 抽象跑不完**：在带一大块 where 的定义里写 `emb-blk i j i≢r j≢c with ≢→o i r i≢r | ≢→o j c j≢c`（再 `... | inj₁ refl | inj₁ refl = …`），\n"
    "  检查器 10 分钟不出结果（内存 1.5 GB）。被抽象的项的类型里含着 i、j，with 把它们换成新的元变量。改成把 ⊎ 当参数传给辅助函数 `go`、在 `go` 里匹配，\n"
    "  同一个文件 2 秒编完。`isSum₂` 里的 `with i ≟ r` 顺手也换成了 `dec⊎ (i ≟ r)` + 辅助函数（没有单独验证它是否也慢）。\n"
    "- **Trit 运算对中性参数的归约**（一条一个文件测的）：只有 `T₀ ⊕ x` 是定义等价；`x ⊕ T₀`、`T₀ ⊗ x`、`T₁ ⊗ x`、`x ⊗ T₀` 都不是，\n"
    "  一律显式用 `⊕-identityʳ` / `⊗-zeroˡ` / `⊗-identityˡ` / `⊗-zeroʳ`。`sumFin {2} g` 展开成 `g 0 ⊕ (g 1 ⊕ T₀)`，陈述的括号要照这个写。\n"
    "- **二分时「快」不等于「对」**：截断的草稿副本因为引用了被截掉的名字而早早报错退出，看起来只有 2 秒；必须确认唯一的报错就是预期的那条（缺字段）。\n"
    "  另：一个探针文件里第一条错之后其余的没有报出来，我把它们当成了通过——判定「是否定义等价」要一条一个文件。\n"
    "- `o₀≢ o₁≢ : ∀ r → o₀ r ≢ r` 给两个名字同一个类型（第二个错了）；类型不同就要分开写签名。\n"
    "\n"
    "**下一步（F-T5 余下的部分；机制与核对动作见立项书「F-T5 的三小步」）**：5b 余下：搜索与秩记录 `RankF`（rk / upper / lower），\n"
    "并在内核里对 Laderman 23 个首因子算 rk；5c 对片数归纳做聚合 `Σₜ rk (a t) ≤ N`（拼接引理已入库，还差 `RankF` 与「只改一点的和」的 ℕ 引理）。\n")

# ---------------------------------------------------------------- 立项书
OLD_L1 = "  ③ 消元块 `B′ = a⁻¹·xminor` 的装配（`factor₂₃`：主元非零 + det A = 0 ⟹ `SumOf 2 A`，用 ★★ `cross-det-0`）；④ 搜索与 `RankF`；\n"
NEW_L1 = ("  ③ 消元块 `B′ = a⁻¹·xminor` 的装配——**✅ 已入库**：M32 `Matrix3Factor23GF3.agda`（248 行；★ `factor₂₃`：主元非零 + det A = 0 ⟹ `SumOf 2 A`；\n"
          "     检查件里两片由内核算出；PROVEN §二十五追加）；④ 搜索与 `RankF`；\n")
OLD_L2 = "  ⑤ 在内核里对 Laderman 23 个首因子算 `rk (rankF (raL t))`，应得 17 / 4 / 2。③–⑤ 未做。"
NEW_L2 = "  ⑤ 在内核里对 Laderman 23 个首因子算 `rk (rankF (raL t))`，应得 17 / 4 / 2。④–⑤ 未做。"
OLD_L3 = "5b ② ✅ = M31 `Matrix3Factor2GF3.agda`（★ factor₂ / factor₁）; "
NEW_L3 = OLD_L3 + "5b ③ ✅ = M32 `Matrix3Factor23GF3.agda`（★ factor₂₃）; "
OLD_L4 = "→ F-T5b（秩函数 + 上界一侧; ① ✅ M30 第二块, ② ✅ M31）→"
NEW_L4 = "→ F-T5b（秩函数 + 上界一侧; ① ✅ M30 第二块, ② ✅ M31, ③ ✅ M32）→"

rw(os.path.join(ROOT, 'PROVEN.md'), [(OLD_P, NEW_P)])
rw(os.path.join(ROOT, 'docs/plan/matrix-rank-line-plan.md'), [(OLD_L1, NEW_L1), (OLD_L2, NEW_L2), (OLD_L3, NEW_L3), (OLD_L4, NEW_L4)])

OLD_R = ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3Factor2.agda   "
         "# PROVEN §二十五 追加 (M31 factor₂ / factor₁)\n")
NEW_R = OLD_R + ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3Factor23.agda  "
                 "# PROVEN §二十五 追加 (M32 factor₂₃)\n")
rw('/Users/zesheng/work/checks/README.txt', [(OLD_R, NEW_R)])

# ---------------------------------------------------------------- 记忆: 项目
OLD_M1 = "Jacobian/LinearAlgebra.no-zero-divisor）**;"
NEW_M1 = (OLD_M1 + " **5b ③ ✅ = M32 `Matrix3Factor23GF3.agda`（248 行; ★ factor₂₃ : 主元非零 + det A = 0 ⟹ SumOf 2 A; "
          "k i = (1 − δ(r,i))·A(i,c)·a⁻¹, 消元块 = a⁻¹·交叉子式, 用 ★★ cross-det-0 + factor₂ + 嵌回; 三个情形 i ≟ r × j ≟ c 的等式要照 sumFin {2} 的展开形状写; "
          "情形分解不用 with 而是把 ⊎ 传给辅助函数 go）**;")
OLD_M2 = ("下一步是 5b 余下三件（立项书 ③–⑤）: factor₂₃（主元非零 + det A = 0 ⟹ SumOf 2 A; k_p = A(p,c)·a⁻¹ 按 `i ≟ r` 定义, 片₀ = (δc r + k) ⊗ row_r(A), "
          "片₁ = factor₂ 给的 2×2 块嵌到 (o r, o c) 上; 消元块 blk i j ≡ a⁻¹·xminor A r c i j 用 ⊗-inv-cancel; 四个情形 i ≟ r × j ≟ c）、")
NEW_M2 = "下一步是 5b 余下两件（立项书 ④–⑤）: "
rw(os.path.join(MEM, 'matrix-rank-proof-line-c.md'), [(OLD_M1, NEW_M1), (OLD_M2, NEW_M2)])

OLD_I = "M31 Matrix3Factor2 ★factor₂/★factor₁ —— 本地提交均未推送（用户认可改计划: 「就行」）;"
NEW_I = "M31 Matrix3Factor2 ★factor₂/★factor₁, M32 Matrix3Factor23 ★factor₂₃（主元非零 + det=0 ⟹ 两片）—— 本地提交均未推送（用户认可改计划: 「就行」）; ★★ with 抽象跑不完、Trit 归约事实见坑集 #14;"
rw(os.path.join(MEM, 'MEMORY.md'), [(OLD_I, NEW_I)])

# ---------------------------------------------------------------- 记忆: 坑集
OLD_K = "- 写文件连出两次「半截草稿」（检查件、测试文件）"
NEW_K = (
    "- **★★ with 抽象跑不完（M32 实测）**: 在带一大块 where 的定义里 `f i j h1 h2 with (g i r h1) | (g j c h2)`（⊎ 的类型里含 i、j）再 `... | inj₁ refl | inj₁ refl = …`, "
    "检查器 10 分钟不出结果（RSS 1.5 GB）。改成把 ⊎ 当参数传给辅助函数 go、在 go 的子句里匹配: 同一文件 2 秒。**情形分解优先用「参数 + 辅助函数匹配」, 不用 with**。"
    "macOS 没有 `timeout`, 用 `perl -e 'alarm N; exec @ARGV' agda …` 限时。\n"
    "- **Trit 运算对中性参数的归约（一条一个文件测）**: 只有 `T₀ ⊕ x` 定义等价; `x ⊕ T₀`、`T₀ ⊗ x`、`T₁ ⊗ x`、`x ⊗ T₀` 都不归约, 显式用引理。"
    "⚠ 一个探针文件里第一条错之后其余的没报出来, 我曾把 r2–r6 当成通过。\n"
    "- `sumFin {2} g` 展开成 `g 0 ⊕ (g 1 ⊕ T₀)`: 陈述的括号照这个写（`(P ⊕ Q) ⊕ T₀` 对不上）。\n"
    "- **二分时「快」不等于「对」**: 截断的草稿因引用被截掉的名字而早退, 只报 2 秒; 要确认唯一的报错是预期那条。\n"
    "- `o₀≢ o₁≢ : ∀ r → o₀ r ≢ r` 给两个名字同一个类型; 类型不同就分开写签名。"
    + OLD_K)
rw(os.path.join(MEM, 'agda-29-nightly-cubical-pitfalls.md'), [(OLD_K, NEW_K)])
