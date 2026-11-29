#!/usr/bin/env python3
# 文档同步: PROVEN §二十五 追加 M31; 立项书 5b ② 标 ✅; 检查件 README 加一行; 记忆同步
import os

ROOT = '/Users/zesheng/work/discrete-mathematics'
MEM = '/Users/zesheng/.zcode/cli/memories/projects/discrete-mathematics-5a211bdbb803d7ed/memory'


DRY = os.environ.get('DRY') == '1'      # DRY=1: 只检查每个 old 串是否恰出现一次, 不写文件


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
    "**下一步（F-T5 余下的部分；机制与核对动作见立项书「F-T5 的三小步」）**：5b 余下的三件（上面一行）；5c 对片数归纳做聚合 `Σₜ rk (a t) ≤ N`\n"
    "（拼接引理已入库，还差 `RankF` 与「只改一点的和」的 ℕ 引理）。\n")
NEW_P = (
    "**追加（同日）：M31 `Matrix3Factor2GF3.agda`（152 行；exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）**——两个闭式分解（F-T5b ②）：\n"
    "\n"
    "- 带逆元的小引理：`⊗-inv-cancel`（a·(x·a⁻¹) = x）、`⊗-invʳ`（a·a⁻¹ = 1）；`⊖-zero→≡`（X − Y = 0 ⟹ X = Y）、`neg-zero→zero`。\n"
    "- ★ **`factor₂`**：2×2 奇异矩阵 [[x, y], [z, w]] 是秩一的——x ≠ 0 时取 (x, z) ⊗ (1, y·x⁻¹)；x = 0 时 y·z = 0，"
    "第一列全零取 (y, w) ⊗ (0, 1)，第一行全零取 (0, 1) ⊗ (z, w)。\n"
    "- ★ **`factor₁`**：A(r,c) ≠ 0 且以 (r,c) 为主元的交叉子式全零 ⟹ `SumOf 1 A`（A = col_c(A) ⊗ (a⁻¹·row_r(A))）。\n"
    "- 同日给 `Matrix3CrossGF3.agda` 补两条读法：`xminor-minor`（交叉子式就是二阶子式 `minor₂ A r p c q`）、`xminor-rank₁`"
    "（秩一矩阵的交叉子式全为零；由 M29 的 `minor₂-rank₁`）。\n"
    "- 检查件 `~/work/checks/CheckMatrix3Factor2.agda`（17 条）exit=0：`factor₂` 三种情形各一个具体矩阵、读出的 (u₀, u₁, v₀, v₁) 由内核计算；"
    "`factor₁` 在 u ⊗ v 上的左右向量恰是 u、v；补零片后 `det-sumOf≤2` 用得上；负对照：单位阵不满足 `factor₁` 的前提。"
    "测试并入 `test_oracle_matrix_rank3_gf3.py`（共 18 项）。\n"
    "\n"
    "**诚实边界**：没有定义「秩」，不改进任何下界。5b 余下：`factor₂₃`（主元非零 + det A = 0 ⟹ `SumOf 2 A`：消元块 B′ = a⁻¹·xminor，用 `cross-det-0`）、"
    "搜索（`find₁` / `find₂`）与秩记录 `RankF`。\n"
    "\n"
    "新坑（这一块）：`TritSolver.solve n` 的 n 必须等于 λ 的绑定符个数（少写一个时报的类型看不出是这个原因）；"
    "`x ≟ T₀` 的 `yes refl` 分支里 x 已被替换，别的假设的类型随之归约；"
    "构造子的名字没导入时（`T₂`）它会被当成模式变量，警告名是 `PatternShadowsConstructor`——名字叫「遮蔽」，其实是没导入；"
    "`_,_` 是右结合，`(a , b , c , d)` 就是 `(a , (b , (c , d)))`，写成 `((a , b) , (c , d))` 类型对不上。\n"
    "\n"
    "**下一步（F-T5 余下的部分；机制与核对动作见立项书「F-T5 的三小步」）**：5b 余下的两件（上面一行）；5c 对片数归纳做聚合 `Σₜ rk (a t) ≤ N`\n"
    "（拼接引理已入库，还差 `RankF` 与「只改一点的和」的 ℕ 引理）。\n")

# ---------------------------------------------------------------- 立项书
OLD_L1 = (
    "  ② 2×2 奇异矩阵的秩一分解按「x ≠ 0 / 第一列全零 / 第一行全零」三种情形写；③ 消元块 `B′ = a⁻¹·xminor` 的装配；④ 搜索与 `RankF`；\n"
    "  ⑤ 在内核里对 Laderman 23 个首因子算 `rk (rankF (raL t))`，应得 17 / 4 / 2。②–⑤ 未做。")
NEW_L1 = (
    "  ② 2×2 奇异矩阵的秩一分解按「x ≠ 0 / 第一列全零 / 第一行全零」三种情形写——**✅ 已入库**：M31 `Matrix3Factor2GF3.agda`"
    "（152 行；★ `factor₂`，同件 ★ `factor₁`：主元非零 + 交叉子式全零 ⟹ `SumOf 1 A`）；\n"
    "  ③ 消元块 `B′ = a⁻¹·xminor` 的装配（`factor₂₃`：主元非零 + det A = 0 ⟹ `SumOf 2 A`，用 ★★ `cross-det-0`）；④ 搜索与 `RankF`；\n"
    "  ⑤ 在内核里对 Laderman 23 个首因子算 `rk (rankF (raL t))`，应得 17 / 4 / 2。③–⑤ 未做。")
OLD_L2 = "5b 第一小步 ✅ = M30 第二块 `Matrix3CrossGF3.agda`（九条带符号恒等式 + ★★ cross-det-0）; "
NEW_L2 = ("5b ① ✅ = M30 第二块 `Matrix3CrossGF3.agda`（九条带符号恒等式 + ★★ cross-det-0）; "
          "5b ② ✅ = M31 `Matrix3Factor2GF3.agda`（★ factor₂ / factor₁）; ")
OLD_L3 = "→ F-T5b（秩函数 + 上界一侧; 第一小步 ✅ M30 第二块）→"
NEW_L3 = "→ F-T5b（秩函数 + 上界一侧; ① ✅ M30 第二块, ② ✅ M31）→"

rw(os.path.join(ROOT, 'PROVEN.md'), [(OLD_P, NEW_P)])
rw(os.path.join(ROOT, 'docs/plan/matrix-rank-line-plan.md'), [(OLD_L1, NEW_L1), (OLD_L2, NEW_L2), (OLD_L3, NEW_L3)])

OLD_R = ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3Cross.agda     "
         "# PROVEN §二十五 追加 (M30 第二块 交叉子式 / 带符号行列式恒等式)\n")
NEW_R = OLD_R + ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3Factor2.agda   "
                 "# PROVEN §二十五 追加 (M31 factor₂ / factor₁)\n")
rw('/Users/zesheng/work/checks/README.txt', [(OLD_R, NEW_R)])

# ---------------------------------------------------------------- 记忆
OLD_M1 = "检查件里用可逆矩阵在 (0,1) 位置给出符号的内核对照: 右边 T₂, 声称 T₁ 推出 ⊥）**;"
NEW_M1 = ("检查件里用可逆矩阵在 (0,1) 位置给出符号的内核对照: 右边 T₂, 声称 T₁ 推出 ⊥; "
          "同件补了 `xminor-minor`（交叉子式 = minor₂ A r p c q）与 `xminor-rank₁`）**; "
          "**5b ② ✅ = M31 `Matrix3Factor2GF3.agda`（152 行; ★ factor₂: 2×2 奇异 ⟹ 秩一, 三种情形; "
          "★ factor₁: 主元非零 + 交叉子式全零 ⟹ SumOf 1 A; 小引理 ⊗-inv-cancel / ⊖-zero→≡; 复用 GF3RowOps.inv3 / p-scale-cancel、"
          "Jacobian/LinearAlgebra.no-zero-divisor）**;")
OLD_M2 = ("本地有五个提交未推送（2259f808 M28 / 158c87f1 M29 / 2783f7d8 5b 预核对 / 9b52938c M30 第一块 / c1a03c5d M30 第二块）, 工作区干净, "
          "全量测试 199 项 OK。下一步是 5b 余下四件（立项书 ②–⑤）: 2×2 奇异矩阵的秩一分解（三种情形: x ≠ 0 / 第一列全零 / 第一行全零; "
          "库内有 `Jacobian/LinearAlgebra.no-zero-divisor`、`GF3RowOps.inv3`/`p-scale-cancel`）、消元块 B′ = a⁻¹·xminor 的装配（用 ★★ cross-det-0）、"
          "搜索（find₂: 先找第一个非零元, 再看主元的 9 个交叉子式）与 RankF（rk + upper + lower）, 最后对 Laderman 23 个首因子算 rk 应得 17/4/2。")
NEW_M2 = ("用户对改后的计划（F-T5 拆 5a/5b/5c, 不要完整 echelon）回了「就行」= 认可。"
          "本地提交均未推送: 2259f808 M28 / 158c87f1 M29 / 2783f7d8 5b 预核对 / 9b52938c M30 第一块 / c1a03c5d M30 第二块 / M31（哈希见 git log）。"
          "下一步是 5b 余下三件（立项书 ③–⑤）: factor₂₃（主元非零 + det A = 0 ⟹ SumOf 2 A; k_p = A(p,c)·a⁻¹ 按 `i ≟ r` 定义, 片₀ = (δc r + k) ⊗ row_r(A), "
          "片₁ = factor₂ 给的 2×2 块嵌到 (o r, o c) 上; 消元块 blk i j ≡ a⁻¹·xminor A r c i j 用 ⊗-inv-cancel; 四个情形 i ≟ r × j ≟ c）、"
          "搜索（find₁ 用 nz? : Dec (NonZero x), NonZero x = x ≡ T₁ ⊎ x ≡ T₂ 避开 inspect; find₂ = 三次 find₁）与 RankF（rk / upper / lower-< : k < rk → ¬ SumOf k A）、"
          "最后对 Laderman 23 个首因子算 rk 应得 17/4/2。")
rw(os.path.join(MEM, 'matrix-rank-proof-line-c.md'), [(OLD_M1, NEW_M1), (OLD_M2, NEW_M2)])

OLD_I = "M30 第二块 Matrix3CrossGF3 带符号行列式恒等式 ×9 + ★★ cross-det-0 c1a03c5d —— 这五个本地提交均未推送;"
NEW_I = ("M30 第二块 Matrix3CrossGF3 带符号行列式恒等式 ×9 + ★★ cross-det-0 c1a03c5d, M31 Matrix3Factor2 ★factor₂/★factor₁ —— 本地提交均未推送（用户认可改计划: 「就行」）;")
rw(os.path.join(MEM, 'MEMORY.md'), [(OLD_I, NEW_I)])

OLD_K = "- 写文件连出两次「半截草稿」（检查件、测试文件）"
NEW_K = ("- `TritSolver.solve n` 的 n 必须 = λ 绑定符个数（少了报 N-ary 类型不匹配, 看不出原因）; 构造子没导入时被当成模式变量, 警告叫 `PatternShadowsConstructor`; "
         "`_,_` 右结合: `(a , b , c , d)` = `(a , (b , (c , d)))`; `cong₂ _⊕_ refl e` 里 refl 的类型推不出时要写 `refl {x = …}`; "
         "高阶元变量解不出时把函数实参写全（`xminor-minor (λ i j → …)` 而不是 `_`）。\n" + OLD_K)
rw(os.path.join(MEM, 'agda-29-nightly-cubical-pitfalls.md'), [(OLD_K, NEW_K)])
