#!/usr/bin/env python3
# 文档同步: PROVEN §二十五 追加 M30 第二块; 立项书 5b 第一小步标 ✅; 检查件 README 加一行
import os

ROOT = '/Users/zesheng/work/discrete-mathematics'


def rw(path, pairs):
    s = open(path, encoding='utf-8').read()
    n0 = len(s.encode('utf-8'))
    for old, new in pairs:
        assert s.count(old) == 1, (path, old[:60], s.count(old))
        s = s.replace(old, new)
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(s)
    print('%s: %d → %d 字节' % (os.path.basename(path), n0, len(s.encode('utf-8'))))


OLD_PROVEN = (
    "**下一步（F-T5 余下的部分；机制与核对动作见立项书「F-T5 的三小步」）**：5b 把三个闭式分解与带符号的行列式恒等式的九个位置写进内核\n"
    "（秩写成「计算 + 证据」的记录 `RankF`）；5c 对片数归纳做聚合 `Σₜ rk (a t) ≤ N`（拼接引理已入库，还差 `RankF` 与「只改一点的和」的 ℕ 引理）。\n")
NEW_PROVEN = (
    "**追加（同日）：M30（第二块）`Matrix3CrossGF3.agda`（205 行；exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）**——\n"
    "交叉子式与九个位置的行列式恒等式（F-T5b 的第一小步）：\n"
    "\n"
    "- `xminor A r c p q`（以 (r, c) 为主元：`A(r,c)·A(p,q) − A(p,c)·A(r,q)`）；`o₀` / `o₁`（{0,1,2} 去掉 r 之后剩下的两个指标，升序）。\n"
    "- ★ **`cross-det-r-c`**（九条）：`xminor(S₀,T₀)·xminor(S₁,T₁) − xminor(S₀,T₁)·xminor(S₁,T₀) = (−1)^{r+c}·a·det A`（a = A(r,c)）——\n"
    "  无前提的九元多项式恒等式，每个位置一次 `TritSolver.solve 9`。标记块由 `oracle_matrix_rank3_gf3.py --emit-cross` 生成，缺省运行逐字对账（110 行）。\n"
    "- ★★ **`cross-det-0`**：`det₃ A ≡ T₀` ⟹ 以任意 (r, c) 为主元的 2×2 交叉子式块的行列式为零（九个子句：偶合位置右边是 `a ⊗ det₃ A`，奇合位置带负号）。\n"
    "- 检查件 `~/work/checks/CheckMatrix3Cross.agda`（9 条）exit=0：奇异矩阵在九个位置上都给 `T₀`；可逆矩阵在偶合位置给 `T₁`；\n"
    "  **符号的内核对照**：可逆矩阵在奇合位置 (0,1) 的右边是 `T₂`，声称不带负号（`T₁`）会推出 ⊥。测试并入 `test_oracle_matrix_rank3_gf3.py`（共 17 项）。\n"
    "\n"
    "**诚实边界**：没有定义「秩」，没有给出任何矩阵的分解，不改进任何下界。5b 余下：2×2 奇异矩阵的秩一分解、消元块 `B′ = a⁻¹·xminor` 的装配、搜索与 `RankF`。\n"
    "\n"
    "**下一步（F-T5 余下的部分；机制与核对动作见立项书「F-T5 的三小步」）**：5b 余下的三件（上面一行）；5c 对片数归纳做聚合 `Σₜ rk (a t) ≤ N`\n"
    "（拼接引理已入库，还差 `RankF` 与「只改一点的和」的 ℕ 引理）。\n")

OLD_PLAN_1 = (
    "- 核对动作：把恒等式的九个位置各写成一条 `TritSolver.solve 9`（由 oracle 发射，先进探针再入库）；2×2 奇异矩阵的秩一分解按「x ≠ 0 / 第一列全零 / 第一行全零」三种情形写；\n"
    "  在内核里对 Laderman 23 个首因子算 `rk (rankF (raL t))`，应得 17 / 4 / 2。")
NEW_PLAN_1 = (
    "- 核对动作：① 把恒等式的九个位置各写成一条 `TritSolver.solve 9`（由 oracle 发射，先进探针再入库）——**✅ 已入库**：M30 第二块 `Matrix3CrossGF3.agda`"
    "（205 行；★ `cross-det-r-c` 九条、★★ `cross-det-0`：det A = 0 ⟹ 任意主元的交叉子式块行列式为零；PROVEN §二十五追加）；\n"
    "  ② 2×2 奇异矩阵的秩一分解按「x ≠ 0 / 第一列全零 / 第一行全零」三种情形写；③ 消元块 `B′ = a⁻¹·xminor` 的装配；④ 搜索与 `RankF`；\n"
    "  ⑤ 在内核里对 Laderman 23 个首因子算 `rk (rankF (raL t))`，应得 17 / 4 / 2。②–⑤ 未做。")
OLD_PLAN_2 = ("5b 的分解公式与行列式恒等式已过 oracle 全枚举, 见 `oracle_matrix_rank3_gf3.py` 戊 / 己; 5c 的拼接引理已入库 = M30 第一块 `Matrix3SumOfGF3.agda`）。")
NEW_PLAN_2 = ("5b 的分解公式与行列式恒等式已过 oracle 全枚举, 见 `oracle_matrix_rank3_gf3.py` 戊 / 己; 5b 第一小步 ✅ = M30 第二块 `Matrix3CrossGF3.agda`"
              "（九条带符号恒等式 + ★★ cross-det-0）; 5c 的拼接引理已入库 = M30 第一块 `Matrix3SumOfGF3.agda`）。")
OLD_PLAN_3 = "→ F-T5b（秩函数 + 上界一侧）→"
NEW_PLAN_3 = "→ F-T5b（秩函数 + 上界一侧; 第一小步 ✅ M30 第二块）→"

rw(os.path.join(ROOT, 'PROVEN.md'), [(OLD_PROVEN, NEW_PROVEN)])
rw(os.path.join(ROOT, 'docs/plan/matrix-rank-line-plan.md'),
   [(OLD_PLAN_1, NEW_PLAN_1), (OLD_PLAN_2, NEW_PLAN_2), (OLD_PLAN_3, NEW_PLAN_3)])

OLD_README = ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3SumOf.agda      "
              "# PROVEN §二十五 追加 (M30 第一块 SumOf / 拼接引理)\n")
NEW_README = OLD_README + ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3Cross.agda     "
                           "# PROVEN §二十五 追加 (M30 第二块 交叉子式 / 带符号行列式恒等式)\n")
rw('/Users/zesheng/work/checks/README.txt', [(OLD_README, NEW_README)])
