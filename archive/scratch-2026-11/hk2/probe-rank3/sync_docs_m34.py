#!/usr/bin/env python3
# 文档同步: PROVEN §二十五 追加 M34; 立项书 5c 主体 ✅ + 余下一步的设计; 检查件 README 加一行; 记忆同步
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
    "**下一步**：5c 聚合 `Pieces 3 N r a ⟹ Σₜ rk (a t) ≤ N`（拼接引理 ★ `sumOf-++` 与 `RankF` 都已入库，还差「只改一点的和」的 ℕ 引理），\n"
    "之后「Laderman 分解的 Δ = 4」与「真实分解的 Σ 秩 ≥ 27」才从 oracle 事实变成内核定理。\n"
    "\n"
    "**它不改进什么**：没有新的下界，没有新的张量秩定理；只是把「秩」的下界一侧与拼接引理先放进内核，为 5b / 5c 铺路。\n")
NEW_P = (
    "**追加（同日）：M34 `Matrix3SigmaRankGF3.agda`（220 行；exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）**——聚合（F-T5c 主体）：\n"
    "\n"
    "- ℕ 值的和 `Σℕ` 与三条引理：`Σℕ-mono`（逐项 ≤ ⟹ 和 ≤）、`Σℕ-cong`、★ `Σℕ-point`（只给一项加 1, 和恰加 1）；`δN`（按结构递归的「是不是 t₀」）。\n"
    "- `rk-cong`（点态相等 ⟹ 秩相同）、`rk-sub`（`rk (X ⊕ u ⊗ v) ≤ rk X + 1`；由 `RankF` 的 upper / lower 直接得到，不用行列式）。\n"
    "- ★★ **`Σ-rank`**：`Pieces 3 N r a → Σℕ (λ t → rk (rankF (matP a t))) ≤ N`——首因子由 N 个秩一片块拼成 ⟹ 秩的和 ≤ N。\n"
    "  对 N 归纳：去掉第一片（属于第 t₀ 项），其余片拼出 a′；第 t₀ 项的秩至多加一（`rk-sub`），其余项不变（`rk-cong`）；\n"
    "  再用 `Σℕ-point` 与 `Σℕ-mono`。\n"
    "- ★★ **`laderman-Σrk`**：Laderman 的 23 个首因子的秩之和 = 31（内核计算）；★ **`laderman-30→⊥`**：`Pieces 3 30 23 (ra ρL)` 是空类型——\n"
    "  **M28 的 31 片少一片就拼不出来**。也就是「Laderman 分解的 Σ 秩 = 31 = 27 + 4」现在是内核定理。\n"
    "- 检查件 `~/work/checks/CheckMatrix3SigmaRank.agda`（约 20 条）exit=0：M28 上 Σ 秩 ≤ 31 且 = 31；一个一片的小 Pieces（Σ 秩 = 1 ≤ 1）、零片的 Pieces 不存在；\n"
    "  `Σℕ-point` / `rk-sub` / `rk-cong` 在具体值上的读法。测试并入 `test_oracle_matrix_rank3_gf3.py`（共 21 项）。\n"
    "\n"
    "**诚实边界**：「对真实分解 Σ 秩 ≥ n³」还差一步（下面）。没有证秩的其它等价刻画；不改进任何下界数字。\n"
    "\n"
    "**新坑（这一块）**：`Pieces` 的项是 `Fin r → Pos 3 → Trit`（`Pos 3 = Fin 3 × Fin 3`），与 `Mat₃ = Fin 3 → Fin 3 → Trit` **不是同一个类型**\n"
    "（ curry / uncurry）, 中间要有一个显式换形 `matP a t i j = a t (i , j)`；`f a b {c}` 解析成 `((f a) b) {c}`（花括号参数归给整个应用）, 要给内层就加括号 `(g {c})`；\n"
    "`+-monoˡ-≤` 的第一个显式参数是不变的那个加数（`+-monoˡ-≤ 1 le`）；`≤-antisym` 两个参数的顺序是「m ≤ n」「n ≤ m」；\n"
    "`<⇒≱` 的隐式参数名是 `x` `y`；`open M using (…) renaming (a to b)` 是 `using` 之后的另一个子句, 不是 `using` 里面的；\n"
    "隐式变量 `{r}` 要在左边写成模式才能在函数体里用（`Σ-rank zero {r} a pc`）。通用名 `mat` / `head-tail` 与别处同名不同型（查重报出），改名 `matP` / `pieces-head-tail`。\n"
    "\n"
    "**下一步**：「对真实分解 Σ 秩 ≥ n³」还差把每一项的 `SumOf (rk t) (a t)` 拼成一个 `Pieces 3 (Σℕ rk) r a`（对 r 归纳；stdlib `splitAt` + 库内 `sumFin-↑`），\n"
    "再接 M27 的 `rank-budget` 得 `27 ≤ Σₜ rk (ra ρ t)`。做完之后「真实的 19 项分解若 Σ 秩 = 27 则剖面是五种之一」才从 oracle 事实变成内核定理。\n"
    "\n"
    "**它不改进什么**：没有新的下界，没有新的张量秩定理；只是把「秩」放进内核并与片数接上。\n")

# ---------------------------------------------------------------- 立项书
OLD_L1 = (
    "**5c 聚合**（未做；估计中等，200–250 行 [估计，未验证]）。机制：对片数 N 归纳。取第一片（属于第 t₀ 项），其余 N − 1 片拼出 a′；只有第 t₀ 项变了：`a t₀ = a′ t₀ ⊕ (秩一片)`。\n"
    "由 5b 的 `upper` / `lower` 直接得次可加性 `rk (A ⊕ B) ≤ rk A + rk B`（不需要行列式），所以 `Σₜ rk (a t) ≤ 1 + Σₜ rk (a′ t)`，再配一条「只改一点的和」的 ℕ 引理。\n"
    "**机制核对已做**：拼接引理 ★ `sumOf-++ : SumOf k A → SumOf m B → SumOf (k + m) (A ⊕ B)` 已入库（M30 第一块 `Matrix3SumOfGF3.agda`，164 行，PROVEN §二十五追加；\n"
    "同件还有 `det-sumOf≤2` / `minor-sumOf≤1`：M29 的推论换成 SumOf 的形状）。5c 还差 `RankF`（属 5b）与那条 ℕ 引理 [未验证·路线推测; 核对: 对 Fin r 归纳写 `Σ f ≤ suc (Σ g)`，f、g 只在一点不同]。\n"
    "核对动作：结论在 M28 上应给出 Σ 秩 = 31 ≤ 31，在 Strassen 的 8 片上应给出 8 ≤ 8。\n"
    "\n"
    "5b / 5c 做完之后的收益（目前都还只是 oracle 事实）：「Laderman 分解的 Δ = 4」与「真实的 19 项分解若 Σ 秩 = 27，则剖面是五种之一（M26 `profiles-19`）」进内核；**不改进任何下界数字**。\n")
NEW_L1 = (
    "**5c 聚合（主体 ✅）**：M34 `Matrix3SigmaRankGF3.agda`（220 行；★★ `Σ-rank : Pieces 3 N r a → Σₜ rk (a t) ≤ N`；PROVEN §二十五追加）。机制（已实现）：对片数 N 归纳。\n"
    "取第一片（属于第 t₀ 项），其余 N − 1 片拼出 a′；第 t₀ 项的秩至多加一（`rk-sub`，由 `upper` / `lower` 直接得到，不用行列式），其余项不变（`rk-cong`）；\n"
    "配三条 ℕ 引理（`Σℕ-mono` / `Σℕ-cong` / `Σℕ-point`：只给一项加 1，和恰加 1）。实际做法是「加一片的次可加性」而不是两矩阵的次可加性，所以没有用到拼接引理 `sumOf-++`。\n"
    "核对动作的结果：M28 上 Σ 秩 ≤ 31（且内核算出 = 31；★ `laderman-30→⊥`：30 片拼不出）；Strassen 是 2×2，不在本件范围（`RankF` 只对 3×3）。\n"
    "\n"
    "**5c 余下一步（未做）**：把每一项的 `SumOf (rk t) (a t)` 拼成一个 `Pieces 3 (Σℕ rk) r a`（对项数 r 归纳；每步把一项的片接在前面：stdlib `splitAt`、库内 `sumFin-↑`、\n"
    "`oneIf-yes` / `oneIf-no`；估计 150–250 行 [估计，未验证]），再接 M27 的 `rank-budget` 得 `27 ≤ Σₜ rk (ra ρ t)` [未验证·路线推测; 核对: 先写 `pieces-cons`，\n"
    "在 r = 1 的一片 Pieces 上与 M34 检查件里的小例子逐字段对上]。做完之后「真实的 19 项分解若 Σ 秩 = 27，则剖面是五种之一（M26 `profiles-19`）」才从 oracle 事实变成内核定理。\n"
    "\n"
    "收益（现状）：「Laderman 分解的 Σ 秩 = 31 = 27 + 4」已是内核定理（M33 + M34）；「真实分解的 Σ 秩 ≥ 27」还差上面一步；**不改进任何下界数字**。\n")
OLD_L2 = "**5b ✅ / 5c 未做**（"
NEW_L2 = "**5b ✅ / 5c 主体 ✅（M34 `Matrix3SigmaRankGF3.agda`: ★★ Σ-rank、★★ laderman-Σrk = 31）/ 余下 SumOf → Pieces 的拼接**（"
OLD_L3 = "→ F-T5c（聚合：Σ 秩 ≥ n³ 对真实分解; 拼接引理 ✅ M30 第一块）→"
NEW_L3 = "→ F-T5c（聚合: Σ 秩 ≤ N ✅ M34; 余下「每项 SumOf 拼回 Pieces」之后接 rank-budget 得 Σ 秩 ≥ n³）→"

rw(os.path.join(ROOT, 'PROVEN.md'), [(OLD_P, NEW_P)])
rw(os.path.join(ROOT, 'docs/plan/matrix-rank-line-plan.md'), [(OLD_L1, NEW_L1), (OLD_L2, NEW_L2), (OLD_L3, NEW_L3)])

OLD_R = ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3Rank.agda      "
         "# PROVEN §二十五 追加 (M33 RankF / rankF; Laderman 17/4/2, Σ = 31)\n")
NEW_R = OLD_R + ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3SigmaRank.agda  "
                 "# PROVEN §二十五 追加 (M34 Σ-rank; Laderman Σ 秩 = 31, 30 片拼不出)\n")
rw('/Users/zesheng/work/checks/README.txt', [(OLD_R, NEW_R)])

# ---------------------------------------------------------------- 记忆: 项目
OLD_M1 = "Σ rk = 31）**; **5b 至此完成**;"
NEW_M1 = (OLD_M1 + " **5c 主体 ✅ = M34 `Matrix3SigmaRankGF3.agda`（220 行; ★★ Σ-rank : Pieces 3 N r a → Σℕ (λ t → rk (rankF (matP a t))) ≤ N, 对 N 归纳 + rk-sub + Σℕ-point; "
          "★★ laderman-Σrk ≡ 31（内核计算）, ★ laderman-30→⊥（M28 的 31 片少一片拼不出）——「Laderman 分解的 Σ 秩 = 31 = 27 + 4」已是内核定理）**;")
OLD_M2 = "下一步是 5c（立项书 F-T5c; 拼接引理 sumOf-++ 与 RankF 都已入库, 只差「只改一点的和」的 ℕ 引理与对片数 N 的归纳）: "
NEW_M2 = "下一步是 5c 余下一步（立项书 F-T5c 余下）: 把每项的 SumOf (rk t) (a t) 拼成一个 Pieces 3 (Σℕ rk) r a（pieces-cons: splitAt + sumFin-↑ + oneIf-yes/no, 对 r 归纳, 估 150–250 行）, 再接 M27 rank-budget 得 27 ≤ Σ rk (ra ρ t)。细节提醒: "
rw(os.path.join(MEM, 'matrix-rank-proof-line-c.md'), [(OLD_M1, NEW_M1), (OLD_M2, NEW_M2)])

OLD_I = "—— 本地提交均未推送（用户认可改计划: 「就行」）; 下一步 5c 聚合;"
NEW_I = (", M34 Matrix3SigmaRank ★★ Σ-rank（Σ 秩 ≤ 片数）+ ★★ laderman-Σrk = 31 + ★ laderman-30→⊥（「Laderman Σ 秩 = 31」已是内核定理）"
         "—— 本地提交均未推送（用户认可改计划: 「就行」）; 下一步: 每项 SumOf 拼回 Pieces → 接 rank-budget 得「真实分解 Σ 秩 ≥ n³」;")
rw(os.path.join(MEM, 'MEMORY.md'), [(OLD_I, NEW_I)])

# ---------------------------------------------------------------- 记忆: 坑集
OLD_K = "- 写文件连出两次「半截草稿」（检查件、测试文件）"
NEW_K = (
    "- （M34）`Pieces` 的项是 `Fin r → Pos 3 → Trit`（Pos n = Fin n × Fin n）, 与 `Mat₃ = Fin 3 → Fin 3 → Trit` 不是同一类型, 要显式换形; "
    "`f a b {c}` 解析成 `((f a) b) {c}`, 给内层要写 `(g {c})`; `+-monoˡ-≤ 1 le` 第一个显式参数是不变的加数; `≤-antisym` 参数顺序 m≤n、n≤m; "
    "`<⇒≱` 隐式参数名是 x、y; `open M using (…) renaming (…)` 是两个子句; 隐式 `{r}` 要写成左边模式才能用; "
    "「t 是不是 t₀」的数值 δN 按结构递归定义（写成 `t ≟ t₀` 再转数会让 δN (fsuc t) (fsuc t₀) 与 δN t t₀ 不定义等价）。\n"
    + OLD_K)
rw(os.path.join(MEM, 'agda-29-nightly-cubical-pitfalls.md'), [(OLD_K, NEW_K)])
