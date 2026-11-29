#!/usr/bin/env python3
# 文档同步: PROVEN §二十五 追加 M35; 立项书 5c ✅（F-T5 三小步全部在内核里）; 检查件 README 加一行; 记忆同步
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
    "**下一步**：「对真实分解 Σ 秩 ≥ n³」还差把每一项的 `SumOf (rk t) (a t)` 拼成一个 `Pieces 3 (Σℕ rk) r a`（对 r 归纳；stdlib `splitAt` + 库内 `sumFin-↑`），\n"
    "再接 M27 的 `rank-budget` 得 `27 ≤ Σₜ rk (ra ρ t)`。做完之后「真实的 19 项分解若 Σ 秩 = 27 则剖面是五种之一」才从 oracle 事实变成内核定理。\n"
    "\n"
    "**它不改进什么**：没有新的下界，没有新的张量秩定理；只是把「秩」放进内核并与片数接上。\n")
NEW_P = (
    "**追加（同日）：M35 `Matrix3PiecesOfGF3.agda`（213 行；exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）**——"
    "把每一项的秩一分解拼成一个 Pieces，接上 M27（F-T5c 余下一步；**F-T5 的三小步至此全部在内核里**）：\n"
    "\n"
    "- `fsuc-inj′`、`oneIf-fsuc`（oneIf 对 fsuc 不变）、`Pieces-cong`（项点态相等可换）、`consA`。\n"
    "- ★ **`pieces-cons`**：一项的 k 片接在已有的 N 片前面——索引取 `Fin (k + N)`，用 `splitAt k` 分流，求和用库内 `sumFin-↑` 拆成低段（这一项）⊕ 高段（原有的片）。\n"
    "- ★ **`piecesOf`**：`(∀ t → SumOf (k t) (matP a t)) → Pieces 3 (Σℕ k) r a`（对项数归纳）。\n"
    "- ★★★ **`Σ-rank-budget`**：对 ⟨3,3,3⟩ 的任何 r 项分解 ρ，`27 ≤ Σℕ (λ t → rk (rankF (matP (ra ρ) t)))`——「真实分解的 Σ 秩 ≥ n³」。\n"
    "  与 M34 合起来：★ **`Σ-between`**：片数为 N 的拼法 ⟹ `27 ≤ Σ 秩 ≤ N`；★ **`laderman-Σrk-between`**：Laderman 分解上 `27 ≤ Σ 秩 ≤ 31`。\n"
    "- 检查件 `~/work/checks/CheckMatrix3PiecesOf.agda`（约 20 条）exit=0：`piecesOf` 在一项的例子上拼出的片（所属第 0 项、左右向量都是 e₀）由内核算出；\n"
    "  Laderman 上 27 ≤ Σ 秩 ≤ 31 且 = 31；负对照：26 片拼不出（第二条路线）。测试并入 `test_oracle_matrix_rank3_gf3.py`（共 22 项）。\n"
    "\n"
    "**诚实边界**：不改进任何下界数字。Σ 秩 ≥ 27 对每个首因子秩 ≤ 3 的分解只给出 r ≥ 9，与展平下界 9 相同；对 Laderman 分解得到 27 ≤ 31，是松的。\n"
    "「19 项分解若 Σ 秩 = 27 则剖面是五种之一」是条件命题（M26），库里没有 Σ 秩 = 27 的分解，也没有「Σ 秩 = 27 是必要的」的论证（容量–剖面探针的主问题仍未决，见 §二十三）。\n"
    "\n"
    "**新坑（这一块）**：四段等式链和两条拼装等式我手写括号连错五次（多一个、少一个、位置错位都会被解析成另一个结构）；\n"
    "改成用脚本逐层构造证明串（每层显式代入、自检括号平衡与无占位符）后一次编过。脚本里的两次错也很典型：把「包一层」写成直接赋值（内层没代进去）、\n"
    "排版函数把刚插入的缩进又压掉。其它：stdlib 的 `pred` 不能直接用来证 `fsuc u ≡ fsuc v → u ≡ v`（类型对不上），按构造子分四种情形写；\n"
    "函数值的相等不能 `refl`（两边的中性项不归约），要逐点写；`oneIf-yes fzero fzero refl` 的隐式指标要显式给（`{suc r}`）；\n"
    "通用名 `fsuc-inj` 与别处同名不同型（查重报出），改名 `fsuc-inj′`。\n"
    "\n"
    "**F-T5 的现状**：5a = M29；5b = M30 第二块 + M31 + M32 + M33；5c = M30 第一块 + M34 + M35。下一步是 F-T6（直线容量：`capacity-span` + 切片张量的下界 3·rank）。\n"
    "\n"
    "**它不改进什么**：没有新的下界，没有新的张量秩定理；只是把「秩」放进内核并与片数、预算接上。\n")

# ---------------------------------------------------------------- 立项书
OLD_L1 = (
    "**5c 余下一步（未做）**：把每一项的 `SumOf (rk t) (a t)` 拼成一个 `Pieces 3 (Σℕ rk) r a`（对项数 r 归纳；每步把一项的片接在前面：stdlib `splitAt`、库内 `sumFin-↑`、\n"
    "`oneIf-yes` / `oneIf-no`；估计 150–250 行 [估计，未验证]），再接 M27 的 `rank-budget` 得 `27 ≤ Σₜ rk (ra ρ t)` [未验证·路线推测; 核对: 先写 `pieces-cons`，\n"
    "在 r = 1 的一片 Pieces 上与 M34 检查件里的小例子逐字段对上]。做完之后「真实的 19 项分解若 Σ 秩 = 27，则剖面是五种之一（M26 `profiles-19`）」才从 oracle 事实变成内核定理。\n"
    "\n"
    "收益（现状）：「Laderman 分解的 Σ 秩 = 31 = 27 + 4」已是内核定理（M33 + M34）；「真实分解的 Σ 秩 ≥ 27」还差上面一步；**不改进任何下界数字**。\n")
NEW_L1 = (
    "**5c 余下一步 ✅**：M35 `Matrix3PiecesOfGF3.agda`（213 行；★ `pieces-cons`：一项的 k 片接在 N 片前面，`splitAt` + `sumFin-↑`；★ `piecesOf`：对项数归纳；\n"
    "★★★ `Σ-rank-budget : 27 ≤ Σₜ rk (ra ρ t)`，对 ⟨3,3,3⟩ 的任何 r 项分解；★ `Σ-between : 27 ≤ Σ 秩 ≤ N`；PROVEN §二十五追加；实际 213 行，估计 150–250 行，估对了）。\n"
    "核对动作的结果：r = 1 的一片例子上拼出的片与手写的逐项相同（内核计算）。**5c 至此完成；F-T5 的三小步全部在内核里**（M29–M35）。\n"
    "\n"
    "收益（现状）：「Laderman 分解的 Σ 秩 = 31 = 27 + 4」与「真实分解的 27 ≤ Σ 秩 ≤ N」都已是内核定理（M33 + M34 + M35）。\n"
    "**不改进任何下界数字**：Σ 秩 ≥ 27 对每个首因子秩 ≤ 3 的分解只给出 r ≥ 9，与展平下界 9 相同。\n"
    "「真实的 19 项分解若 Σ 秩 = 27，则剖面是五种之一（M26 `profiles-19`）」的前提「Σ 秩 = 27」仍然只是一个假设：库里证的是 Σ 秩 ≥ 27，对 Laderman 分解实际是 31。\n")
OLD_L2 = ("**5b ✅ / 5c 主体 ✅（M34 `Matrix3SigmaRankGF3.agda`: ★★ Σ-rank、★★ laderman-Σrk = 31）/ 余下 SumOf → Pieces 的拼接**（")
NEW_L2 = ("**5b ✅ / 5c ✅**（M34 `Matrix3SigmaRankGF3.agda`: ★★ Σ-rank、★★ laderman-Σrk = 31; M35 `Matrix3PiecesOfGF3.agda`: ★★★ Σ-rank-budget）**（")
OLD_L3 = "→ F-T5c（聚合: Σ 秩 ≤ N ✅ M34; 余下「每项 SumOf 拼回 Pieces」之后接 rank-budget 得 Σ 秩 ≥ n³）→"
NEW_L3 = "→ F-T5c ✅（聚合: Σ 秩 ≤ N M34、Σ 秩 ≥ n³ M35）→"

rw(os.path.join(ROOT, 'PROVEN.md'), [(OLD_P, NEW_P)])
rw(os.path.join(ROOT, 'docs/plan/matrix-rank-line-plan.md'), [(OLD_L1, NEW_L1), (OLD_L2, NEW_L2), (OLD_L3, NEW_L3)])

OLD_R = ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3SigmaRank.agda  "
         "# PROVEN §二十五 追加 (M34 Σ-rank; Laderman Σ 秩 = 31, 30 片拼不出)\n")
NEW_R = OLD_R + ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3PiecesOf.agda   "
                 "# PROVEN §二十五 追加 (M35 piecesOf / Σ-rank-budget; Laderman 27 ≤ Σ 秩 ≤ 31)\n")
rw('/Users/zesheng/work/checks/README.txt', [(OLD_R, NEW_R)])

# ---------------------------------------------------------------- 记忆: 项目
OLD_M1 = "——「Laderman 分解的 Σ 秩 = 31 = 27 + 4」已是内核定理）**;"
NEW_M1 = (OLD_M1 + " **5c 余下一步 ✅ = M35 `Matrix3PiecesOfGF3.agda`（213 行; ★ pieces-cons: 一项的 k 片接在 N 片前面（splitAt k + sumFin-↑）, ★ piecesOf: 对项数归纳, "
          "★★★ Σ-rank-budget : 27 ≤ Σ rk (ra ρ t) 对任何 ⟨3,3,3⟩ 的 r 项分解, ★ Σ-between : 27 ≤ Σ 秩 ≤ N, ★ laderman-Σrk-between: 27 ≤ 31）—— F-T5 三小步全部在内核里**;")
OLD_M2 = ("下一步是 5c 余下一步（立项书 F-T5c 余下）: 把每项的 SumOf (rk t) (a t) 拼成一个 Pieces 3 (Σℕ rk) r a（pieces-cons: splitAt + sumFin-↑ + oneIf-yes/no, 对 r 归纳, 估 150–250 行）, "
          "再接 M27 rank-budget 得 27 ≤ Σ rk (ra ρ t)。细节提醒: 搜索（find₁ 用 nz? : Dec (NonZero x), NonZero x = x ≡ T₁ ⊎ x ≡ T₂ 避开 inspect; find₂ = 三次 find₁）与 RankF（rk / upper / lower-< : k < rk → ¬ SumOf k A）、"
          "最后对 Laderman 23 个首因子算 rk 应得 17/4/2。")
NEW_M2 = ("**F-T5 全部完成（M29–M35; 2026-11-28）**。下一步 F-T6 直线容量（未做, 大）: capacity-span（W = span{a₀}, V = a₀ 的核）+ 切片张量 tr(a₀ b c) 的下界 3·rank(a₀)（M23 `SpanGen.bound` 一类）; 不改进数字。"
          "核对前先读 TensorRankHK2GF3 里 2×2 的对应论证 [未验证·路线推测]。")
rw(os.path.join(MEM, 'matrix-rank-proof-line-c.md'), [(OLD_M1, NEW_M1), (OLD_M2, NEW_M2)])

OLD_I = ("—— 本地提交均未推送（用户认可改计划: 「就行」）; 下一步: 每项 SumOf 拼回 Pieces → 接 rank-budget 得「真实分解 Σ 秩 ≥ n³」;")
NEW_I = (", M35 Matrix3PiecesOf ★★★ Σ-rank-budget（真实分解 Σ 秩 ≥ 27; Laderman 27 ≤ Σ 秩 ≤ 31）—— **F-T5 三小步全部在内核里**; "
         "本地提交均未推送（用户认可改计划: 「就行」）; 下一步 F-T6 直线容量;")
rw(os.path.join(MEM, 'MEMORY.md'), [(OLD_I, NEW_I)])

# ---------------------------------------------------------------- 记忆: 坑集
OLD_K = "- 写文件连出两次「半截草稿」（检查件、测试文件）"
NEW_K = (
    "- **（M35）长等式链不要手写括号**: 我手改连错五次（多一个 / 少一个 / 位置错位都会被解析成另一个结构, 有的还能通过类型检查的前几步）。"
    "改用脚本逐层构造证明串: 每层 `W(wrap, inner)` 显式代入占位符、`ok()` 自检括号平衡与无占位符, 再落盘; 生成器本身也会错（把「包一层」写成直接赋值, 内层没代进去; 排版函数把刚插入的缩进压掉）, 所以生成器要落成脚本文件并自检。"
    "stdlib 的 `pred : Fin n → Fin (pred n)` 不能直接证 fsuc 单射（类型对不上, 按构造子四种情形写）; 函数值的相等不能 refl（中性项不归约）, 要逐点; "
    "`oneIf-yes fzero fzero refl` 的隐式指标要显式给; `f a b {c}` 解析成 `((f a) b) {c}`。\n"
    + OLD_K)
rw(os.path.join(MEM, 'agda-29-nightly-cubical-pitfalls.md'), [(OLD_K, NEW_K)])
