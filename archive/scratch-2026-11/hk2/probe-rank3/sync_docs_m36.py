#!/usr/bin/env python3
# 文档同步（M36, F-T6）: PROVEN 追加 §二十六 + §二十五 追记 / 立项书 F-T6 行改正 / 检查件 README。
# DRY=1 只检查每个 old 串是否恰出现一次, 不写文件。
import os

DRY = os.environ.get('DRY') == '1'
ROOT = '/Users/zesheng/work/discrete-mathematics'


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
        assert s.rstrip('\n').endswith(append[0]), 'PROVEN 末尾不是预期的那一句'
        s = s.rstrip('\n') + '\n\n' + append[1].rstrip('\n') + '\n'
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(s)
    print('%s: %d → %d 字节' % (os.path.basename(path), n0, len(s.encode('utf-8'))))


# ---------------------------------------------------------------- PROVEN
OLD_P = "下一步是 F-T6（直线容量：`capacity-span` + 切片张量的下界 3·rank）。"
NEW_P = ("下一步是 F-T6（直线容量）。（2026-11-28 追记：F-T6 已完成 = M36，见 §二十六。这里原先写的「`capacity-span` + 切片张量的下界 3·rank」"
         "不是正确的形式：3·rank(a₀) 是切片自身的秩，不是限制后张量的下界。）")

TAIL_P = "**它不改进什么**：没有新的下界，没有新的张量秩定理；只是把「秩」放进内核并与片数、预算接上。"
SEC = r'''## 二十六、矩阵乘法指数线 M36——直线容量：限制到超平面至少 10 项（`Matrix3HyperplaneGF3.agda`，795 行，2026-11-28 登记；立项书 F-T6）

**先纠正一条错的**：立项书 F-T6 原写「落在 span{a₀} 里的项数 ≤ r − 3·rank(a₀)」。两处不对：
① 3·rank(a₀) 是切片 `SL a₀ = a₀ᵀ ⊗ I₃` 自身的秩（oracle 全枚举：rank(切片) = 3·rank(A)），不是「限制到超平面后的张量」的秩下界；
② 库里的张量是结构常数形式（首因子是位置上的系数向量），M25 `capacity-span` 的 ι 只能把位置映到位置，套不到矩阵空间的超平面上。
正确的内核可证形式是 **N + 10 ≤ r**（N = 首因子与 a₀ 成比例的项数）。立项书该行已改。
实际只用到 F-T1（`rank-drops` / `yesCnt`）与 F-T5a（★ `det₃-sum₂`），没有用到 5b / 5c。

**做法（都在内核里，名字逐条可查；0 postulate / 0 REWRITE 规则 / 0 洞）**
- §1 切片 `SL A y z = Σ_{ij} A_{ij}·mm 3 (i,j) y z`；★ `SL-eval : SL A (a,b) (k',k) ≡ [b=k]·A_{k'a}`；`SL-lin`、`SL-zero`。
  （SL 的自变量是系数矩阵，不是位置：`SL E_x = mm 3 x`，而 `SL I₃ = Σᵢ mm 3 (i,i)`。）
- §2 ★ `SL-not-2`：若 SL A 是两个秩一项之和，则 A ≡ 0。取 y = (j,·)、z = (i,·) 的 3×3 块，它是 A_{ij}·I，行列式 = A_{ij}³；
  右边同一个块是两个秩一 3×3 矩阵之和，行列式为 0（M29 ★ `det₃-sum₂`）。数值对应：非零 A 的切片秩 ≥ 3。
- §3 投影 `prj a₀ i₀ j₀ ν = a₀(i₀ j₀)·ν − ⟨a₀,ν⟩·E(i₀ j₀)`（整体差一个非零标量，不用除法）：
  ★ `prj-kernel`（像落在 ker a₀ 里）、★ `prj-inj`（核恰是直线 span{E(i₀ j₀)}：prj ν ≡ 0 且主元为 0 ⟹ ν ≡ 0）、
  `prj-lin`、`prj-ne`（见证矩阵 E(rot i₀, j₀) 的投影不是零）。
- §4 ★ `rank-slice`（M22 `rank-restrict` 的位置对版本：和换成双重和，证明同构）、★ `hyp-decomp`：
  ⟨3,3,3⟩ 的 r 项分解限制到超平面 `HT a₀ i₀ j₀ ν y z = SL (prj ν) y z` 仍是 r 项。
- §5 ★★ `hyp-le10`：HT 的任何分解至少 10 项 = dim V + (最小秩 3) − 1（2×2 的同一论证给 3 + 2 − 1 = 4，即 Hopcroft–Kerr 的经典引理）。
  证明：0、1 项与 `prj-ne` 矛盾；k = j + 2 项时 Φₕ : Mat₃ → Fin (j+1) → Trit（主元坐标 + 第 2 项起的系数），
  ★ `Φₕ-inj`（坐标相同 ⟹ 差分只剩被丢掉的前两项，是两个秩一项之和，由 ★ `SL-not-2` 投影后的差为零，主元坐标再复原），
  鸽笼 3⁹ ≤ 3^(j+1)（`injective⇒≤`，写法同 Flatten 的 `Span`）。
- §6 ★★ `line-capacity : N + 10 ≤ r`，N = `yesCnt (λ t → LineProp? a₀ i₀ j₀ (ra ρ t))`，`LineProp` 是主元处的成比例判据（可判定）；
  成比例的项在超平面上恒零（`prop-vanish`）→ `rank-drops` → `hyp-le10`。
  `prop→inSpan` / `inSpan→prop`：这个判据 ⟺ M25 的 `inSpan {a₀}`。

**核对**
- `engineering/oracle_matrix_hyperplane_gf3.py`（新，零依赖，24 秒，ALL_PASS）：甲 切片求值公式全枚举 3⁹×3⁴ = 1,594,323 组零失配，
  `SL E_x = mm 3 x`；乙 rank(切片) = n·rank(A) 全枚举（3×3：19683 个；2×2：81 个）；丙 投影三条性质（a₀ 全枚举 × 非零主元 118098 组 ×
  标准基；线性抽样 125 万组；负对照：去掉主元条件后每组恰一个反例）；丁 Laderman 的 23 个首因子两两不成比例（23 条直线，每条 1 项），
  9 个标准基矩阵都是它的首因子，离线矩阵 E(0,1)+E(1,0) 上 N = 0，转置负对照失配 96。
- 检查件 `~/work/checks/CheckMatrix3Hyperplane.agda`（exit=0）：主签名重述；切片与投影在具体输入上由内核计算；
  ★★ `line-capacity` 作用在库内真实的 Laderman 分解上——内核数出 N = 1（第 0、1 个首因子所在的直线，以及标量倍），离线 N = 0，
  于是 1 + 10 ≤ 23；HT 确有 23 项分解（`hyp-decomp ρL`），其方程在具体输入上由内核算对，假设 9 项分解则得 ⊥。
- 测试 `engineering/tests/test_oracle_matrix_hyperplane_gf3.py`（9 项：非空转、区分力、两轨对账）。全量 213 项 OK（跳过 2），291 秒。

**诚实边界**
- 不改进任何下界数字（n = 3 仍是展平 9 + 工程证书 17）。这只是第一条带具体下界的容量约束进了内核。
- 10 不是最优：容量–剖面探针里证书给超平面的下界是 16（§二十三），没有进内核。
- 对 Laderman 分解只读出「成比例的首因子至多 13 个」；实测 N ≤ 1（23 个首因子两两不成比例），非常松。
- 丙 不是全枚举（3⁹ × 9 × 3⁹ 做不了）：三条性质对 ν 线性，所以 ν 取标准基 + 抽样。

**预核对与内核抓到的错误信念（都是我的，都在进文档之前）**
① 「`mm 3 = SL I₃`」✗（SL 吃的是系数矩阵）；② 「Laderman 的首因子落在 13 条直线上」✗（凭印象写的数，实为 23）；
③ 「E(0,0) 不在 23 条直线上」✗（检查件里写的，内核数出 1；9 个标准基矩阵都是首因子）；④ 「3×3 矩阵 81 个」✗（那是 2×2，3×3 是 3⁹）；
⑤ 「`j + 2` 归约成 `suc (suc j)`」✗（加法递归在左参数，变元时不归约）。

**新坑（这一块）**
- **检查器的推断顺序**：`cong₂ (λ x y → x ⊕ y) p q` 与嵌套 `trans` 下，证明参数的类型里有未赋值的元变量，检查器转去推断，再做结构比较就失败；
  有时又会先把 `cong` 结果的左边对到已知类型上。规律：**每一步的证明方向让「左边 = 上一步已到达的项」**（必要时 `sym`）；
  `cong₂` 拆成两步 `cong`；能拆成带显式签名的小引理就拆（M35 的办法，这次又靠它）。同类错这次犯了 5 次，每次都是报错后改方向。
- **别的错会掩盖未解元变量**：文件里还有类型错时 Agda 不报 `UnsolvedMetaVariables`；全清掉之后才暴露签名里的维度没被定下来
  （`∀ A i a k' c → …`、`∀ a b k → …` 这种未用参数）。显式写类型。
- **前向引用不行**：定义要按依赖顺序排（`SL-diff` 得挪到 `Φₕ-inj` 之前）。
- `sumFin-δ` 的和是 `δc i j ⊗ f j`（固定指标在前）；求解器把 δ 挪到最前之后要用 `δc-sym` 调序再套。
- 模式 λ `λ { (p , q) → refl }` 在元变量未定时不能检查；改成带签名的逐点引理（`dot₃-mix-pt`）+ 分量形式的外延引理（`sumX-ext`）。
- `x` 是变元时 `at₃ A x` 不归约（`Mat₃` 是柯里化的，位置是 pair）：需要桥接引理（`at₃-prj` / `at₃-basis`）。
- `inSpan (λ _ → a₀) a` 里的生成元个数 `m` 不会被定下来：写 `λ (_ : Fin 1) → …`。
- **别凭印象写数量和事实**：上面 ①–④ 全是 oracle / 内核抓到的。「py 全枚举先行」这条规则这次直接救了四回。
- 工具：本机 `/tmp/hk2/ag.sh` 把报错截到 10 行，关键信息（「when checking that … has type …」）被切掉；`/tmp/hk2/ag_full.sh` 打全。
  逐行括号深度追踪（`/tmp/hk2/probe-rank3/depth_trace.py`）比眼睛数可靠：这次又抓到 3 处，外加两次替换时把外层 `trans` 弄丢。
  这些是 /tmp 下的临时件，重启后没了。

**下一步**：F-T7 平面容量（dim W = 2，14 个平面型）——立项书标为「很大，建议等容量–剖面探针给出方向后再定」。
[未验证·路线推测] 同一机制把超平面换成余维 2 的子空间时，界是 dim V + (最小秩) − 1，但「非零 A 的切片不是四个秩一项之和」这一类最小秩事实
要另证（M29 只做到两片）。核对动作：先在 oracle 里对 dim 6 的子空间抽样算切片的最小片数。
**它不改进什么**：没有新的下界数字；F-T6 的结论（N + 10 ≤ r）对库内已知的分解（Laderman）只给出 N ≤ 13。'''

# ---------------------------------------------------------------- 立项书
OLD_L1 = ("| F-T6 | **直线容量**：对 ⟨3,3,3⟩ 的分解与首因子 a₀，落在 span{a₀} 里的项数 ≤ r − 3·rank(a₀) | F-T1、F-T5 | 未做。大。两半：用 `capacity-span`（W = span{a₀}，V = a₀ 的核）；"
          "证切片张量 tr(a₀ b c) 的下界 3·rank(a₀)（M23 `SpanGen.bound` 一类）。**不改进数字**，只是第一条带具体下界的容量约束进内核 |\n")
NEW_L1 = ("| F-T6 | **直线容量**（2026-11-28 已改正）：对 ⟨3,3,3⟩ 的 r 项分解与 a₀ ≠ 0，首因子与 a₀ 成比例的项数 N 满足 **N + 10 ≤ r**。"
          "原式「≤ r − 3·rank(a₀)」是错的：3·rank(a₀) 是切片 a₀ᵀ ⊗ I₃ 自身的秩，不是限制后张量的下界；"
          "且 `capacity-span` 的 ι 只能把位置映到位置，套不到矩阵空间的超平面上 | F-T1（`rank-drops` / `yesCnt`）、F-T5a（★ `det₃-sum₂`）；"
          "**没有用到** 5b / 5c | ✅ **M36** `Matrix3HyperplaneGF3.agda`（795 行，PROVEN §二十六）：★ `SL-not-2`（非零 A 的切片不是两个秩一项之和）、"
          "★ `rank-slice` / `hyp-decomp`（限制到超平面项数不变）、★★ `hyp-le10`（限制后至少 10 项 = dim V + 3 − 1）、★★ `line-capacity`。"
          "10 不是最优（证书给 16，未进内核）。**不改进数字**：对 Laderman 分解只读出 N ≤ 13，实测 23 个首因子两两不成比例（N ≤ 1） |\n")
OLD_L2 = ("F-T6 只用到「a₀ 的秩」与切片下界, 不以 5b / 5c 为前置 [未验证·路线推测; 核对: 先读 TensorRankHK2GF3 里 2×2 的对应论证] |")
NEW_L2 = ("（2026-11-28 追记: F-T6 已做 = M36, 实际只用到 5a 的 ★ `det₃-sum₂`, 没有用到 5b / 5c; 这里原先设想的「切片下界」不是正确的形式, 见 F-T6 行） |")
OLD_L3 = "→ F-T6（直线容量：第一条带具体下界的容量约束）→"
NEW_L3 = "→ F-T6 ✅（M36: 直线容量 N + 10 ≤ r，第一条带具体下界的容量约束）→"

# ---------------------------------------------------------------- 检查件 README
OLD_R = ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3PiecesOf.agda   "
         "# PROVEN §二十五 追加 (M35 piecesOf / Σ-rank-budget; Laderman 27 ≤ Σ 秩 ≤ 31)\n")
NEW_R = OLD_R + ("  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckMatrix3Hyperplane.agda   "
                 "# PROVEN §二十六 追加 (M36 直线容量: Laderman 上 N = 1, 1 + 10 ≤ 23; 离线 N = 0; 9 项 → ⊥)\n")

rw(os.path.join(ROOT, 'PROVEN.md'), [(OLD_P, NEW_P)], append=(TAIL_P, SEC))
rw(os.path.join(ROOT, 'docs/plan/matrix-rank-line-plan.md'), [(OLD_L1, NEW_L1), (OLD_L2, NEW_L2), (OLD_L3, NEW_L3)])
rw('/Users/zesheng/work/checks/README.txt', [(OLD_R, NEW_R)])
