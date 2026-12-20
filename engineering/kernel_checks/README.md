# engineering/kernel_checks/ — 内核检查件（M16–M57）

**是什么**：矩阵乘法指数 / 秩下界线各里程碑的独立检查件，一个文件对应 `PROVEN.md` 的一节。典型的检查件做三件事：

1. 把库内定理的主签名**逐字重述**——检查件里的类型与库内类型一字不差，编译才通过；
2. 在库内真实的数据上让**内核归约**出读数（例如 Laderman 的 23 项分解限制到某个子空间上得到 `9 ≤ 23`）；
3. **负对照**：把界减去一项，必须被内核拒绝（写成 `… → ⊥` 的函数）。

**不是什么**：不属于库（不在 `src/` 里），不进 `sovereign.agda-lib`，不被全库门禁扫描；检查件通过**不增加**任何库内定理。
它们的作用是防止「散文比代码说得多」（AGENTS.md「散文断言规则」）：PROVEN 里写的读数，必须有一个能编译的文件把它钉在内核上。

## 运行

```
cd <仓库根>
AGDA=agda bash engineering/kernel_checks/run_checks.sh              # 全部
AGDA=agda bash engineering/kernel_checks/run_checks.sh CheckM22     # 只跑指定的（不带 .agda）
```

- 前提：Agda 2.9.0-nightly + standard-library 2.4 + cubical（与 `sovereign.agda-lib` 一致），且库内被 import 的模块接口已经编译（`_build/`）。
  新机器上先跑全库门禁 `engineering/check_all_modules_parallel.sh`（或至少编译 `src/Sovereign/Algebra/LinearAlgebra/` 下被 import 的模块），
  否则检查件会连带编译库模块——那才是重活（见 PROVEN §三十九 的读数: 单模块峰值 4 GB 以上）。
- 判据：退出码 0 **且**检查件自身的警告 / 错误行数为 0；全部通过才打印 `ALL_PASS`。日志在 `${TMPDIR:-/tmp}/sovereign-kernel-checks/`。
- 一次只编一个，不要并行。
- 手工运行单个（与 `run_checks.sh` 等价）：

```
agda --no-write-interfaces -i src -i engineering/kernel_checks engineering/kernel_checks/CheckM22.agda
```

  include 路径给错了会报 `ModuleNameDoesntMatchFileName`；检查件首行的 OPTIONS 必须带 `--cubical`（仓库外 / 库外的文件 import 本库模块会报 `InfectiveImport`）。

## 实测（2026-11-29，macOS，Agda 2.9.0-nightly，库接口现成，顺序编译）

35 个检查件全部通过（退出码 0、自身警告 / 错误 0），合计 95 秒；最慢的三个：CheckTensorRankLeaves3Heavy 9s, CheckTensorRankTransport 4s, CheckBudgetProfile 3s。
第一次在新机器上跑不含库的编译时间。

## 文件 ↔ PROVEN

| 检查件 | PROVEN | 内容（取自原 README.txt 的批注） |
|---|---|---|
| `CheckM16B.agda` | §十五 | M16: `rank-lower`、`check-lower-strassen` 的签名重述（`2 * 2 ≤ 7`） |
| `CheckM16C.agda` | §十五 | M16: `rank-mul`、`rank-pow`、`rank-strassen-pow`、`rank-strassen²`、`strassen-certificate`、`rank-one` 的导出类型逐字复核; 展平下界作用在张量幂上（闭实例 `16 ≤ 49`） |
| `CheckM16D.agda` | §十五 | M16: `strassen-saving`、`saving-above`、`exactness₃`、`boundary-strassen` 的签名重述与三个闭实例（`Saving₃ 17 6`、`Saving₃ 3 1`、`Saving₃ 23 8`） |
| `CheckM17.agda` | §十六 | M17: 8 个主签名逐字核对（Laderman 23 项秩分解） |
| `CheckM18.agda` | §十七 | M18: 电路模型与双线性归约陈述层的主签名核对 |
| `CheckM19.agda` | §十八 | M19: 稀疏加权层的主签名核对 |
| `CheckM20.agda` | §十九 | M20: 限制界词汇与零秩抽取的主签名核对 |
| `CheckM21.agda` | §二十 | M21: 稀疏定律的有限口径——主签名逐字重述 |
| `CheckM22.agda` | §二十一 | (M22) |
| `CheckHK2.agda` | §二十二 | (M23 / M24 / M24-a) |
| `CheckBudgetProfile.agda` | §二十四 | (M26 剖面算术 / M27 秩预算) |
| `CheckCapacity.agda` | §二十四 | (M25 容量引理) |
| `CheckLadermanPieces.agda` | §二十四 | 追加 (M28 Laderman 片块表) |
| `CheckMatrix3Cross.agda` | §二十五 | 追加 (M30 第二块 交叉子式 / 带符号行列式恒等式) |
| `CheckMatrix3Det.agda` | §二十五 | (M29 3×3 行列式 / 子式) |
| `CheckMatrix3Factor2.agda` | §二十五 | 追加 (M31 factor₂ / factor₁) |
| `CheckMatrix3Factor23.agda` | §二十五 | 追加 (M32 factor₂₃) |
| `CheckMatrix3PiecesOf.agda` | §二十五 | 追加 (M35 piecesOf / Σ-rank-budget; Laderman 27 ≤ Σ 秩 ≤ 31) |
| `CheckMatrix3Rank.agda` | §二十五 | 追加 (M33 RankF / rankF; Laderman 17/4/2, Σ = 31) |
| `CheckMatrix3SigmaRank.agda` | §二十五 | 追加 (M34 Σ-rank; Laderman Σ 秩 = 31, 30 片拼不出) |
| `CheckMatrix3SumOf.agda` | §二十五 | 追加 (M30 第一块 SumOf / 拼接引理) |
| `CheckMatrix3Hyperplane.agda` | §二十六 | 追加 (M36 直线容量: Laderman 上 N = 1, 1 + 10 ≤ 23; 离线 N = 0; 9 项 → ⊥) |
| `CheckTensorRankLower11.agda` | §二十七 | 追加 (M37 全空间下界 11: Laderman 11 ≤ 23; 展平对 9 项无异议而新界导出矛盾) |
| `CheckMatrix3SliceRank.agda` | §二十八 | (M39 切片秩 = 3·rk: E₀₀ 的 3 项切片分解取等, 2 项 ⟹ ⊥; I₃ 的 8 项 ⟹ ⊥) |
| `CheckMatrix3Subspace.agda` | §二十八 | (M38 一般子空间容量: 10 项 ⟹ ⊥; cap-sub 在 V = span{I₃} 上: 迹为零的首因子 N + 9 ≤ r) |
| `CheckMatrix3F27.agda` | §二十九 | (M40 F27 容量: 内核在 Laderman 上归约出 N = 1, 1 + 11 ≤ 23; w₀ 满足三条方程, I₃ 不满足) |
| `CheckTensorRankForced3.agda` | §三十 | (M41 forced product 试验田: 轨道 5 上 9 ≤ r; Laderman 的限制上 9 ≤ 23; 8 项 ⟹ ⊥; 初等机制只给 4) |
| `CheckTensorRankForced3b.agda` | §三十一 | (M43 forced product 轨道 20: 12 ≤ r; Laderman 的限制上 12 ≤ 23; 11 项 ⟹ ⊥; 初等机制只给 5; ⑤ M42 的通用 Normalize3 接受轨道 5 的读法) |
| `CheckTensorRankForcedExact.agda` | §三十二 | (M44 精确秩: T₂₀ 的 12 项分解与 11 项 ⟹ ⊥ 并排; T₅ 的 9 项分解与 8 项 ⟹ ⊥; 分解的读数由内核归约给出) |
| `CheckTensorRankLeaf.agda` | §三十三 | (M45 / M46 degenerate 与一级回溯: 轨道 19 / 22 上 9 ≤ r、轨道 28 / 63 上 10 ≤ r 的签名重述与 Laderman 限制上的读数; 8 项 / 9 项 ⟹ ⊥; V₁₉ 的基与 V₅ 的坐标、ω₂₈ 的候选由内核归约读出) |
| `CheckTensorRankBacktrack.agda` | §三十四 | (M49–M51 一般 mask 的回溯树: d = 2 的六条回溯条目 8 / 10 / 11 / 10 / 11 / 12 ≤ r 的签名重述; path-nth 的方向与两片叶子的 mask 读数; Laderman 的限制上六个界 ≤ 23; 每个平面少一项 ⟹ ⊥; 直线界读出 3 / 6 / 9; drops / rank-pad′ / inj-≤ 在具体数据上的读数) |
| `CheckTensorRankPlaneFlat.agda` | §三十五 | (M52 / M53: 三条直线与七个展平平面的界 3 / 6 / 9 与 6 / 6 / 9 / 9 / 9 / 9 / 9 的签名重述; 子矩阵证书的读数; Laderman 的限制上十个界 ≤ 23; 每个子空间少一项 ⟹ ⊥; 1 ≤ d ≤ 2 的 17 条的界并排) |
| `CheckTensorRankTransport.agda` | §三十六 | (M49 增补 / M54 / M55: 三条恒等式与两条搬运定理、孩子表、单射 mask 与 ★ leaf′、d = 3 的 18 条回溯轻条目的签名重述; 轨道 23 的块 4 上一点的三个读数 0 / 0 / 1（修正公式成立、第一版不成立）; M41 的 B₅ 的三个位置; Laderman 的限制上 18 个界 ≤ 23; 每个子空间少一项 ⟹ ⊥) |
| `CheckTensorRankLeaves3Rest.agda` | §三十七 | (M56 / M57: d = 3 的 39 条 degenerate 与 4 条 flatten 条目的界 11 / 11 / 12 与 9 的签名重述; 第一条的 eqB、restrict-basis、SubMatrix.bound 在 e = 3 上的签名; Laderman 的限制上 43 个界 ≤ 23; 每个子空间少一项 ⟹ ⊥) |
| `CheckTensorRankLeaves3Heavy.agda` | §三十九 | (M55 的 18 个重条目分册: 界 11 / 12 / 13 的签名重述; Laderman 的限制上 18 个界 ≤ 23; 每个子空间少一项 ⟹ ⊥) |
| `CheckMethodChain.agda` | — | (方法论依赖链九个新模块的检查件: `FrobeniusIter` / `NewtonIdentity` / `DiscriminantMatch` / `WitnessViaFrobenius` / `BoundaryFrobenius` / `BoundarySquare` / `EigenPowerNorm` / `FrobIterC4`（GF(9) 桥）/ `FrobIterBridge27`（状态层桥）的顶层签名逐字重述（106 条）+ Newton 抽象部分在 ℤ 实例上的转写（2 条; PROVEN 尚未登记）; 97 条闭读数（数由 Python 镜像算出并全枚举核对）; 闭包见证 12 条; 机器生成, 生成器 / 30 份负对照 / 闭包实测在 `probe-method-chain/`; 2026-12-20) |

## 子目录与其它文件

- `run_checks.sh`：上面那个汇总脚本。
- `probe-method-chain/`（方法论依赖链, 2026-12-20）：`CheckMethodChain.agda` 与 30 份负对照的生成器 `gen_method_chain.py`、负对照驱动 `run_neg_controls.py`、闭包实测 `measure_closure.py`（`agda --dependency-graph`，R1–R20）；说明见它的 `README.md`。
- `probe-capacity/`（PROVEN §二十三 / §二十四）与 `probe-ft7/`（立项书 F-T7 的前置分析）：会话级的探索脚本与日志，
  原样保存，不保证可重跑；说明见各自的 `NOTES.txt` / 脚本头注释。
- `proto-idem_oracle.py`：互补幂等恒等式的 oracle 原型（M23 / M24 之前的数值实现）。

## 2026-11-29 入库时的改动

- 位置：原 `~/work/checks/`（M22–M57，27 个）与 `/tmp/m16exp`、`/tmp/m17chk`、`/tmp/m21chk`（M16–M21，8 个）；说明原来是 `README.txt`，改写成本文件。
- 三个文件改了陈旧引用（库后来变了，警告在 `run_checks.sh` 的判据下算不通过），其余逐字节未动：
  - `CheckM16B.agda`：`TensorRankFlattenGF3` 不再导出 `RankLE₃`（由 `TensorRankGF3` 导出），从 `using` 里删掉；
  - `CheckM16D.agda`、`CheckTensorRankLower11.agda`：`≤-step` 自 stdlib 2.0 起弃用，换成 `m≤n⇒m≤1+n`（类型相同）。
- `CheckTensorRankTree.agda`（PROVEN §三十三 引用）在 M47 / M48 退役时已删，由 `CheckTensorRankBacktrack.agda` 取代；
  当时的日志在 `archive/scratch-2026-11/hk2/probe-rank3/m47/CheckTensorRankTree.log`。

## 相关

- `engineering/dupscan.py`：写新 Agda 件之前的手工重名扫描（本机没有 `proof_dag` 时替代 AGENTS.md 硬性前置 ②）。
  用法（在仓库根）：`python3 engineering/dupscan.py <文件.agda> [<文件.agda> …]`；输出 `完全相同的签名数: 0` 才算过。
- `engineering/hooks/pre-commit`：本地自检钩子的安装源（拦「只剩删除」与「边截边读」两类事故）。
  安装：`cp engineering/hooks/pre-commit .git/hooks/pre-commit && chmod +x .git/hooks/pre-commit`。
- `archive/scratch-2026-11/`：过程代码归档（搬运清单在它的 `_move/MANIFEST.tsv`）。
