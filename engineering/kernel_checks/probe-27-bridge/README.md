# probe-27-bridge —「27 状态机 ↔ 736 轨道 / 808,704 平面」研究记录（2026-12-15）

**问题**：勘误文档里的阻塞项「736 轨道 / 808,704 坏平面与 27 状态机的等价映射」能不能做，缺什么。

**结论（先写）**：两边之间**没有规范映射**，按字面读的「等价」是假的；本地也没有任何定义把它连起来。
真正共有的对象是 **F₂₇**（嵌入 M₃(F₃) 的 144 份），不是状态机的转移。下面每个数字都是程序全枚举算出来的。

## 两侧到底是什么

| | 27 状态机 | 736 轨道 / 808,704 平面 |
|---|---|---|
| 载体 | `State27 = GF(3)^3`，即 `GF27` 的 27 个元素 | 9 维矩阵空间 `M₃(F₃)`（3⁹ = 19,683 个点）的**子空间** |
| 作用 | `frob27`（x ↦ x³）+ `stepAt27 j`（第 j 坐标 +1） | `GL₃(F₃)×GL₃(F₃)`（⋊转置） |
| 轨道数 | **1**（转移群阶 81 = 27 × 3；只用 frob 是 11 条） | **736**（按维数 0–9：1, 3, 14, 84, 266, 266, 84, 14, 3, 1；工程证书，本目录不重算） |

27 个点在任何群作用下的轨道数 ≤ 27，所以「736 = 27 状态机的轨道」不可能成立。
27 状态机自身恰一条轨道这件事已进内核：`Logic.Reach27.reach27-all`。

## 808,704 的结构（全枚举，`probe_bridge.py` 22 项全过）

- 可逆 3×3 矩阵 11,232 个；没有 F₃ 特征值的 3,456 个 = 8 个不可约特征多项式 × 432。
- 嵌入 `M₃(F₃)` 的 F₂₇ 共 **144** 份（每个 27 元、乘法封闭、非零元全可逆、各含 24 个无特征值矩阵；11,232 = 144 × 78）。
- 过单位阵 I 的全可逆平面 **576** 个（过直线 F₃·I 的平面共 3,280 个）；每个嵌入 F₂₇ 恰含 4 个 → 576 = 4 × 144。
- `span{I,N}` 全可逆 ⟺ N 没有 F₃ 特征值；每个过 I 的全可逆平面恰含 6 个无特征值矩阵 → 3,456 = 6 × 576。
- 全部全可逆平面按双计数得 808,704 = 11,232 × 576 ÷ 8，三种数法的算术一致；占平面总数 8,069,620 的 10.02%。
  ⚠ 双计数里「过任一可逆矩阵 A 的全可逆平面数都等于过 I 的」这一步**只是抽样核对**（A6：每隔 94 个取一个，共 123 个可逆矩阵；全查要 11232 × 3280 × 8 次行列式），其余各条是全枚举。
- 台账代表元 `span{022110100, 020100001}` 全可逆，`det(xA+yB) = x³ + x²y + 2xy² + y³` 逐点成立。
- 能找到的**唯一**结构桥：对 144 份嵌入 F₂₇ 各取生成元 N，恰 26 个 P ∈ GL₃ 使 `P N P⁻¹ = N³`——状态机的 Frobenius 在矩阵侧由共轭实现；三个坐标步进（平移）不是线性的，不能由左/右乘法实现。

## 文件

| 文件 | 作用 |
|---|---|
| `probe_bridge.py` | 全枚举核对（只读、零外部依赖，约 2 分钟；23 项）；输出见 `probe_bridge.log` |
| `gen_diff3.py` | 生成 `src/Sovereign/Logic/Reach27.agda` 的 `diff3` 表；`--check` 逐字对账，`--write` 回写 |
| `neg_control.sh` + `neg/Neg*.agda` | 内核负控制：10 份错误断言必须被 `[UnequalTerms]` 拒绝（同时核对报错内容，不只看退出码）。最后三份是关系代数律的：次序写反的反序律、写错的吸收律、把恒等关系当成零元 |

复现（仓库根目录）：

```bash
python3 -I engineering/kernel_checks/probe-27-bridge/probe_bridge.py
python3 -I engineering/kernel_checks/probe-27-bridge/gen_diff3.py --check
bash engineering/kernel_checks/probe-27-bridge/neg_control.sh          # 缺省用 ~/.local/bin/agda（10 份，须看到 NEG_CONTROLS_ALL_REJECTED）
```

## 内核里现在有什么（截至 2026-12-15）

| 陈述 | 状态 | 位置 |
|---|---|---|
| 27 状态机在自身转移下恰一条轨道 | ✓ 内核 | `Logic.Reach27.reach27-all` |
| 无 F₃ 特征值的 3×3 矩阵 = 3,456（枚举计数） | ✓ 内核 | `Logic.OrbitCount27.noEigCount-3456` |
| 可逆 3×3 矩阵 = 11,232（枚举计数）= 闭式 `GL3` | ✓ 内核 | `Logic.MatrixEnum27.invCount-11232`、`invCount≡GL3` |
| 过 I 的全可逆平面的规范代表元 = 576（枚举计数） | ✓ 内核 | `Logic.MatrixEnum27.planeRepCount-576` |
| span{I,N} 全可逆 ⟺ N 无 F₃ 特征值（N₁₁ = 0；内核对 3⁸ = 6,561 个 N 逐点判定） | ✓ 内核 | `Logic.PlaneEig27.allInv-IN≡noEig` |
| 规范代表元 ∧ 无特征值的 N = 576（枚举计数，与 `planeRepCount` 逐层相等） | ✓ 内核 | `Logic.PlaneEig27.eigRepCount-576`、`eigRepCount≡planeRepCount` |
| `11232 × 576 ≡ 8 × 808704` | ✓ 内核（**算术**，不是计数定理） | `Logic.MatrixEnum27.invCount·planeRepCount` |
| `Rel27` 的关系代数律：外延性、布尔代数律、复合的结合 / 分配 / 单位 / 零、逆关系（**表层面**的等式） | ✓ 内核 | `Logic.Rel27Algebra`（`rel27-ext`、`rel27-compose-assoc`、`rel27-converse-compose` 等） |
| 复合不可交换（「下标 1 坐标步进」表 × 「Frobenius」表；证明形式的负控制） | ✓ 内核 | `CheckState27.chk-rel27-compose-noncomm` |
| 规范代表元 ↔ 过 I 的 2 维子空间；双重计数 | ✗ 只有 Python（全枚举；但「过任一可逆矩阵的平面数相同」只抽了 123 个） | `probe_bridge.py` 的 A5/A6/A7/B2/B2b/B5 |
| 全可逆平面共 808,704 个 | ✗ 只有 Python（内核里 `OrbitCount27.badPlanes` 只是算术式） | 台账 PROVEN §二十三 实测事实 4 |
| 平面总数 8,069,620 | ✗ 只有公式（Python 也没全枚举） | `OrbitCount27.totalPlanes` |
| 嵌入的 F₂₇ 共 144 份；3,456 = 24 × 144 | ✗ 只有 Python（内核里有 M40 的一份） | `Algebra.LinearAlgebra.Matrix3F27GF3` |
| 736 条子空间轨道 | ✗ 只有工程证书（三重程序核验） | PROVEN §二十一 A-T3 |
| 转移群阶 81、729 个格子的 11 条轨道 | ✗ 只有 Python | `probe_bridge.py` C5/C6 |

## 剩余的可做项（原子分解；成本是我的估计）

| # | 原子 | 复用 | 成本 |
|---|---|---|---|
| 1 | `OrbitCount27` 的三个算术名（`GL3` 已接上；`totalPlanes`、`badPlanes`）在文档里保持「算术式」标注 | — | 已做（头注） |
| 2 | 808,704 的**双重计数**进内核：每个全可逆平面恰 8 个可逆矩阵 + 过任一可逆矩阵的平面数相同 | 核对结果：`BurnsideFiber.fiberSize` / `fiberSize-count`、`Lagrange.fiber-count` 有；3×3 矩阵乘法 / 逆 / 结合律**库里没有** | 高（估计 800–1500 行）：先补 3×3 的 `mul` / `assoc` / `inv` |
| 3 | `span{I,N}` 全可逆 ⟺ N 无特征值 进内核 | `Relation27.decBoolEq` / `isYes-holds`、`sumℕ-cong` | 已做（2026-12-15）：`Logic.PlaneEig27.allInv-IN≡noEig`，内核 3⁸ 逐点判定；为什么成立的数乘论证未进内核 |
| 4 | 嵌入 F₂₇ 共 144 份进内核 | M40 只有一份的具体数据，没有「嵌入」的一般概念 | 中高 [未验证·路线推测：先定义「嵌入」，再定如何数] |
| 5 | 转移群 `FinGroup 81` + `OrbitPartition.#orbits ≡ 1`、729 个格子 11 条轨道 | `FinGroup n` 是表驱动（`_⊙_` / `ε` / `inv` + 五条律）；`Action` 在 `OrbitStabilizer` | 中（估计 300+ 行）[未验证·路线推测：`#orbits` 的定义没读到，动手前先读 `OrbitPartition`] |
| 6 | 27×27 关系的分类：平移不变关系 ≅ `State27` 的子集（2^27）；再 Frobenius 不变 ≅ 11 条 frob 轨道的子集（2^11） | `Relation27`、`Rel27Count`、`Transition27` 的 `frob27-fixed-count` / `frob27-nonfixed-count` 与 8 个 `frob27-cycle*` | 中 [未验证·路线推测：先证 8 个循环见证两两不交且穷尽 `State27`；2^11 目前只有 Python] |
| 7 | `Rel27` 上的关系代数律（复合结合律、复合对并的分配律、逆关系） | `Relation27` 的 `rel27-compose-holds→/←`、`rel27-compose-idˡ/ʳ→/←`、`isYes-holds`；stdlib `Data.Bool.Properties`（吸收律 `∨-abs-∧` / `∧-abs-∨`、`⇔→≡` 都现成；De Morgan 不在那里，逐案 `refl`） | 已做（2026-12-15）：`Logic.Rel27Algebra`，全部是表层面等式。没做：需要排中律的律、第 6 行的分类层 |

736 本身不可能靠内核暴力枚举（F₃⁹ 的子空间共 13,721,229,088 个），只能停在工程证书。

## 边界

- 本目录全部是**工程件**，不在 `src` 里，不是内核定理；`probe_bridge.py` 的断言由 Python 给出。
- 736 与逐维分布取自台账与工程证书，本目录没有重算。
- `probe_bridge.log` 是 2026-12-15 的一次运行输出，与 `probe-capacity/*.log` 同样入库作读数记录；重跑以复现命令为准。
