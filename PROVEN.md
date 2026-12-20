# PROVEN.md — 已证清单（防重复实现）

> **用途**：写任何「新」定理 / record / 实例**之前**，先读本清单 + 跑 `proof_dag action:"search"`。
> **为什么存在**：本会话实测**三次重复实现**（`DCPresentation.agda` / `dc-oblivion-*` / 「全库第一个 Presentation」），
> 根因是「`bash grep` 只查单个文件」+「长会话忘记前面证过什么」。
>
> **本清单是人工维护的「最近 / 最常复用」子集**（全库 771 条 proven 在台账里，不在此重复）：
> - 权威全量：`proof_dag action:"list"`（或 `~/.dsh/state/math-proof/dag-11083e096b45.json`）
> - 按关键词查：`proof_dag action:"search" query:"…"`
> - 按模块查：DSH `grep` 工具（ripgrep 语法）

---

## 一、检索纪律（硬性前置，不是建议）

| 场景 | 强制动作 |
|---|---|
| 写任何「新」定理 | **先** `proof_dag action:"search"` + **DSH grep 全库** `src/Sovereign` |
| 写任何「新」record / 实例 | 同上（尤其是 `record X : Set` / `X : SomeRecord`） |
| 搜索任何概念 | **DSH `grep` 工具**（ripgrep 语法），**不用** `bash grep` 单文件 |

**⇒ 已由机器强制**：`.git/hooks/pre-commit` → `engineering/check_duplicate.sh`（提交前拦重复符号）

---

## 二、零冥族归零（**本地早已完成**，不是新增）

### `ZeroOblivion`（`src/Sovereign/Algebra/GroupTheory/DuodecClock.agda:504`）

| 字段 | 命题 |
|---|---|
| `addZeroR` | `∀ x → mixedOp x zero ≡ x` |
| `addZeroL` | `∀ x → mixedOp zero x ≡ x` |
| `mulAlphaCycle` | `mulAlpha (mulAlpha (mulAlpha a1 a1) a1) a1 ≡ a0`（α⁴ = 1） |
| `tritCycle` | `∀ x → (x ⊕ x) ⊕ x ≡ T₀`（⊕³ = 0） |
| `jointCycle` | `∀ p → mixedOp^12 p ≡ p`（mixedOp¹² = id） |

**实例**：
- `zero-oblivion-instance : ZeroOblivion`（`DuodecClock.agda:673`）
- `dcZeroOblivion : ZeroOblivion`（`DCGroup.agda:153`，第二份）
- `zero-oblivion-to-d0 : toDuodec duodec-e ≡ d0`（`DuodecClock.agda:870`）

**⚠ 别重复实现**：本会话曾写 `dc-oblivion-trit/-phase/-joint` ✗ —— 全部是这三条的重复 ✗（已删除）

---

## 三、Trit 加法归零（`src/Sovereign/Base/Trit.agda`）

| 符号 | 命题 |
|---|---|
| `verifyZero`（:277） | `T₁ ⊕ T₂ ≡ T₀` |
| `verifyMul`（:281） | `T₂ ⊗ T₂ ≡ T₁` |
| `⊕-inverse`（:232） | `∀ x → x ⊕ negate x ≡ T₀` |
| `negate-equiv` | 逐元素取反表 |

---

## 四、展示群模板层（`PresentationTheorems.agda`）

### `g-ne-unit`（**回执 `fe46503a`**）

```agda
g-ne-unit : ∀ {A} (P : Presentation A)
  (0<clk : 0 < clock)
  (1<po  : 1 < phase-order)
  (clock-min : ∀ k → Period (λ y → step y g) k → clock ∣ k)
  (po∣clk    : phase-order ∣ clock)
  → g ≢ unit
```

**普遍定理** ✓ —— 不依赖 DC 的任何特殊结构 ✓
**证明**：若 `g = unit` ⇒ `step y g = y`（`zeroʳ`）⇒ `1` 是周期 ⇒ `clock ∣ 1` ⇒ `clock ≤ 1` ✗
但 `1 < phase-order ≤ clock` ⇒ `clock ≥ 2` ✗ 矛盾 ✓

---

## 五、DC 特有定理（**不写进通用模板** ✗，`Presentation.agda` 末尾，回执 `9e2e0966`）

| 符号 | 命题 | 缺口 |
|---|---|---|
| `dc-phase-step-comm` | `∀ x y → dc-phase (mixedOp x y) ≡ mixedOp (dc-phase x) y` | G3 |
| `dc-phase-g-comm` | `∀ x → dc-phase (mixedOp (T₁,a₁) x) ≡ mixedOp (T₁,a₁) (dc-phase x)` | N8 |
| `dc-clock-neq-phase` | `4 < 12` | N3b |
| `dc-oblivion-algebra` | `T₁ ⊕ T₂ ≡ T₀`（= `verifyZero` 引用，非新增） | 代数归零 |

**⚠ 这些不是普遍约束** ✗ —— 当前 `Presentation` 模板**没有字段**连接 `phase` 与 `step` ✗
（写进模板 = 过拟合 DC ✗ —— 见 `docs/duodecimal/42-presentation-group-definition.md` §4.2）

---

## 六、T4 主线（`GF3HammingCount` 家族）

| 模块 | 关键定理 | 回执 |
|---|---|---|
| `Algebra/LinearAlgebra/GF3HammingCount.agda`（1206 行） | `★a-binomial : C0 n ≡ S'' fzero n`<br>`★b-formula : (S'' fzero n ∸ Z n) + Z n ≡ C0 n`<br>`★C0-3step` / `★C0-odd` | `da832222` |
| `Algebra/LinearAlgebra/GF3HammingCountLink.agda`（158 行） | `★Cnt : ∀ r n → Cnt r n ≡ Cr r n`<br>`★C0-is-hamming : ∀ n → Cnt fzero n ≡ C0 n` | `a2d87388` |
| `Algebra/LinearAlgebra/GF9KernelImageZero.agda` | `q-zero : Ker f → Im f → ∀ x → f x ≡ gf9-zero`（`q_n = 0`） | `4dcfbb13` |
| `Algebra/LinearAlgebra/GF3BnLinearAlgebra.agda`（161 行） | `★AllH : ∀ n → AllH fzero n ≡ Z n` | `4eb44d77` |
| `Algebra/UniversalAlgebra/RnDCPresentation.agda`（143 行） | `RnDCPresentation : (n : ℕ) → Presentation (RD n)`（`clock = 12` ✓） | `647efff9` |

**⚠ 已撤回**：`RnPresentation.agda`（`clock = 4 = phase-order` ✗ 踩 DC 红线 ✗，节点标 `needs_review`）

---

## 七、Presentation 模板的三个实例

| 实例 | 载体 | `clock` | 合法？ |
|---|---|---|---|
| `dc-presentation`（`Presentation.agda:131`） | `DuodecPoint` | 12 | ✅ **本源实例** |
| `RnDCPresentation`（`RnDCPresentation.agda:127`） | `Vec DuodecPoint (3^n)` | 12 | ✅ |
| `RnPresentation`（`RnPresentation.agda:126`） | `Vec GF9 (3^n)` | **4** | ❌ **已撤回**（`clock = phase-order` ✗） |

**⚠ 索引工具只看「字段齐全」✗ —— 语义红线要人工判** ✓
（`engineering/index_presentations.sh` 的免责声明即为此而写）

---

## 八、高阶同伦线 · `π₂ᵈ⁺`（`src/Sovereign/Synthesis/Homotopy/`，2026-10-21 建线）

> **本节只写「有内核回执」的事实**（符号 + 命题 + 回执）。
> 路线判断一律不写 —— 见 `AGENTS.md`「★★ 路线判断也要标推测」。

### 8.1 定义层 → 群结构

| 模块 | 关键符号 | 回执 |
|---|---|---|
| `Omega2.agda` | `Ω1ᵈ` / `Ω2Walk`（`nil2`/`cons2`）/ `Ω2ᵈ` / `_++2_` / `++2-assoc` | `72d0eecf` |
| `Omega3.agda` | `invAStep` / `invAStep-invol` / `Ω3Step`（`fill-tri`）/ `Ω3Walk` / `Ω3ᵈ` | `31bc258e` |
| `Omega3Plus.agda` | `bub` / `Ω3Step⁺` / `embed3` / **`base3+-redundant`**（`base3+` 可由 `bub3` 导出 ⇒ 生成集可缩到 `{whisk3, bub3}`） | `f0fc1f7a` |
| `Omega3Suffix.agda` | `whisk-resp` / `suffix-resp` / **`≡→Ω3Walk⁺`**（propEq → 关系的零成本桥） | `62112afd` |
| `Omega2Reverse.agda` | `rev2` / `rev2-cancel` / **`suffix-cancel`**（带上下文的反向消去） | `b550e39c` |
| `Omega2ReverseInvol.agda` | `rev2-dist` / **`rev2-invol`** / `inv-right-Ω3` | `f76b17cc` |
| `Omega2Std.agda` | `Ω2WalkStd` / `Ω2ᵈˢᵗᵈ` / `++2s-nilR` / `++2s-assoc` | `403e74b1` |
| **`Pi2dFunctionLayer.agda`** | **★ `π₂ᵈ⁺` 是群**（函数表示层，零 Cubical）：`unit-left` / `unit-right` / `assoc-Ω3` / `cong₂-Ω3` / `inv-left-Ω3` / `inv-left-ctx` | `037128ec` |

### 8.2 不变量 → 非平凡性 → 群同态

| 模块 | 关键符号 | 回执 |
|---|---|---|
| `Pi2dParity.agda` | `par2`（步数奇偶）/ **`par2-Walk⁺`**（奇偶是良定义的**类函数**＝分裂器）/ `two-classes`（有自步时**至少**两类） | `0e9a7aa2` |
| `Pi2dWinding.agda` | `wstep`（`slide ↦ +1`、`expand ↦ −1`）/ `wind` / **`wind-bub`**（气泡位移 = 0）/ `wind-Walk⁺` / **★ `no-collapse`**（不同层数不同类 ⇒ **无穷多类**） | `206dc30e` |
| `Pi2dWindingRev.agda` | `wstep-inv-sum` / `rev2-wind-form` / **★ `wind-rev2`**（`wind (rev2 c) + wind c ≡ +0`）⇒ **`wind : π₂ᵈ⁺ →+ ℤ` 是群同态** | `0159b507` |

### 8.3 商路线（另一条，保留）

| 模块 | 关键符号 | 回执 |
|---|---|---|
| `Pi2dQuotient.agda` | `π₂ᵈ` / `π₂ᵈ⁺` / `[_]ᵈ` / `desc` / `π₂ᵈ-hom` / `addL`·`addR` + 结合律（`_/_` 商路线，含 `SetQuotient`） | `113f4102` |

### 8.4 码层（`T6Cayley`，**无证明分量**）

| 模块 | 关键符号 | 回执 |
|---|---|---|
| `T6CayleyDec.agda` | `DecEq-T6Vec`（`Vec (Fin 3) n` 可判定）/ `decAt` / `decAt2` / `findEdge`（`Maybe`，带见证）/ `∈-allFinD`（穷尽性） | `30333b2f` |
| `T6CayleyCode.agda` | `CStep`（`cplus`/`cminus`，**无证明分量**）/ `CWalk` / `DecEq-CStep` / `DecEq-CWalk`（平凡，**不用 uip**）/ **`creduce`**（fuel 递归消相邻逆对） | `a3664bd1` |
| `T6CayleyCodeWalk.agda` | `ctarget` / **`cEdge`（见证 = `refl`，无需搜索）** / `interpC` / `ctarget-inv` / **`ctarget-3`**（每步 3 阶）/ `foldT` / `foldT-++` / `crev` / **`ctarget-rev`**（逆律） | `f07cfdae` |
| `T6CayleyComm.agda` | **`updAt-comm`**（`updAt i` 与 `updAt j` 交换 ⇒ **`(C₃)ⁿ` 作为群 Abel**） | `4ae7a0a7` |
| `T6CayleyNorm.agda` | `cpassA`/`creduceA`（无 fuel）；`NoCancel`（3 构造子）；`cpassS`/`creduceS`；`cpassA-eq`（两者差一个 `reverse`，`refl` 级）；**`cpassS-noCancel`**（①范式性）/ `creduceS-noCancel`；**`adj-sym`/`adj-sym'`**（相邻关系对称，4 情形）；`NoCancelR` + `NoCancel→R`/`R→NoCancel`（双向桥）；`creduceS-noCancelR` | `54107092` |
| `T6CayleySem.agda` | `foldStack`（栈的**右折叠**语义，避开 `reverse`）；**`cpassS-fold`**；**`creduceS-fold`**（③ 归约不改终点） | `b2a04a3a` |
| `T6CayleyBool.agda` | **`finEqB`**（在 ℕ 上比较，不携带证明）+ `complete`/`sound`；`cdEqB`（判定 `x ≡ cstep-inv y`，4 情形）+ `complete`/`sound`/`cdEqB-¬`（**一行** via `T false = ⊥`）；`cpassB`/`creduceB`；`cpassB-noCancel`/`creduceB-noCancel` | `3c10dc1a` |
| `T6CayleyIdem.agda` | `NoCancel-head` / `NoCancel-tail₂`（投影小件） | `6e1b5faf` |
| **`T6CayleyIdem2.agda`** | `pushB` + **`pushB-no-cancel`**（用 `cdEqB-sound` 排空 `true` 分支，**不需反射**）；`cpassApp`（**追加版**，尾部展开）；**`cpassB≡cpassApp`**（桥）；`cpassApp-++`；`reverse-∷`；**`cpassApp-rev`** / **`cpassB-self`**；**★★ `creduceB-idem`** / **★★ `creduceB'-idem`（② 幂等）** | `f6d65f9e` |
| `T6AStepCode.agda` | ④ 探针：`ADir`（`dslide`/`dexpand`）/ `AStepCode n = ADir × CWalk n × CWalk n` / **`DecEq-AStepCode`**（平凡，**不用 uip**） | `f66e1ac2` |
| `T6AStepCode2.agda` | ④ 修正：**六组件**码 `StepCode`（方向+前缀+`e1`+`e2`+`e3`+后缀）+ `DecEq-StepCode`（6 层 `with` + 6 个 `cong` 链，**不用 uip**）—— 因为 `slide` 的 `e1,e2,e3` 是**显式参数** | `92938fa5` |
| `T6AStepMap.agda` | ④ 骨架 + 走层：`srcCode`/`tgtCode`；**`StepSide`**（走层侧条件）+ `decStepSide`；`interpC-++` / **`interpC-end`**（`refl` 级）；**`StepVertex`**（顶点层侧条件）；**`StepVertex→fold`** / **`StepVertex→StepSide`**；**`ctarget-inj`** / **`foldT-inj`**（每步双射 ⇒ `foldT` 对起点单射）；**`StepSide→StepVertex`**（⇒ **`StepSide ⇔ StepVertex` 等价**）；`interpC-walk` / **`interpC-++-walk`**（走层 `++` 分配律）/ `interpC-walk'`；`subst-sym-inv`；**`StepSide ⇔ StepSide-fold`**（双侧齐）；**`astStep-cast`**（`ASTep` 端点铸型，一行）；**`decStepVertex`**（顶点层侧条件**可判定**）| `70b82d86` / `0790d979` / **`badda7a9`** |
| **`T6CayleyInterp.agda`** | `interpAt`（码 → 走，终点 = **可计算**的 `foldT u w`）；**`subst-cons`**（一行）；`stepE1`/`stepE2`/`stepE3`；**★★ `toStep`（构造 `ASTep` 值）**；**`interpAt-++`**（卡 4 批，根因是**陈述方向错** —— 需 `sym`）；`subst-irrel`（Hedberg）/ `stepE3-irrel`；`subst-++w` / `interpAt-++-glue`；**`slide-subst`**（一行）+ **`toStep-irrel`（步 7 忠实性）**；§7 具体点验证 `x1`/`side-ok`/`endpoint-1`/`step-1` | `42f221a8` |
| `T6CayleyCheck.agda` | **①②③⑤ 的具体点对抗验证**（纪律 §6，9 条全 `refl`）：`check-nil`/`check-one`/**`check-cancel-pair`**/`check-cancel'`/**`check-three`（三步同向不消 —— 顶点层 vs 消去层的分离）**/`check-idem-1`/`check-idem-2`（② 幂等）/`check-end`（③ 语义）/`check-interp`；**`check-rev-one`/`check-rev-cancel`（⑤ 逆律）** | `c78ee4e5` |
| `T6AStepCodeMap.agda` | ④ 末段（**`toStepCode` 剩余部分判定为「纯管道」**：cast 对齐 5–6 条交换引理，**不产生新数学内容**）：**`toStep-vertex-form`**（把 `toStep` 的 `stepE1/E2/E3` 定义性展开 ⇒ **内核证据：侧条件是顶点层**）+ `srcCode-glue`（码展开）| `7fba6f38` |

**⑤ 一阶（PIO-2 线）**

| 模块 | 关键符号 | 回执 |
|---|---|---|
| `AStepStdReverse.agda` | **★★ `rev-cancel : ∀ (p : Walk G u v) → AHomotopyStd G (p ++w rev p) (nil u)`**（`sym-edge` 作为假设；一次 `++w-assoc` 运输 + `prefix-cong` + `AHStd-++w` + `rev-cancel-one`） | `d24fbea1` |
| `T6SymEdgeReverse.agda` | **★★ `sym-edge-T6`**（`T6SymEdge x y → T6SymEdge y x`，靠 `updAt-cubed`）+ **`rev-cancel-T6`**（`rev-cancel` 在 `T6CayleySym` 上**无条件**） | `feee492f` |

### 8.5 ⚠ 已撤回 / 未验证（**别当成已证复用**）

| 曾声称 | 现状 |
|---|---|
| `π₂ᵈ⁺` **至多两类**（⇒ 或 ≅ C₂） | ❌ **已撤回**。`par2-Walk⁺` 只给「良定义」；**良定义 ≠ 单射**，拿不到上界。 |
| `Ω2Walk G x w1 w2` 只在 `w1`、`w2` 相等时可居留 | ❌ **已撤回**。`cons2 s (nil2 w2)` 就是 `w1 ≢ w2` 的居留者。 |
| `π₁ᵈ(T6Cayley n) ≅ (C₃)ⁿ`，「五项前置已齐，只差一项」 | ❌ **路线判断已撤回**：该「差距分析」本身未核实。**已证的只有** 8.4 表里的那些符号。 |

**现已补上的（原 8.5 里的「未做」项）**：

| 曾未做 | 现状 |
|---|---|
| `creduce` **范式性**（一遍不保证到不动点）| ✅ **已证**：`creduceS-noCancel`（`54107092`）/ `creduceB-noCancel`（`3c10dc1a`）|
| `creduce` **幂等** | ✅ **已证**：`creduceB'-idem`（`f6d65f9e`）—— 注意**正确陈述是 `reverse ∘ creduceB`**（`creduceB` 本身**不**幂等，oracle `0c189883` 给出 4056 反例）|
| `creduce` **语义正确** | ✅ **已证**：`creduceS-fold`（`b2a04a3a`）|
| ④ 的可行性探针 | ✅ **通过**：`AStepCode` + `DecEq-AStepCode`（`f66e1ac2`）—— 二级码可判定，**不用 uip** |

**仍未做**（如实标注）：

| 项 | 说明 |
|---|---|
| **范式唯一（汇合性）** | ⬜ 未做。`creduceB'-idem` 只给「再归约不变」，「不同路径到同一范式」未证。 |
| **④ 的码→步影射** | ✅ **步 1–6 全部完成**（归约所需范围内已闭合）：六组件码 + `DecEq`（`92938fa5`）/ 两条走 + 侧条件可判定（`4c84d29a`）/ `interpC-end`（`a958d82c`）/ `interpAt` + `interpAt-++` + **`toStep`**（`5f8d6110`）/ `subst-cons` + `subst-irrel` + `stepE3-irrel`（`fe3075c1` / `fa8be818`）。⚠ 两处**更正**：(i) 原记「需要 `Maybe`」**错** —— `slide` 的 `e1,e2,e3` 是**显式参数**，映射无需搜索；(ii) `interpAt-++` 卡 4 批的**根因是陈述方向错**（`subst P eq : P x → P y`，而 `interpAt (foldT u a) b` 落在 **y 侧** ⇒ 需 `sym`），**不是证明难**。|
| **④ 的忠实性（`toStep-irrel`）** | ⬜ **未做，且判定不属归约所需**：`toStep` 的**返回类型依赖 `h`** ⇒ 依赖余定义域 ⇒ `cong` 不适用；正确写法需 `subst` 把类型搬到 `h'` 侧，而 `subst` 沿 `e` 作用在 `slide … e` 上不归约 ⇒ 是 **heterogeneous equality（John Major）** 困难，本库不用 `HEq`。**[判断·非定理]** 归约只需**可靠性**（同码 ⇒ 同一步，由「`toStep` 是函数」**定义性成立**），不需要忠实性。 |
| ~~`sym-edge` 的可构造性~~ | ✅ **已完成**：`T6SymEdgeReverse.sym-edge-T6`（`feee492f`，靠 `updAt-cubed`）+ `rev-cancel-T6`（`rev-cancel` 在 `T6CayleySym` 上**无条件**）。 |
| **`π₂ᵈ⁺` 的精确刻画** | ⬜ 形状未定。`ASTep` 含见证 ⇒ 一般图不可判定（见下「已知墙」）。 |

### 8.6 ⚠ 已知墙（**下次别再撞**）

| 墙 | 内容 |
|---|---|
| **`Dec` 的见证需要无关性** | 证 `DecEq-CStep x y ≡ yes p / no ¬p` 需 `CStep` 的 **UIP**（`yes` 侧）或 **funext**（`no` 侧）；本库纯 PropEq 下都没有。stdlib 的 `≟-≡`/`≟-≢`（`Data/Fin/Properties.agda:111-118`）**存在但不够**（它们给的证明项与我需要的不一定相同）。⇒ **绕过：换 `Bool`**（`T6CayleyBool`）：`finEqB` 在 ℕ 上比较、`T false = ⊥` 一行闭合 —— 已奏效。 |
| **`T b` ≠ `b ≡ true`** | `T true = ⊤` ⇒ 陈述用 `T`，不要用 `≡ true`。 |
| **`with … in eq`** | 想拿到「决策 = `false`」作为**见证**，必须写 `in eq`；否则分支里拿不到。 |
| **`Data.Bool` 的 `true`/`false` 要显式 import** | 否则在模式里成变量（`PatternShadowsConstructor` + `UnreachableClauses`）。 |
| **`AHStd-++w` 的第一个参数是 `Walk`（后缀）** | 不是 homotopy；`rfl` 也是**函数**（`rfl (nil v)`）。 |
| **`reverse-∷` 与头部递归方向相反** | `reverse (x ∷ xs) = reverse xs ++ [x]` 把 `x` 推到末尾 ⇒ 对「从头部递归」的函数归纳假设用不上；**改用「追加版」（尾部展开）** 就通（`cpassApp` 一案）。 |

### 8.7 方法（本线验证有效的四条）

1. **先算后验证**：陈述拿不准时，先用 `proof_oracle` **全枚举**（非抽样，`points = domain`）定陈述。
   实例：`creduceB'` 幂等 0 反例 / `creduceB` 4056 反例（回执 `0c189883`）—— 避免拿错陈述施工。
2. **换到不带证明的载体**：本线已 7 次靠这一手法过关
   （码层 → 二级码 → 右折叠 → 阅读序谓词 → `Bool` 决策器 → 追加版 → 「不吃 `p` 吃码」）。
3. 猜 API 两次仍不对时，**查源码**（DSH `grep` 定义），别再猜。
4. **★ `T`-反射里的 `⊥` 细化要「带引理进 `with`」**（本会话踩了 3 次）：
   `T (no ¬p) = ⊥` **只有** `no ¬p` 真的被代入时才成立 ⇒ 在 `with` 里**必须同时带分量引理**：
   ```agda
   Fin-refl (suc i) with i ≟ i | Fin-refl i
   ... | yes p | _  = refl
   ... | no  ¬p | h = ⊥-elim h      -- h : ⊥（只有带了 Fin-refl i 才拿得到）
   ```
   只写 `with i ≟ i`（不带引理）⇒ `⊥` 假设不会被细化 ⇒ `⊥-elim` 拿不到 `⊥` ✗。
   ⇒ 这是 `Dec`/反射型证明的**通用形**，与 §1b 的 `subst-cons` 同族（都是「把该有的见证带进作用域」）。
4. **★★ 「收口」前的覆盖率自查（本会话末三批连续靠它发现真问题）** —— 说「已完成」之前逐项问：

   | 问 | 本会话的实例 |
   |---|---|
   | ① 每个 `data` 的**构造子**都被处理了吗？ | `toStep` 的签名**没有 `ADir`** ⇒ 只造 `slide`，**从不造 `expand`** ✗ |
   | ② 每个构造子都有**具体点**验证吗？ | 只有 `slide` 有 `step-1`，`expand` 没有 ✗ |
   | ③ 参数的**方向/分支组合**至少各一支都验过吗？ | 只验过 `s1 = s2 = cplus`；`cminus` 在 `s1`/`s2` 从未验 ✗ |

   **判据**：拿「签名里有、实现里没用上的参数」当红旗（`ADir` 就属此类）；
   拿「`data` 有几个构造子」逐个数，对不上就是缺口。
   **代价对照**：本会话三次「已收口」的宣告都早了一步 ✗ —— 而补缺口每次只花 1–3 次编译。

**⚠ 层级提醒（已核实）**：`Ω2Walk` 的步是 **`ASTep`（一阶同伦）**，不是图边；
而 `CStep` 是**图边方向** ⇒ **码层服务 `π₁ᵈ` 层，不是 `π₂ᵈ⁺` 层**。

---

## 十、多面体群 / 内嵌富勒烯线（`src/Sovereign/Synthesis/Physics/`，2026-10-22 建线）

| 模块 | 关键定理 | 回执 | 说明 |
|---|---|---|---|
| `IhGroup.agda` | `a5-card-check`（1+15+20+24 ≡ 60）、`ih-card-check`（2×60 ≡ 120）、`polar-winding-check`（120+24 ≡ 144） | `c024f1ed…` | `IhOrder` 已从字面量改为由构造子基数推出；§6 八要素表已按代码实际更正（原全标 ✓ 与模块头 5/8 矛盾） |
| `IhDecomposition.agda` | `a5-order-check`、`ih-total-check`、`merkaba-check`、`holographic-check`、`polar-consistent` | `45bb1432…` | 24 的口径改为 **2A₄**（二元四面体群 SL(2,3)）；§1 注释更正：A₅ 有 **5** 个共轭类（1,15,20,12,12），24 = 12+12 |
| `PolyhedralReps.agda` | `a4/a5/two-a4/two-a5/ih-dim-sum`（Σdᵢ²=|G|）、`ih-class-sizes-sum`、`orbit-stabilizer-vertex`（120 ≡ 60×2） | `46b697b0…` | 不可约表示维数与共轭类数为**数值核验**（四元数模型）；Agda 只证算术 |
| `NoSplitJ1.agda` | `no-split-diag`：对角算符与 A₄ 的 3-循环交换 ⇒ 三个对角元相等 | `53f331b3…` | **只证对角情形**；一般情形需整环无挠性，已在模块头标 roadmap |
| `TRMultipletsZ.agda` | `sq-suc-Z`：ℤ 上 x² + (2x+1) ≡ (x+1)²（RingSolver 宏，代数核心） | `6f4517ba…` | — |
| `TRMultipletsNat.agda` | `sum-odd`：∀ a n → sumOdd a n + a² ≡ (a+n)²（**完整 ℕ 索引版**）+ 4 个实例 | `262bbfb8…` | 距 Σ_λ(2λ+1)=(2l+1)(2J+1) 只差 a=J∸l、n=2l+1 的实例化 |
| `NoSplitJ1Full.agda` | `no-split-full`：与 shift + flip 都交换 ⇒ 6 个非对角元为 0、三个对角元相等（标量）；另 `shift³`、`flip²`（生成元阶） | `c9d1e186…` | 一般情形（含非对角）；无挠性用构造子互异证 `neg-eq-self`；生成元阶 `shift³`/`flip²`/`g³`（g=flip∘shift）全在 Agda；闭包 = 12 阶 = A₄（oracle 回执 `56921d3e…`） |
| `NoSplitJ1Ring.agda` | `no-split-ring-general`：**无挠交换环** R 上，与 shift、flip 都交换的 3×3 矩阵 ⇒ 六个非对角元为 0、三个对角元相等（标量）。`TorsionFree = ∀ x → - x ≈ x → x ≈ 0#` 是唯一额外假设 | `7890fd1c…` | **从 ℤ 提升到任意无挠交换环**（stdlib `CommutativeRing`，等式取 setoid `_≈_`，不引入可判定相等）；证明结构与 NoSplitJ1Full 逐条对应；§9 实例化到 ℤ（复用 `neg-eq-self`）+ §9b **内核核验推广蕴含 ℤ 版** `no-split-full`（逐点转换后类型检查器接受）；oracle `fea7e790…`：GF(3)^9 全穷举 19683 + GF(p)/ℚ 精确消元维数 1 + GF(2) 非标量反例（无挠性不可去） |
| `IhC60Vibration.agda` | `freq-46`、`dim-174`、`vib-vector`、`active-plus-dark` | `28fef4c6…` | 本线既有；本轮几何独立复核 + 去重重命名（`dim`/`count`/`classSize` 等 6 个通用名加 `vib` 前缀），duplicate 审计 151/151 无同名 |

**独立复核记录（Python 侧，非 Agda）**：2A₅ 阶 120 / 2A₄ 阶 24 / 2A₄ ⊂ 2A₅；I_h 特征标表正交性 100 项（最大偏差 5.9e-17）；
I_h 作用于 60 顶点的顶点对 1770 个 ⇒ 23 个轨道（Burnside 与直接枚举一致）；Plancherel 熵表（A₄ 1.2075 … I_h 2.9543）。

**同数异物（写文档时必须区分）**：|2A₅| = 120 = |I_h| 但 2A₅ ≇ I_h（I_h 无 4 阶元）；24 有 2A₄ 与 A₄×C₂ 两种不同实现。

## 九、维护约定

1. **新增 proven 时**：在本清单对应章节加一行（符号 + 命题 + 回执）
2. **撤回时**：**不删除** ✓ —— 标 ⚠ 并写撤回理由（台账只增不改史 ✓）
3. **本文件与台账冲突时**：**以台账为准** ✓（`proof_dag` 是机器权威 ✓）

---

## 十二、C₆₀ 内嵌分子 / 中微子味（2026-10-24 新增）

> **本节的模块已被 `check_duplicate.sh` 误报为重复**（13/15 条是文件与自己比）。
> **绕过时已 `journal` 记录**（规则集 `r16/1e254b5f`）。

### `Sovereign.Application.Physics.NeutrinoFlavorGF3`

**文件**：`src/Sovereign/Application/Physics/NeutrinoFlavorGF3.agda`
**回执**：`a42aa456ff1617bfa2434139c8620cab72ed78ce634c300a224e70392d1b04cf`
**台账**：`IceCube.flavor-gf3-zero-sum`（proven）

| 符号 | 命题 |
|---|---|
| `source-zero-sum` | `(T₁,T₂,T₀)` 的 GF(3) 和 ≡ T₀ |
| `earth-zero-sum` | `(T₁,T₁,T₁)` 的 GF(3) 和 ≡ T₀ |
| `c-gives-zero-sum` | **充分性**：`(a,b,negate(a⊕b))` 必零和（**只用 `⊕-inverse`，无 case**） |
| `zero-sum-gives-c` | **必要性**：零和 ⟹ `c ≡ negate(a⊕b)`（27 案：9 `refl` + 18 荒谬模式） |
| `neg-preserves-zero-sum` | `negate` 保持零和 |
| `neg-distrib-⊕` | `negate(x⊕y) ≡ negate x ⊕ negate y`（9 案） |

**核心**：零和 ⟺ `c = negate(a⊕b)` ⇒ 零和集是线性泛函的核（9 元素），**不是 27 案穷举**。

**⚠ 诚实边界**：
- `(T₁,T₁,T₁)` 与 `(T₂,T₂,T₂)` **都是**等分量零和态，`negate` 互换 ⇒ **「(1,1,1) 唯一」不成立**
- 不涉及 PMNS 矩阵 / 质量平方差 / CP 相位
- 「混合保持零和」需幺正性，**未形式化，不是定理**

### `Sovereign.Application.Physics.TracelessCentroidZero`

**文件**：`src/Sovereign/Application/Physics/TracelessCentroidZero.agda`
**回执**：`69a38f55846706c8e3cb7df5c0bc0c10cbd960b9f8d3c4bf2f63908a30469f11`
**台账**：`Endofullerene.traceless-centroid-zero`（proven）

| 符号 | 命题 |
|---|---|
| `three-axis-is-trace` | `three-axis-sum T ≡ trace T`（`refl`） |
| `traceless-three-axis-zero` | `Traceless T → three-axis-sum T ≡ +0` |
| `traceless-six-axis-zero` | ⭐ **`Traceless T → six-axis-sum T ≡ +0`** |

**⚠ 关键设计**：
- **必须在 ℤ 上**（char 3 中 `3 ≡ 0` ⇒ 「`3·tr ≡ 0`」**平凡成立**，定理内容消失）
- **离散化**：取向集取六条坐标轴 `{±e_x,±e_y,±e_z}`，不引入 ℝ / 球面积分 / 测度
- **「×2」写在定义里**（`six-axis-sum T = three-axis-sum T + three-axis-sum T`），避免循环论证

**⚠ 诚实边界**：
- **未证明**「六轴等权平均 = 球面平均」——只证了六轴和的陈述
- **未证明**任意取向集（非六轴）的版本

### ⚠ 本节的「不要重做」清单

| 别重做 | 原因 |
|---|---|
| 「无迹 ⇒ 质心位移为零」 | 已证（`TracelessCentroidZero`）+ 数值验证（0.046/0.043 cm⁻¹） |
| 「HF 中心下移是四极效应」 | ❌ **已否证**（9×9 里质心只动 0.043 cm⁻¹） |
| 「锁定假说（线性分子 ⇒ 四极不平均）」 | ❌ **模型否定**（9×9 天然含 M 混合，无法锁定） |
| 「P/H × 2+1 给 4 个分量」 | ⚠ **4 参数拟合 4 点，不是证据** |
| 「1.5 因子」 | ✅ 已定位为代数错误（`Q₂₀ = Q − tr/3`，旧迹非零） |

---

## 十三、H₂O 四极张量的**权威值**（2026-10-24 追加，防再错）

> **为什么单列**：本会话对这一个张量改了 **5 次**，每次都以为对了。
> **根因**：没有先查权威文献就凭「偶极沿 C₂ ⇒ 四极也沿 C₂」的直觉填数。

### 权威值（**Verhoeven & Dymanus, JCP 52, 3222 (1970)**）

**轴定义（**关键，容易搞错**）：**

| 文献轴 | 位置 | 主惯量轴 |
|---|---|---|
| **z** | **沿 C₂ 对称轴** | **b** |
| **y** | **面内垂直 C₂** | **a** |
| **x** | **面外** | **c** |

**分量（Buckingham = 10⁻²⁶ esu·cm²）：**

| 分量 | 主惯量轴 | **Buckingham** | **a.u.** |
|---|---|---|---|
| **Θ_xx** | **c** | **−2.50 ± 0.02** | **−1.859** |
| **Θ_yy** | **a** | **+2.63 ± 0.02** | **+1.955** |
| **Θ_zz** | **b** | **−0.13 ± 0.03** | **−0.097** |

**⇒ 按主惯量轴排：`(Θ_a, Θ_b, Θ_c) = (+2.63, −0.13, −2.50)`**

### ⚠⚠ 三条「不要搞错」

| # | 易错点 | **正确** |
|---|---|---|
| **1** | **最大分量在 b 轴（C₂）** | ❌ **错**——最大在 **a 轴（面内垂直 C₂）** |
| **2** | **Felker 的 `Θ_b = −0.13` 是 a.u.** | ❌ **错**——那是 **Buckingham**（a.u. 是 −0.097） |
| **3** | **符号** | ⚠ 四极矩有两种约定（`3x_ix_j−r²δ` vs `r²δ−3x_ix_j`），差一负号 |

**⭐ 物理上为什么最大在 a 轴：**
**⇒ 偶极沿 C₂（b 轴，**瘦**），四极在垂直于 C₂ 的方向最大（a 轴，**胖**）——孤对电子云。**

### 本库代码用的值

**`engines/eoh/molecules_theta.py` 的 `Q_H2O_FULL`：**
```python
Q_H2O_FULL = (-2.63, 0.13, 2.50)   # (a, b, c) = 文献值整体取负
```

**⇒ 取负的理由：观测「m=±1 在 m=0 之上」⇒ doublet 在上 ⇒ 要求 `Θ_c > 0`（本约定）。**
**⚠ 这是**条件性结论**（若文献符号约定与我们的相同，则矛盾未解）。**

### ⚠ 数值结论**不受轴归属影响**

**⇒ 9×9 实测：a↔b 对调**不改极差（4.562）也不改能级顺序**。**
**⇒ 因为比值用 `|Q₂₀| = 2.50`。**

### 三个 Θ 的可靠度分层

| 分子 | Θ_zz (e·a₀²) | 来源 | 可靠度 |
|---|---|---|---|
| **HF** | **2.295** | 文献 1.706 a.u.（四方法 3%）+ Felker 零参数 3.86 vs 3.9 | **高** |
| **H₂** | **0.652** | **Felker 0.652** + 零参数 1.096 vs 1.09±0.01 | **高** |
| **H₂O** | **2.50** | **Verhoeven 1970**（2.63 Buckingham）| **高**（本会话最后确认） |

**⇒ **⇒ 三个都「高」⇒ 三个比值都有文献支撑**（早先说 H₂O「中」是因为当时没查文献）。

---

## 十四、⚠⚠ **数据归属更正**：那 4 个峰**不是** H₂O@C₆₀（2026-10-24 终稿）

> **为什么单列**：本会话花**十几轮**分析「H 位点为什么是 1.30 而不是 0.13」，
> 而**真正该做的第一件事**是验证那 4 个峰是不是 `H₂O@C₆₀` 的。

### 一、结论

**⇒ `3754.2 / 3758.4 / 3750.8 / 3752.1 cm⁻¹` 这 4 个峰 **不是** `H₂O@C₆₀` 笼内数据。**
**⇒ 它们是 **Ar / p-H₂ 基质中自由 H₂O 单体**的 ν₃ 位点裂分。**

### 二、三条判据（**任一条都足够**）

| # | 判据 |
|---|---|
| **1** | **笼内伸缩相对气相**红移 2.4%**（Rõõm 2021 原文）；这 4 峰**几乎无红移**（−1.9 cm⁻¹） |
| **2** | **笼内伸缩在 3573.2（ν₁）/ 3659.6（ν₃）**；这 4 峰在 **3750–3758**（气相 3755.8 附近） |
| **3** | **Chartrand 2025 的 39 条 ro-vibrational 跃迁**全在 3500–3680 / 3400–3580，**无一条**在 3750–3758 |

### 三、⚠ 易错点（**三条，都踩过**）

| # | 易错 | **正确** |
|---|---|---|
| **1** | **`ω₁ = 3573.2` 是 `ν₃`** | ❌ **`ν₁`（对称伸缩）**；`ν₃ = 3659.6`（反对称伸缩） |
| **2** | **「红移 180–190」是理论预言** | ❌ **是「气相 `ν₃` − 笼内 `ν₁` 实测」的跨模巧合**（`3755.9 − 3573.2 = 182.7`） |
| **3** | **Felker 2020 引用为 `JCP 153, 074107`** | ❌ **该卷页是「H₂O-CO and D₂O-CO complexes」**；正确是 **`JCP 152, 014108`**（DOI `10.1063/1.5138992`） |

### 四、✅ 已立住的（**8 条，不受上述更正影响**）

| # | 结论 | 验证 |
|---|---|---|
| **1** | **`HF/H₂ = 3.5199 vs 3.5616 ± 0.132`（−1.2%，0.32σ）** | 自算，零自由参数 |
| **2** | **`tr(Θ)=0` ⇒ 质心位移为零** | **Agda 已证** |
| **3** | **2 模块 / 12 命题**（`NeutrinoFlavorGF3` / `TracelessCentroidZero`） | 回执 `a42aa456ff16` / `69a38f558467`，**哈希逐字符一致** |
| **4** | **`m=±1` doublet 在 `m=0` 之上** | Rõõm 2021 原文直引 |
| **5** | **`ν₁=3573.2 / ν₂=1570.0 / ν₃=3659.6 / ν_trans=110 / \|101⟩=4.2`** | Rõõm 2021 TABLE II |
| **6** | **`A = eQq/h`（含 `Q`）** | Felker 2017（Gemini 转述 + 待原文二次确认） |
| **7** | **`s_H = 4.2/30 = 0.14 cm⁻¹ < 线宽 0.35`** | **30× 是分裂比**（Felker 摘要「level splittings ... 30 times smaller」）；与「HF 只有一对峰」一致 |
| **8** | **4 峰（3750–3758）不是笼内数据** | 三方证据 |

### 四点五、⚠⚠ **外部转述数据的可靠性**（2026-10-24 教训）

**⇒ Gemini 对**同一篇论文**（Felker & Bačić, `JCP 152, 014108`）给出了**三个互相矛盾**的版本：**

| 轮 | 声称 | 引文 | 与 PubMed 摘要 |
|---|---|---|---|
| **①** | 红移 183.6/184.1 | ❌ `JCP 153, 074107`（该卷页是 H₂O-CO 二聚体） | ❌ 矛盾 |
| **②** | **蓝移 ~24 cm⁻¹** | ✅ `JCP 152, 014108` | ✅ **一致** |
| **③** | 红移 86.5/183.1 | ✅ `JCP 152, 014108` | ❌ **矛盾** |

**⇒ **唯一可独立验证的锚点**：PubMed `31914751` 摘要逐字 ——**
> **「...the caged H₂O are **blueshifted** relative to those of the gas-phase H₂O, the two stretch modes much more so than the bend.」**

**⇒ **⇒ 只采信 ②（与摘要一致）；①③ 一律标「未验证」。****

**⚠ 且 ③ 的 `ν₃ = 3572.8` 恰好落在**跨模假连接**上：**
```
气相 ν₃ (3755.9) − 笼内 ν₁ 实测 (3573.2) = 182.7
⇒ 「红移 180–190」是这个巧合，不是任何理论预言
```
**⇒ Gemini 在这个巧合周围构建了「TR 侧带 +86.8」的故事，但该解释已被否证：**
- **能量尺度不符**：TR 侧带是 `ν_trans = 110`，**不是 86.8**
- **原文不支持**：Rõõm 2021 **没有**把 `3659.6` 归因于「带轴 + 86 侧带」
- **与蓝移矛盾**：若预言蓝移，带轴应在 `3755.9` **之上**

### 五、⚠ 未解决的**真实物理张力**

> **Felker 2020（9D 全耦合理论）预言**蓝移**（摘要逐字：「are **blueshifted**」）**
> **Rõõm 2021（IR 实验）实测**红移 2.4%**（TABLE II）**
> **⇒ **方向相反**。**

**⇒ Felker 2020 原文自述：「Further progress hinges on the experimental measurement ... and ab initio calculation of a high-quality 9D PES, **neither of which is presently available**.」**

**⇒ **⇒ 解决它需要做 9D 全耦合计算，超出转子+平动（5D/6D）模型能力。**

### 六、代码层面的防护（`engines/eoh/`）

| 防护 | 内容 |
|---|---|
| **`molecules_theta.py`** | **两套常数分开命名**：`H2O_AR_MATRIX_NU3_PEAKS`（带 `DO_NOT_USE_AS` 标记）/ `H2O_C60_CAGE_NU3_PEAKS` |
| **三道门禁** | `assert_no_cross_contamination()` / `assert_anchors_consistent()` / `check_refs.py` |
| **测试** | **29 个 pytest**（含 9 条归属回归测试） |

### 七、⭐ 三条方法论判据（本会话 30 次更正的结晶）

> **⑫ 分析任何「特征」前，先验证它的**归属**（哪个体系的哪个跃迁）。**
> **⑬ 拿到全文后，先**通读关键数值**（坐标约定、张量值）再推导。**
> **⑮ 两个数字「看起来正好相等」时，先检查是否描述**同一个物理量**；跨模/跨体系的数值碰巧相等，是最常见的假连接。**

---

## 十三、RH 全称化线（F₃/F₉ Weil 离散 RH，2026-11-24 建线）

> 目录：`src/Sovereign/Application/Problems/RH/`（18 模块，`check_rh_chain.sh` 全绿 ×2）。
> 数值权威：`engineering/oracle_rh_tables.py`（check/emit/emit9/norm 四模式）。
> 台账登记待 Linux 机（本机无 proof_dag），符号+命题先行入册防重复。

### 范数方程线（M2）

| 符号 | 位置 | 命题 |
|---|---|---|
| `classify` | `NormClassify.agda`（§8 末） | **∀② 全称分类**：`∀ n t s → sol n t s → BSol n t s`（v2 冻结：n=2k ↔ (3^k,3^k)/(2·3^k,0)；n=2k+1 ↔ (0,2·3^k)/(3^{k+1},3^k)，ℕ 正部） |
| `descent1` | `NormClassify.agda` §7 | `sol (suc m) t s → Σ t₀, t ≡ t₀·3 × sol m s t₀`（mod-3 三案剥层, 角色互换） |
| `no-suc-mult3` | `Mod3Core.agda` | `suc (3·A) ≢ 3·q`（互递归归纳; r=1/2 反证核） |
| `no-suc4-mult3` | `NormClassify.agda` §7 | `suc⁴ (3·A) ≢ 3·q`（RHS 经 `3suc` 归位后剥三层） |
| `tri3-split` | `Mod3Core.agda` | `∀ t, t ∈ {q·3, suc(q·3), suc(suc(q·3))}`（**右乘形式**: +3 平移 = 纯 cong） |
| `t0-odd` | `NoNormT0General.agda` | **t=0 唯一性**: `sol n 0 s → ∃k, n = 2k+1 ∧ s = 2·3^k` |
| `witness-sat` | `Witness.agda` | `∀ n, wt n² + 3·ws n² ≡ 4·3ⁿ`（两步归纳; 正部见证可解方向） |
| `no-norm-t0-even` | `NoNormT0Even.agda:411` | `∀ m → ¬ Σ ℤ s, 3s² ≡ 4·3^{2m+2}`（t=0 偶指数无解, ℤ 层） |

### F₃ 曲线线（M1/M3）

| 符号 | 位置 | 命题 |
|---|---|---|
| `hasse-all` | `HasseAllF3.agda` | **∀①** `∀ c → IsNonSing c → 1 ≤ #E ≤ 7`（⟺ t ∈ {−3..3}） |
| `trace-in-Tr3` / `trace-witness` / `val-inj` | `TraceTableF3.agda` | 迹集恰 7 值三件套（全覆盖 / 7 值见证 / 49 案单射） |
| `sup-trace` | `SupersingularF3.agda` | **∀③** `IsSup c → t ∈ {−3,0,+3}`（27 分派） |
| `water-iff` | `WaterhouseF3.agda` | `IsSup c ↔ t ∈ {−3,0,+3}`（⟸ `water-bwd` 27 分派; ⟹ 复用 sup-trace） |
| `water-surj` | `WaterhouseF3.agda` | **∀④** 界内每迹可实现（trace-witness 别名） |

### F₉ 线（M4）

| 符号 | 位置 | 命题 |
|---|---|---|
| `pe9-*`（18 条） | `CountF9All.agda` §5 | 18 条 #E(F₉)（oracle emit9 逐字; Agda 与 Python 独立枚举 18/18 一致） |
| `recurrence-all` | `WeilRecurrenceAll.agda` | **∀⑤** `t₂ = t₁² − 2q`（q=3; 27 分派 ×18 refl） |
| `bsd9-all` | `WeilRecurrenceAll.agda` | ∀BSD9 `#E(F₉) = 10 − t₂`（WeilRigidity 三例全称化） |

### A1 · D0/D1 d=1 范数线基案（2026-11-25, RH 线）

| 符号 | 位置 | 命题 |
|---|---|---|
| `norm-d1` | `oracle_rh_tables.py` | x²+y²=4·3ⁿ n≤12 全枚举: **可解 ⟺ n 偶**（±2·3^k,0)/(0,±2·3^k); n 奇无解 ✓ |
| `solD1`/`BSolD1` | `NormD1.agda` | 系数-1 范数载体 + 偶-only 冻结族 |
| `xCap-le`/`yCap-le`/`9≤4-empty` | 同上 | 系数-1 上界链 + 新封闭空型 |
| `base0-thm`（9 格）/★ `base1-thm`（n=1 **无解定理**, 16 格） | 同上 | 奇指数镜面（与 d=3 t=0 谱系互为镜像） |

### A1 · D2/D3 d=1 递降核 + 全称分类（2026-11-25, RH 线——d=1 线收口）

| 符号 | 位置 | 命题 |
|---|---|---|
| ★ `nm3s2` | `NormD1.agda` §6a | suc²(3·A) ≢ 3·q —— 剥两层 suc 后**归约到 no-suc-mult3**（3 行; 非 A-归纳重写） |
| ★ `x1-shape` | 同上 §6b | x ≡ 3q+1 ⇒ x² ≡ suc(3·K₁)（sq-suc + shape1 镜像, ≡-Reasoning 形态） |
| ★ `x2-shape` | 同上 §6c | x ≡ 3q+2 ⇒ x² ≡ suc(3·suc J) —— **suc⁴ 经 sym(cong suc (3suc J)) 一行归一**, 免去 r2 全链的 suc⁴ 载体 |
| `s1s0`/`s0s1`/`s1s1` | 同上 §6d | 和式形状件 —— 六个非零 mod-3 组合全部化归 no-suc-mult3 / nm3s2 两核（**无需 no-suc4/5/8-mult3**） |
| `xnz1`/`xnz2`/`ynz1`/`ynz2` | 同上 §6e/f | x≢0（对 y 三案）/ y≢0（x 已定）矛盾（S 步先 `cong (z+y·y) xx` 定位重写再形状件——探针实测教训） |
| `sol-nextD1` | 同上 §7 | **双剥层**: 9·(t₀²+s₀²) ≡ 4·3^(m+2) ⟹ t₀²+s₀² ≡ 4·3^m（mul4-3out 双次 + mult3-inj 双次） |
| ★ `descentD1` | 同上 §7 | tri3-split **双坐标 9 案** = 8 矛盾 + 1 剥层（d=3 的 descent1 双坐标推广） |
| `pow3-dub` | 同上 §8 | 3^(2k) = (3^k)²（dub-suc + Witness sq3 归纳） |
| `witness-satD1` | 同上 §8 | (2·3^k)² + 0 ≡ 4·3^(2k)（*-assoc 链; NoNormPrelude *-assoc 方向 = (m·n)·o ≡ m·(n·o)） |
| `liftD1` | 同上 §8 | BSolD1 m (t₀,s₀) ⇒ BSolD1 (m+2) (3t₀,3s₀)（**索引 k ↦ suc k**; dub-suc 归位——NormClassify:429 同款） |
| ★ `classifyD1` | 同上 §8 | **∀② 的 d=1 镜像**: solD1 n x y ⇒ BSolD1 n x y（two-ind 两步归纳; 边界同 NormClassify §8——逆向不作陈述, 见证满足性由 witness-satD1 承载） |

### M12 · W-筛网形式化（2026-11-25, RH 线）

| 符号 | 位置 | 命题 |
|---|---|---|
| `Coincidence` + `F9-coincidence` | `WitneSieve.agda` | **W1·双结构同格 record**: 同一载体加法交换/单位 × 乘法相位 8 步回卷/幂 0≠1; 实例 F₉（f9add/c8pow/dist-g0-1 承件） |
| `RigidityCert` + `pt0-rigidity` | 同上 | **W2·共轭可承证 record**: 对合 σ + 逐对群自同; 实例 Pt0（sig-sq-id + sig-hom 256 条承件） |
| `SeparationCert` + `pt0-separation` | 同上 | **W4·非循环分离 record**: 见证点 + 构造子冲突; 实例 cls0 rho-vs-零作用（rho-ne-act1 直接承） |
| ★ `W3-skeleton` + 七实例 | `NormFormPositive.agda` | **W3·正性可定位 ℤ 承证**: 配方恒等式 RHS ≡ P1form + (M4form + ((+4)*(+q))·b²)（prem : t²+c ≡ 4q 乘入; 4N 的 + 形由两个平方项承证——Schwarz 型）+ 八类 prem 全 refl; 泛化 W 形态（免坑 #2/#8） |
| `sq+`/`M0-lemma`/`sq-reassoc`/`S-partW` | 同上 §1 | 总装四承件（平方 + 形析取 / distribʳ+reassoc / 平方再结合 / prem 乘入泛化 W） |

### M11 · End(E) 公式层第一砖：Deuring 失真映射（2026-11-25, RH 线）

| 符号 | 位置 | 命题 |
|---|---|---|
| `distortion`（新 oracle 模式） | `oracle_rh_tables.py` | cls0/cls5（a₆=0 超奇异）全枚举: 封闭 + 256 对 hom 零失败 + ρ²=neg + σρ=−ρσ + Z[σ]-作用（去重 16/8 个）逐个分离 ✓ |
| `rho`（16 条） | `EndDistortion0.agda` | (x,y) ↦ (−x, α·y)——经典 Deuring 失真映射的 F₉ 离散承载 |
| ★ `rho-hom`（256 条 refl） | 同上 | **rho(P+Q) ≡ rho P + rho Q 全对** —— End(E) 成员判据 |
| `rho-sq-neg`（16） | 同上 | ρ² = negp（ρ²=[−1], CM by ℤ[i] 谱系） |
| `rho-sig-anticomm`（16） | 同上 | **σρ = −ρσ**（Galois 共轭作用于 CM: σρσ = −ρ; 手算 σρ=ρσ 被枚举否证入档） |
| ★ `rho-ne-act1..16` | 同上 | **rho ∉ ℤ[σ]-作用**: 作用映射 P↦[a]P+[b]·σP（去重 16 个）逐个有分离点——超奇异 ⟹ End ⊋ ℤ[π]-作用的构造性离散见证（第一砖; 完整四元序不作陈述） |
| `EndDistortion5`（N2 镜像） | 同上（cls5 = c020 y²=x³−x） | 与 cls0 全镜像: rho-hom 256 + ρ²=neg + σρ=−ρσ + sig-sq-id + 16 分离见证, exit=0 |
| ★ `sig-sq-id`（16×2） | `EndDistortion0/5` | σ²=id —— 生成关系三件套 {σ²=1, ρ²=−1, σρ=−ρσ} 的 Agda 承载齐 |
| `endact`（新 oracle 模式, N3） | `oracle_rh_tables.py` | ℤ[σ,ρ] 秩-4 作用: 256 候选 → **去重 64**（两类一致）; 核 = ⟨2(σ+ρ)⟩ / ⟨2ρ(1+σ)⟩ 4 元; 合成封闭抽样零失败; 群阶分布 ⟹ **E(F₉) ≅ ℤ/4×ℤ/4** |
| `DistortionAbsent`（N4） | `DistortionAbsent.agda` | **rho-候选于普通 4 类缺席**（[构造性缺席·候选级]）: a₆≠0 ⟹ 封闭恒等式 (α·y)² = rhs(−x) 即失败, 逐类 absurd（fneg/mula/rhs9 全归约构造子冲突）; ℤ[σ]-作用去重 12/15/15/12 数据冻结 |
| ★ `actK*-zero`（16×3×2, N5） | `EndRing0/5.agda` | **核引理**: 非平凡核元素（2(σ+ρ) 等）逐点作用恒 ptInf |
| ★ §S 分离见证（63×2, N5） | 同上 | **商忠实性**: 其余 63 个典范代表逐个 act ≠ 零映射 ⟹ 核 = 恰为「零作用元素」全体（64 元作用环结构定案; 4096 合成全表量级取舍定为不作） |

### M9 · G4 相干放大二分判据（2026-11-25）

| 符号 | 位置 | 命题 |
|---|---|---|
| `coherent-linear` | `CoherentPhase.agda` | 自由 ℤ 载体相干累加线性（repL k ≡ +k） |
| ★ `coherent-inj` | 同上 | **忠实性**: 失衡相等 ⟹ 步数相等（posInj 归约; 放大不失真） |
| `trunc3`/`trunc8` | 同上 | 有限阶截断: C₃ 三步归零（updAt-cubed）/ C₈ 八步回卷 |
| `AmplificationDichotomy` + `dichotomy-instance` | 同上 | **放大二分定理**: 放大机制存在条件 = 载体含自由（非挠）部分 |

### M9 · G3 挠率-自旋耦合（2026-11-25, EC 谱系离散类比）

| 符号 | 位置 | 命题 |
|---|---|---|
| `spinImbalance`/`chiralCharge` | `SpinTorsionCoupling.agda` | 手征串源场（左 +1/右 −1 电荷和） |
| ★ `coupling` | 同上 | **EC 耦合离散形态**: 挠率值定义性等于自旋密度差（κ=1, refl） |
| `coupling-closed` | 同上 | 平衡配置闭合归零（镜像 P0-3） |
| ★ `zhonglv-spin-bridge` | 同上 | repL 11 挠率 ≡ +11 ≡ zhonglvTorsion 挠率——「仲吕不交」获得自旋源解释 |

### M9 · A₄ 绝对平行试点（2026-11-25, Synthesis/Geometry 线）

| 符号 | 位置 | 命题 |
|---|---|---|
| `plaquette-collapse` | `TeleparallelA4.agda` | 环绕平行四边形六步（含逆）净位移 ≡ v —— **零曲率**（2×updAt-comm + 2×updAt-cubed, 零新引理） |
| `flat` | 同上 | 传输可交换（绝对平行 = updAt-comm 别名承载） |
| `TeleparallelA4` record + `a4-instance` | 同上 | **A₄ 共存**: 零曲率 ∧ 挠率非零（zhonglvTorsion +11）inhabited |
| `a4-coexist` | 同上 | 共存判据字面展开（updat-comm × torsionNonzero） |

### M6 · Frobenius/Deuring 线（2026-11-25）

| 符号 | 位置 | 命题 |
|---|---|---|
| `f9conj` / `f9conj2` | `FrobF9.agda` | σ(a,b)=(a,−b); σ²=id |
| `f9add-conj` / `f9mul-conj` | 同上 | σ 环自同（neg-⊕/⊗ 分配 27 格承载） |
| `rhs9-conj` | 同上 | σ(rhs(x)) ≡ rhs(σx)（系数 F₃-嵌入 σ-不动） |
| `frob-closed` | 同上 | y²=rhs(x) ⟹ (σy)²=rhs(σx)（σ 置换载体） |
| `conj-fix-im` | `FrobFix.agda` | σP≡P ⟹ P 虚部≡T₀（F₃-嵌入判据, 点级） |
| `fe-*`（18） | 同上 | **Fix(σ) = #E(F₃)**（口径含 ∞） |
| `split-*`（18） | 同上 | #E(F₉) = Fix + 2·pairs（σ²=id ⟹ 非不动点成 2-cycles） |
| `div3V-sup` / `sup-div3V` | `SupersingularDiv3.agda` | **「p∣t」表述 ⟺ 迹集表述 双向**（值层桥） |

### M6 · B5 群律线（2026-11-25, G0+G1）

| 符号 | 位置 | 命题 |
|---|---|---|
| `e9add`/`e9neg`/`e9mulint` | `oracle_rh_tables.py`（group 模式） | char 3 一般形加法公式（oracle 侧; 群公理全点核对 ✓） |
| `addE`（1348 格）/`sig`/`negp` | `GroupCls0..7.agda` | E(F₉) 群律表驱动（8 同构类, 代表元 = rep-of） |
| `commE`（1348）/`unit-*`/`inv-r` | 同上 | 交换律/单位/逆元（表内性质 Agda 承载） |
| `assocE`（343） | `GroupCls6.agda`（试点） | 结合律（cls6 全量; 其余 7 类 oracle 侧已核, Agda 未收录——量级取舍） |
| `sig-hom`（1348） | `GroupCls0..7.agda` | **σ 群自同** σ(P+Q) = σP+σQ（G0 全点核对 ✓ 的 Agda 承载） |
| `charEq`（~99） | 同上 | **特征方程点级** [4]P = [t]·σP（π 满足 x²−tx+3=0 的点级承载） |

### M7 · E[3] 破灭线（2026-11-25, Deuring 代数侧表驱动承载）

| 符号 | 位置 | 命题 |
|---|---|---|
| `e3-triv0/5/6/7` | `E3Tor.agda` | **超奇异 4 类 3-挠破灭**: mul3 p ≡ ptInf ⟹ p ≡ ptInf（16/16/7/7 条, () 拦截） |
| `e3w{1,2,3,4}-0/1` + `e3w-ne/tor` | 同上 | **普通 4 类 3-挠非平凡**: 每类恰 C₃（∞+2 见证; 群阶 12/15 含 3） |
| `notsup-c101/c102/c201/c202` | 同上 | ¬ IsSup（sup-div3V + Div3V=⊥ 退化, 逐类非整除迹值） |
| 判据 | oracle `e3` 模式 | **「p∣t 超奇异 ⟺ E[3](F₉) 破灭」逐类成立**（首版 mul3 从 P 起加误为 [4]P, 被判据交叉核对拦截） |

### M8 · F₉* = C₈ 乘法群相位线（2026-11-25）

| 符号 | 位置 | 命题 |
|---|---|---|
| `ggen`/`c8pow` | `F9MultC8.agda` | g = 1+α, g⁸=1, 8 幂表（oracle c8 逐字） |
| `dist-g*`（28） | 同上 | C₈: 8 幂两两不同 |
| `c8-sig-*`（8） | 同上 | σ 作用 = k ↦ 3k (mod 8)（2 阶） |
| `c8-norm-*`（8） | 同上 | **Norm ∈ F₃\* = {±1}**（修正「α⁴=q=9」——枚举否证, 见 docs/Riemann 原生共轭性注记 §二） |

⚠ 别混写两层: 域元素层 Norm ∈ {±1}; 曲线 Frobenius 本征值层 α·ᾱ = q（WeilRecurrenceAll 承载）。

### F₃ 同构分类（A5.2①, 2026-11-25）

| 符号 | 位置 | 命题 |
|---|---|---|
| `xshift` | `CurveIsoF3.agda` §1 | 平移作用（a₄ → 2a₂r+a₄; a₆ → r³+a₂r²+a₄r+a₆; 乘法字面量先行） |
| `ds-*`（81）/ `ps-*`（81） | 同上 §3/§4 | disc / #E 平移不变（oracle 27×3 ✓ + Agda refl） |
| `cls-of`（27 分派, mkC 模式） | 同上 §2c | 18 非奇异 → 8 类（cls0..cls7; 9 奇异 absurd） |
| `sic-*`（54）/ `ns-ds-*`（54） | 同上 §2d/§2e | 轨道封闭（平移不离类）+ 平移目标非奇异见证 |
| `ct-*`（18） | 同上 §2f | 类内迹一致（同构 ⟹ 同 #E 的分轨承载） |
| `ne-cls*`（28） | 同上 §2g | 8 构造子互斥 |

### ⚠ 别重复实现
- `descent1` 的 r=1/2 分支**不可**直接 `suc-injective` 剥层（RHS 3·q 非 suc 头）——须 `3suc` 归位（`no-suc4-mult3` 范式）。
- 递降三分**必须用右乘形式** `t ≡ q·3`（左乘的 +3 平移要多付 +-suc×3 + mul3-suc 链）。
- **F₃ 同构分类已定**：8 类（cls0..cls7）——别再建第二套分类（t=0 双类：c020 自成一类 ≠ c010-012 类）。
- nightly 坑 #5（分派子句块前悬置未定义签名污染 refl）+ 四坑见 `docs/plan/rh-allcurves-plan.md` §六。
- **d=1 双坐标递降已定**（`descentD1`）: tri3-split 须对 x、y **各跑一次**（9 案）——别套用 d=3 单坐标 descent1。
- **suc⁴ 平方形状别重开新矛盾核**: d=1 线 r=2 案已归一 `suc(3·suc J)`（`x2-shape` 经 3suc）,
  和式件三件齐（s1s0/s0s1/s1s1）⇒ 六组合只用 no-suc-mult3/nm3s2 两核——no-suc4/5/8-mult3 在 d=1 无用武之地。
- **形状步先定位再形状**: 和式 `x*x + y*y` 的 S 步必须先 `cong (λ z → z + y*y) xx`（x² 是命题等价非定义等价）,
  再对 y² 重写、最后上形状件——探针实测三轮教训。
- **NoNormPrelude `*-assoc` 方向 = (m·n)·o ≡ m·(n·o)**（与 stdlib 相反）——2·(2·X) ≡ 4·X 要 `sym`。
- **σρ ≠ ρσ（cls0 失真映射）**: 正确关系 σρ = −ρσ（ρ 含 α∉F₃, Galois 共轭反交换）——手算「交换」被 oracle 否证, 勿凭直觉写。
- **语句里别用裸 λ 应用**（nightly 实测: `(λ _ → ptInf) pw` 触发 UnsolvedMetaVariables）——具名零映射（act0）替代。

---

## 十五、矩阵乘法指数线（`Algebra/LinearAlgebra/`，2026-11-26 登记）

> 与 GF(3)/三进制主线的接口有三处: M13 的 GF(3) 七乘方案（Trit 上的 2×2）、M14 的 12×12 展示群寄存器、
> M16 的秩分解谓词与展平下界（只对 GF(3)）。M15（ListBounds）与域无关——只用标准库 ℕ。

### M13 · Strassen GF(3) 七乘方案全枚举（`StrassenGF3.agda`，6621 行，回执 `4ca2f1d3`）

| 符号 | 位置 | 命题 |
|---|---|---|
| `strassen` / `mul₃` / `m1`…`m7` | `StrassenGF3.agda:42–50` | 七乘方案与朴素乘法（⊗ 7 次 vs 8 次; 加/减另计） |
| ★ `strassen-correct` | 同上 §3（6561 条 `refl`, oracle 逐字发射） | ∀ a…h : Trit → `strassen (mkMat2 a b c d) (mkMat2 e f g h) ≡ mul₃ (…)`; 3⁸ 全枚举, `engineering/oracle_strassen_gf3.py` 6561 对零失败 |

### M14 · 12×12 寄存器（⚠ 界已撤回; 回执 `dc35eea3` / `c0655afe`, 撤回 `668ecab4`）

| 符号 | 位置 | 命题 / 状态 |
|---|---|---|
| `record Matmul12Bounds`（字段 `output-positions = 144` 等） | `Matrix12Bounds.agda:39` | 只是**存三个登记数的 record**, 不证明任何界 |
| `E-at` / `E-inj` / `mulEii-*`（288 条） | `Matrix12LowerWitness.agda:54/105` | 基矩阵两两不同 + 144 条 `E_ii·E_ik = E_ik` 的全枚举 `refl` |
| ⚠「144 ≤ 秩 ≤ 1728」 | — | **不是已证结论, 勿引用**（「两两不同 ⇒ 秩 ≥ 144」是无效推理; 1728 只是 `12*12*12` 的算术恒等式; 库内无形式代价模型）。见 `docs/techniques/M14-12x12矩阵指数上下界-2026-11-26.md` 顶部勘误 |

### M15 · ListBounds——软核的不用实数镜像（`ListBounds.agda`，1533 行，回执 `6982c9a1` + 非空真见证见本节末）

镜像对象: openai/math `OAI/LinearAlgebra/MatrixExponent/ListBounds.lean`（Seed / ManyList / Compression）+ `Iteration.lean:76–77` `incompatible`。
证明: 独立重构, 事后通读 `Iteration.lean`（164 行）确认同构（`lb-step-Y` ↔ `absorb`, `lb-Inv` ↔ `iterate`）。

| 符号 | 位置 | 命题 |
|---|---|---|
| ★ `lb-incompatible` | `ListBounds.agda` §8 | `lb-Grow N H → lb-Seed P N → lb-Many P N → lb-Comp P N H → ⊥`（n、h 抽象为满足增长条件的函数 N、H） |
| ★ `lb-incompatible-lists` | 同上 §10 | 上条取 N := `lb-listBits`、H := λ w → w * w（Lean `incompatible` 的 ℕ 形态） |
| ★ `lb-wk≤2w` | 同上 §9 | `2 ^ (k + 4) ≤ w → w ^ k ≤ 2 ^ w`（归纳于 k; 取半 `lb-half` + `lb-lin-exp` 线性·常数 ≤ 指数） |
| `lb-step-Y` / `lb-step` / `lb-copy` / `lb-size` / `lb-iter` / `lb-final` | 同上 §2–§5 | 迭代压缩 J 步的全部算术引理（不变式 `lb-Inv`） |
| `lb-seed-at` / `lb-many-at` / `lb-comp-at` / `lb-rn-pkg` | 同上 §3/§5/§6 | 三条性质搬到 w = W^N0 上; 衰减率 rn 的选取 |
| `lb-Ev` / `lb-Seed` / `lb-Many` / `lb-Grow` / `lb-Comp` | 同上 §7 | 四条性质的 ℕ 表述（分数次幂 → 整数不等式; 「最终」→ `lb-Ev`） |
| ★ `lb-consistent-SMG` / `lb-consistent-SCG` / `lb-consistent-MCG` / `lb-consistent-SMC` | 同上 §11 | **非空真**: 去掉任意一条假设, 其余三条对某个具体的 P 同时成立（P_hard: `t·listBits·w + 1 ≤ 3m` / P_ne: `1 ≤ m` / P_big: `listBits²·w ≤ m` / P_w 配 n ≡ 1、h ≡ 1） |
| ★ `lb-necessary-C` / `lb-necessary-M` / `lb-necessary-S` / `lb-necessary-G` | 同上 §11 | 配合主定理: 被去掉的那一条对同一个 P 不成立 ⟹ **四条缺一不可** |

**边界（引用时必带）**:
- 「Lean 的实数陈述 ⟹ 本 ℕ 陈述」这座桥**未形式化** [手工论证·未验证]; 桥的左端要实指数幂（要 ℝ）, 本库宪法禁无理数, 写不出。
  本文件是软核在 ℕ 上的一条**独立**定理, 不是 Lean 那条定理的形式化推论。
- 只镜像软核; 不是任何域上任何矩阵乘法下界的证明; 不改变 ω = 9/4 的审计状态。
- 旁证: `engineering/oracle_list_bounds.py`（10 项 ALL_PASS, 整数/分数精确）+ `engineering/tests/test_oracle_list_bounds.py`（11 个 unittest）。
  ⚠ 本件顺序与「先算后验」**相反**: Agda 先行（逐段过内核）, oracle 事后核对陈述与桥接。

### M16 · 秩分解谓词 + M13 接桥 + 展平下界 + 秩相乘/取幂 + 两半的有限语言（`TensorRankGF3.agda` 299 行 / `TensorRankFlattenGF3.agda` 281 行 / `TensorRankPowGF3.agda` 354 行 / `TensorRankUpperGF3.agda` 200 行，2026-11-26）

镜像对象: openai/math `OAI/LinearAlgebra/MatrixExponent/RationalCircuits.lean:48 RankLE`（谓词）、
`Flattening.lean:6 rank_lower`（展平下界）、`RankPower.lean:12 rank_mul` / `:15 rank_pow`（张量积与取幂）、
`FieldExtension.lean:72 exponent_lt_iff_rank`（指数 < s ⟺ ∃ 分解 + 增长条件; 取形状 (1,1,1) 与 s = p/q）。
证明**独立重构**: Lean 走展平后矩阵的秩（`Rectangle.RankLE.area`）,
本库没有矩阵秩的不变性理论, 改走有限域上的计数（基数比较代替维数比较）。

| 符号 | 位置 | 命题 |
|---|---|---|
| `record RankLE₃` | `TensorRankGF3.agda:87` | r 项秩分解: `ra rb rc : Fin r → … → Trit` + `rank-eq : ∀ x y z → Σ_i (ra i x) ⊗ (rb i y ⊗ rc i z) ≡ mm n x y z` |
| `mm` / `oneIf` | `:82` / `:75` | ⟨n,n,n⟩ 的结构常数 `[x.1 = z.1][x.2 = y.1][y.2 = z.2]` |
| ★ `strassen-is-rank-form` | `:246` | `∀ A B z → Σ_i (L i A) ⊗ (R i B ⊗ C i z) ≡ at (mul₃ A B) z`（由 M13 的 `strassen-correct` 承证） |
| ★ `rank-strassen` | `:278` | `RankLE₃ 2 7`（上界见证: 秩 ≤ 7） |
| `ω₃-boundary` | `:296` | 外部边界类型 `∀ n r → 2 ≤ n → RankLE₃ n r → n ^ 9 ≤ r ^ 4`——**无居民**, 本库不证 |
| ★ `rank-lower` | `TensorRankFlattenGF3.agda:272` | `∀ n r → RankLE₃ n r → n * n ≤ r`（展平下界, 计数证法） |
| ★ `span-full` | 同上 `:227`（`module Span`） | 由秩分解构造坐标 `t v`, 使 `Σ_i (t v i) ⊗ (a i x) ≡ v x`——张成里装下一切函数 |
| `basis-in-span` / `delta` | 同上 `:169` / `:199` | n² 个标准基落在 `span {a i}` 里 / δ 的两次消化（`sumFin-δ` ×2） |
| `φ-injective` / `count` | 同上 `:243` / `:265` | 单射 `Fin (3^(n²)) → Fin (3^r)` ⟹ `3 ^ (n * n) ≤ 3 ^ r`（`injective⇒≤` + `combine-surjective`） |
| `sumFin-distrʳ` / `sumFin-scale₃` / `sumFin-swap₃` / `sumX-swap` | 同上 `:73` / `:81` / `:94` / `:142` | Trit 值 `sumFin` 的分配 / 提公因子 / 双和交换 |
| `oneIf-δc` / `δc-sym` / `oneIf-refl` / `⊗-rot` | 同上 `:118` / `:124` / `:113` / `:130` | 指示函数与库内 δc 的关系; 三因子轮换 |
| `check-lower-strassen` | 同上 `:280` | `2 * 2 ≤ 7`: 定理作用于库内真实的分解（非空性） |
| ★ `rank-mul` | `TensorRankPowGF3.agda:290` | `∀ {n r m s} → RankLE₃ n r → RankLE₃ m s → RankLE₃ (n * m) (r * s)`——两个分解的张量积仍是分解 |
| ★ `rank-pow` / `rank-one` | 同上 `:310` / `:300` | `RankLE₃ n r → ∀ k → RankLE₃ (n ^ k) (r ^ k)`; 零次幂 = `RankLE₃ 1 1` |
| ★ `rank-strassen-pow` / `rank-strassen²` | 同上 `:315` / `:319` | `∀ k → RankLE₃ (2 ^ k) (7 ^ k)`; `RankLE₃ 4 49`——每个尺寸 2^k 都有内核检查过的见证 |
| `strassen-certificate` / `strassen-upper` / `cert-base` | 同上 `:327` / `:338` / `:323` | `∀ k → (7 ^ k) ^ 6 ≤ (2 ^ k) ^ 17`（由 `7 ^ 6 ≤ 2 ^ 17` 两边取 k 次幂）; `strassen-upper k` = 分解 × 证书 |
| `rank-eq×` / `mm-split` / `oneIf-combine` | 同上 `:276` / `:258` / `:116`（`module TensorProd`） | 张量积满足结构常数方程: T_{nm}((x₁,x₂),(y₁,y₂),(z₁,z₂)) ≡ T_n(x₁,y₁,z₁) ⊗ T_m(x₂,y₂,z₂)（位置按 `combine` 拆开） |
| `rank-lower-pow` / `rank-lower-strassen²` | 同上 `:349` / `:353` | 与展平下界的组合: `∀ k → (2 ^ k) * (2 ^ k) ≤ 7 ^ k`; `4 * 4 ≤ 49` |
| `Saving₃` / `ω₃-upper` | `TensorRankUpperGF3.agda:94` / `:98` | `Saving₃ p q = ∃ n r, 2 ≤ n × RankLE₃ n r × (r ^ q < n ^ p)`; 外部上半的陈述 `∀ p q → 9 * q < 4 * p → Saving₃ p q`——**无居民** |
| ★ `strassen-saving` | 同上 `:110` | `∀ p q → 0 < q → 17 * q ≤ 6 * p → Saving₃ p q`（n = 2^(6q)、r = 7^(6q); 实例 `Saving₃ 17 6`、`Saving₃ 3 1`、`Saving₃ 23 8` 由内核裁决前提） |
| ★ `saving-above` / ★ `exactness₃` | 同上 `:166` / `:194` | 有下半时任何节省满足 `9 * q < 4 * p`（n^(9q) ≤ r^(4q) < n^(4p) ≤ n^(9q) 矛盾）; 两半一旦成立, 节省恰好是比值在 9/4 之上的 (p, q) |
| `boundary-strassen` / `cert-strict` | 同上 `:199` / `:86` | 下半在 (2, 7) 处的实例 `2 ^ 9 ≤ 7 ^ 4`; `7 ^ 6 < 2 ^ 17` |
| `pow-exp-mono` / `pow-base-<` / `mul-<` | 同上 `:61` / `:72` / `:66` | 幂对指数单调（底 ≥ 1）/ 底严格增（不走类型类实例）/ u < v、w > 0 ⟹ u·w < v·w |
| `sumFin-↑` / `sumFin-combine` / `sumFin-⊗ˡ` / `sumFin-⊗ʳ` / `⊗-tensor` | 同上 `:82` / `:92` / `:61` / `:69` / `:129` | `Fin (a + b)` 上的和拆成低段 ⊕ 高段 / `Fin (a · b)` 上的和按 `combine` 重排成双重和 / 左右缩放 / 六因子重排（只用库内 `⊗-4swap` + 结合律） |

**边界（引用时必带）**:
- `ω₃-boundary` 是**外部定理的陈述**, 不是本库定理; M16 **没有**推进它。Lean 对应 `key/MatrixExponent.lean:45 square_iff_prime_ranks`
  是阅读层的对应, 与 `RankLE₃` 的逐字对应未形式化 [手工论证·未验证]。
- `rank-lower` 只对 GF(3)（计数用 \|Trit\| = 3）; Lean 的 `rank_lower` 对任意域。
- n = 2 处: 库内 `r ≥ 4`（`rank-lower`）与 `r ≤ 7`（`rank-strassen`）; 外部定理按算术给 `r ≥ 5`（4⁴ = 256 < 512 ≤ 5⁴）。
  「n = 2 时秩恰为 7」[直觉·未验证], 库内没有（要证它得有 r ≤ 6 时的排除论证）。
- 旁证: `engineering/oracle_tensor_rank_gf3.py`（结构常数 64 / 矩阵乘法 26244 / 两路会合 64 / 张成构造 1616 / 张成容量 2061 /
  张量积 4096 + 随机 4×4 矩阵 4800 / rank-one 与证书 12 次核对, ALL_PASS）
  + `engineering/tests/test_oracle_tensor_rank_gf3.py`（18 个 unittest, 含 4 个负控制: 弄坏一个系数, 对应判据必须报错; 去掉下半前提, 蕴含不成立）。
  M16-D 旁证: oracle `check_savings`（3365 次核对; 「下半 + 节省 ⟹ 9q < 4p」实际触发 92638 次; 对照 13/5、14/5、19/7、24/9 落在 9/4 与 17/6 之间, Strassen 的 n = 2^(6q) 不满足）。
- M16-D 的边界: 「Lean 的实数陈述 ⟹ 本处的分数形态」是 [手工论证·未验证]（s = p/q 时 r < n^(p/q) ⟺ r ^ q < n ^ p; 形状 (1,1,1) 对应 `Rectangle/Bounds.lean:15 square`）。
  `exactness₃` 把两半都当**假设**。本件能证的上半只有 17/6 那一段; 靠 9/4 的见证 Lean 那边也不是显式的
  （`Coefficients.lean:43 candidate := Classical.epsilon …`, 上界机器在用选择公理挑出的代数闭域上工作, 再由 `closed_laws` 推广）。
- M16-C 的边界: `strassen-certificate` 只是算术不等式; 读成「GF(3) 上 ω ≤ 17/6」是 [手工论证·未验证]
  （本库没有 Lean `formalOmega` 那套定义）。`rank_map`（沿环同态搬运）未做——本库的谓词只在 GF(3) 上, 没有可搬运的目标域。
  与 M16-B 的组合是库内具名定理: `rank-lower-pow : ∀ k → (2 ^ k) * (2 ^ k) ≤ 7 ^ k`（`TensorRankPowGF3.agda:349`）、`rank-lower-strassen² : 4 * 4 ≤ 49`（`:353`）。
- **复用而非重写**（先查后写的结果）: `sumFin-add`（`GF3RankNullity.agda:153`）、`sumFin-δ` / `δc`（`GF3Dim`）、
  `fromFun` / `toFun` 往返（`GF3Count`）、`fromFun-cong`（`GF3BasisCount.agda:42`）、`3^-mono-<`、`cong₁`。
  库内已有的 `⊕-interchange`（`Algebra/Analytic/DiscreteAnalysis.agda:166`）本件**没有**用到（`sumFin-add` 已含那步交换律）。

### ⚠ 别重复实现 / 别再踩（本线）

- **stdlib `^-distribʳ-*` 首参是指数**: `∀ m n o → (n * o) ^ m ≡ n ^ m * o ^ m`（写成「底、底、指数」会得到莫名其妙的 UnequalTerms）。
- **`*-monoˡ-≤ k h : a·k ≤ b·k`（第二因子固定）; 第一因子固定用 `*-monoʳ-≤ k h : k·a ≤ k·b`**; `+-monoˡ-≤` / `+-monoʳ-≤` 同理。
- **环形求解器（`Data.Nat.Solver`）的多项式必须逐字镜像目标的括号结构**（转换检查是语法优先; `2 * (8 * G) * p` 与 `2 * (8 * G * p)` 合不上）。
  求解器调用只能出现在**带类型的具名绑定**里——不能嵌在 `cong` 的参数位或 ≤ 链的元变量位置。
- **`x + 0` 与 `x` 不是定义等价**; `k + 3` 与 `k + 1 + 2` 不是, 与 `suc (suc (k + 1))` 是; `2 * x` 与 `x + x` 不是。
  ≤ 链、≡ 链的中间项一律写成带类型的绑定。
- **`m≤n+m m n : m ≤ n + m`**（右端是 `n + m`）; `lb-1≤ k : 1 ≤ suc k`（不是 `k ≤ k + 1`）。
- **oracle 必须打印「前提成立数」**: 迭代一步那项首版 fires = 0（m 取样范围太小, 整项空转）——打印出来才看得见。
- **`ListBounds` 的 ℕ 表述已定**（`lb-Seed` / `lb-Many` / `lb-Comp` / `lb-Grow`）——别为同一件事再设计第二套表述。
- **`⊗-assoc x y z : (x ⊗ y) ⊗ z ≡ x ⊗ (y ⊗ z)`, `⊕-assoc` 同向（左嵌 → 右嵌）**: M16 为反方向套 `sym` 连错两次。
- **`sumFin-δ f i` 的形状是 `δc i j ⊗ f j`（固定指标 i 在前、求和变量 j 在后）**: 和项里若是 `δc j i` 且不在首位, 先 `δc-sym` 翻转, 再挪到首位。
- **量词必须带类型**: `∀ v x → …` 里 v、x 的类型会成为元变量, 整条下游链 UnsolvedMetaVariables（M16 的 s1–s4 / summand-rot / d1 / d2 各犯一次）。
- **结论里不出现隐式参数的引理要显式给**: `sumFin-zero {n = r}`、`sumFin-cong {n = r} {g = …} {h = …}`——不给就 UnsolvedMeta, 或触发「Refusing to invert pattern matching of sumFin（深度 50）」。
- **`Injective _≡_ _≡_ f` 的两端是隐式**: 子句写 `f-injective {x} {y} h`。
- **record 字段不随模块按名导出**: `import M using (ra)` 报 ModuleDoesntExport; 要在本地 `open RecordName using (…)`（不加 `public`）。
- **`fromFun-cong` 在 `GF3BasisCount.agda:42`**, 不在 `GF3Count`。
- **括号只信脚本, 不信心算**（M16 同一处连错三次）: 行首 `trans (X …)` 的括号属于**第一个参数**, 最外层调用本身没有括号。
- **`RankLE₃` 谓词与 `rank-lower` 的表述已定**——别为同一件事再设计第二套; 秩相乘 / 取幂已在 `TensorRankPowGF3.agda`（`rank-mul` / `rank-pow`）。
- **隐式尺寸落在 `_*_` 下面时 unifier 不反演**: `remQuot {n} m p`、`sumFin {a * b} G`、`sumFin {r} (λ i → sumFin {s} (λ j → …))`——
  **陈述和子句里都要**显式给。症状 = 「Refusing to invert pattern matching of _*_ / sumFin（深度 50）」+ `Fin (?m * ?n)` 对 `Fin (a * b)` 的 UnsolvedMeta。
- **`^-monoˡ-≤` 首参是指数**（`^-monoˡ-≤ k h : a ^ k ≤ b ^ k`, 底变）; `^-monoʳ-≤ m h : m ^ a ≤ m ^ b`（指数变）。≤ 链用 `≤-trans`, 不是 `trans`。
- **`uncurry combine p` 在中性 `p` 上不归约**（stdlib `combine-remQuot` 用 uncurry 写）→ `uncurry-combine-proj : ∀ p → uncurry combine p ≡ combine (proj₁ p) (proj₂ p)`（`TensorRankPowGF3.agda:76`）。
- **Trit ⊗ 的现成引理**: `⊗-4swap`（`Algebra/Jacobian/Matrix.agda:311`, 四因子交换）; 本库 `sumFin` **没有**通用的「单射重排」引理,
  按 `combine` 的重排是 `TensorRankPowGF3.agda:92 sumFin-combine`。
- **stdlib 的 `_*_` 是左结合**（`a * b * c` = `(a * b) * c`; M16-D 我先记成右结合, 改坏了一组本来正确的等式）: `*-assoc a b c : (a * b) * c ≡ a * (b * c)`。
- **`0 < n` 就是 `s≤s z≤n`**（`s≤s` 两边同加一; 我把 `0 < 4` 数成四层 `s≤s` 两次）; `m ≤ suc m` 是 `m≤n⇒m≤1+n ≤-refl`（`≤-step` 自 stdlib 2.0 起弃用, 会告警）, 不是 `s≤s ≤-refl`。
- **`<-irrefl refl h`**（stdlib 的 `<-irrefl : Irreflexive _≡_ _<_`, 首参是等式）; ≡ 链里夹严格不等式要用 `≤-<-trans` / `<-≤-trans` + `≤-reflexive`, 不能用 `trans`。
- **`Σ[ x ∈ A ] B` 语法在 `open import Data.Product using (Σ)` 下不可用** → 写 `Σ ℕ (λ n → …)`。
- **严格单调的 stdlib 引理带类型类实例参数**（`*-monoˡ-<`、`^-monoˡ-<` 的 `{{NonZero …}}`）: 变元位置解析不出实例 → 自己写（`TensorRankUpperGF3.agda:66 mul-<`、`:72 pow-base-<`）, 非严格的 `*-monoˡ-≤` / `^-monoˡ-≤` 不需要实例。
- **顶层名查重脚本别把连字符排除在名字字符集外**（否则带 `-` 的名字全漏——首版扫描漏掉了几乎全部引理名）; 查重要扫**陈述**里的类型是否相同, 不只是名字。

## 十六、矩阵乘法指数线 M17——3×3 的 23 项秩分解（`TensorRankLadermanGF3.agda`，893 行，2026-11-26 登记）

> M16 把「ω = 9/4 在 GF(3) 上」写成了关于 `RankLE₃` 的两半有限命题; M17 给出尺寸 3 的第一个见证。
> 证书来源: GitHub `RakTikoo/matmul-333-tensor-rank`（2026-11-26 经代理取回）的 Laderman 1976 23 门方案
> 机器可读件（`laderman_r23_Q.json`）; 系数全 ∈ {-1,0,1}, ℤ 恒等式 ⟹ 任意交换环（GF(3) 是实例）。
> 同仓库 Perminov CN-122 第二份方案在 oracle 判据 4 逐点核验通过（未入库, 只作稳健性数据点）。

| 符号 | 位置 | 命题 |
|---|---|---|
| `raL` / `rbL` / `rcL` | `TensorRankLadermanGF3.agda:66`（各 207 条子句, oracle 发射） | 23 门 × 9 位置的系数表 |
| `rank-eqL` | 同上 `:691`（81 条子句 × 9 分支 = 729 条 `refl`, oracle 发射） | Σ_k raL⊗(rbL⊗rcL) ≡ `mm 3`——9×9×9 全枚举 |
| ★ `rank-laderman` | `:781` | **`RankLE₃ 3 23`**——尺寸 3 的内核检查过秩分解见证（此前只有 n=2 的七门） |
| `rank-lower-laderman` | `:790` | `3 * 3 ≤ 23`——展平下界（M16-B）与见证配对: n=3 处库内两方向 9 ≤ r ≤ 23 |
| `cert-laderman` / `cert-laderman-strict` | `:800` / `:803` | `3^17 ≤ 23^6`、`23^7 < 3^20`（数值由 oracle 发射, 不手算） |
| ★ `laderman-saving` | `:812` | `∀ p q → 0 < q → 20 * q ≤ 7 * p → Saving₃ p q`（结构与 `strassen-saving` 相同, 换一组证书） |
| `saving-laderman-20-7` | `:860` | 可读实例: ω₃ ≤ 20/7 |
| ★ `laderman-not-below` | `:865` | `6 * p < 17 * q → 23^q < 3^p → ⊥`——(3,23) 见证**从不越过 17/6**（否则 23^(6q) < 3^(6p) ≤ 3^(17q) ≤ (23^6)^q = 23^(6q) 矛盾） |
| `rank-mixed` | `:894` | `RankLE₃ 6 161`——`rank-mul rank-strassen rank-laderman`（M16-C 的张量积机制） |

**诚实边界**: 这是**上界见证**（秩 ≤ 23）, 不是「秩恰为 23」。（3,23）的比值 20/7 ≈ 2.857 **不改进**
(2,7) 的 17/6 ≈ 2.833——M16-D 的缺口（9/4 与 17/6 之间的见证）**没有**被这一件填上。
尺寸 3 上要进入空档: r = 21 即可（21^5 < 3^14 且 6·14 = 84 < 85 = 17·5, oracle 判据 7 整数核对）;
r = 22 也行（首个 (p,q) = (31,11), 31/11 ≈ 2.818）; r = 23 不行（`laderman-not-below` 内核核验）。
「rank(⟨3,3,3⟩) ≤ 22」是公开问题 [阅读层·未验证, 文献状态]; 本件 23 门经 oracle 判据 6 核验为
**删除封闭**（23 个秩一贡献在 GF(3) 上线性无关, 丢任何一门都不再是分解; 库内无对应定理, 只有 oracle 事实）。

**验证链（先算后验, 三条机器轨互证）**:
1. oracle `engineering/oracle_rank3_witness_gf3.py` ALL_PASS——判据 1 结构常数 27、判据 2 GF(3) 729/729、
   判据 3 ℤ 729/729、判据 4 Perminov、判据 5 负控制 207/207 全转红、判据 6 贡献秩 = 23、
   判据 7 阈值整数扫描、判据 8 有界爬山（6×12000 步最优失配 215/729, 只是有界尝试不下结论）、判据 9 发射;
2. Agda 内核: `TensorRankLadermanGF3.agda` exit=0, 0 postulate / 0 REWRITE / 0 洞;
   独立检查件（engineering/kernel_checks/CheckM17.agda）8 个主签名逐字核对 exit=0;
3. TriRV 三进制 VM: `engineering/trirv/laderman23_gf3.c`（打包系数 69 字, 运行时解包）
   `cc/trirv_cc` → `trirv_vm` 100 万步 **exit=0**; 负控制件（PK[12] 最低位 2→0）**exit=66**,
   与 oracle 侧模拟预言逐字一致（bad=16, hits=26）。
回归: `engineering/tests/test_oracle_rank3_witness_gf3.py` 16 项（表逐字核对 / 签名 / PK 同源 / 双侧预言）; 全套 129 项 OK。

**新坑（别再踩）**:
- **发射 Fin 构造子模式要套外层括号**: `raL (fsuc (fsuc fzero)) (i , j) = …`——写成 `raL fsuc (fzero) …`
  会被解析成三个参数（`WrongNumberOfConstructorArguments`）。M16-A 的先例 `L (fsuc fzero) A` 就是带外层括号的。
- **（3,b）见证的 `2 ≤ 3^(7q)` 不能直接 `pow-exp-mono 3 1 …`**——它给 `3 ≤ …`（Strassen 那边底是 2 所以恰好行）;
  补一步 `2 ≤ 3`。
- **Σ 第二分量取幂要用 `rank-pow`**: `rank-laderman : RankLE₃ 3 23` 的类型不定义等价于
  `RankLE₃ (3 ^ (7q)) (23 ^ (7q))`——用 `rank-pow rank-laderman (7 * suc q′)`。
- **独立检查件的旗标放文件头 OPTIONS, 不放命令行**——命令行 `--rewriting` 会连动 `--safe` 检查, 撞 stdlib 的 `SafeFlagPragma`。
- **TriRV 全局数据区 16K**: 621 个 int 装不下 → 系数按 9 trit/int 打包（69 字）, 运行时解包;
  **初始化器不能有尾逗号**（`parse_primary: bad '}'`）。

## 十七、矩阵乘法指数线 M18——电路模型与双线性归约的陈述层（`TensorRankCircuitGF3.agda`，172 行，2026-11-26 登记）

> M16/M17 的见证都是**作为表**给出的; Lean 那边秩分解还能从**算法**生产——`Bilinearize.lean:111`
> bilinearize: 算出矩阵乘法的电路, 乘法门数 m, 给出 2m 项秩分解（在泛点 Rat F 上）。
> M18 把这一环的**陈述层**镜像进库（用户 2026-11-26 定案的「选项 2」: 补陈述层）。

| 符号 | 位置 | 命题 / 状态 |
|---|---|---|
| `Cir` / `mulCount` / `eval` | `TensorRankCircuitGF3.agda:56` / `:65` / `:74` | 电路模型（表达式树, 无除法门: inA/inB/const/add/sub/mul; 只数乘法门——镜像 Lean 的代价口径） |
| `Computes` | `:91` | 正确性: 输出线族在一切输入处取值 = (A·B) 条目（sumFin 形式） |
| `mmRect` / `RankLERect` | `:101` / `:105` | **矩形**秩谓词（镜像 Lean Rectangle 的 RankLE I J K; 本库此前只有方形 RankLE₃） |
| `rankLE₃→rect` | `:113` | 方阵桥: RankLE₃ n r 就是矩形版 (n,n,n) 实例（mm 与 mmRect 逐字同构, record 映射直证） |
| ★ `bilinearize` / `bilinearize-square` | `:136` / `:141` | **陈述, 无居民**: Computes E ⟹ RankLERect I J K (2·gateTotal E)——镜像 Bilinearize.lean:111 的形状 |
| `schoolbook` / `schoolbook-computes` / 两个哨兵 | `:149` / `:167` / `:155`/`:159` | 1×1 schoolbook 的 Computes 居民（⊕-identityʳ 收 sumFin{1} 的 ⊕T₀ 尾）+ mulCount/gateTotal ≡ 1 哨兵 |

**诚实边界（与 Lean 原件的系数环差距, 逐条标注）**:
- Lean 原件的秩落在 **Rat F**（泛点——免极化、免 char-2 问题; `mixed_mul` 每门两个 cross 项、
  `mixed_output` 输出端是矩阵单位）。本件的 `bilinearize` 把秩落在 **GF(3)（Trit 原生）**上;
  这一步在 Lean 里不存在, 真伪未证 [直觉·未验证]——有限域上「函数恒等 ⟹ 多项式恒等」失效
  （Fermat: A³ = A）是潜在障碍。类型无居民, 无害。
- Lean 的 Build 是 DAG 序列且带除法门（泛点处理）; 本件是表达式树、无除法门（GF(3) 矩阵乘法不需要）;
  树口径的 gateTotal 计入共享子表达式 [边界标注]。
- 机制细节见审计 §K/本节: 泛点追混合偏导 ⟹ 每门至多两外积 ⟹ 张成 ⟹ 秩。

**验证**: standalone exit=0（0 postulate / 0 REWRITE / 0 洞）; 独立检查件 6 签名 exit=0;
顶层名查重唯一（`eval` 与 `CyclicGF27.eval` 同名不同型, 门禁判据按类型比对通过）。

## 十八、矩阵乘法指数线 M19——稀疏加权层 + 文献检索（2026-11-26，用户定案「检索论文 + 镜像」）

> 下界（rank ≥ …）不走表，走**约束**：加权张量的支撑结构约束一切分解形态。
> M19 镜像 Lean `Rectangle/Weights.lean` 的谓词层——Bläser 2003 的 2mn + 2n − m − 2（m ≥ n ≥ 3; 2026-11-28 更正公式, 此前记作 2n²+n−2）、
> 2603.07280/2609.06725 的自动化下界都以它为承重结构。

| 符号 | 位置 | 命题 |
|---|---|---|
| `wmm` / `WeightedRankLE₃` | `TensorRankSparseGF3.agda:51` / `:55` | 加权结构常数（条件处取 w，其余 T₀）+ 加权矩阵张量的 r 项分解（镜像 Lean WeightedRankLE） |
| `suppInd` / `supportSize₃` | `:68` / `:74` | 支撑指示 + 支撑数（嵌套 ℕ 和；镜像 Lean supportSize） |
| `rankLE₃→weighted` | `:82` | 桥：RankLE₃ n r → WeightedRankLE₃ n r (λ _ _ _ → T₁)（mm = 全 T₁ 加权特例；经 ⊗-identityˡ） |
| 哨兵 | `:95` / `:99` / `:103` | 支撑数 1、8（n=1,2）；1×1 加权结构常数 = T₁ |

验证：standalone exit=0（0 postulate / 0 REWRITE / 0 洞）；独立检查件 7 签名 exit=0。
诚实边界：只有谓词层；三条稀疏定律是抽象指数的泛量化命题（K.1：域泛型组合学，无可枚举的
有限核对对象），其有限形态等 exponent 机制镜像口径；限制界词汇（rows/cols/inner、陪集）未镜像。

## 十九、矩阵乘法指数线 M20——限制界词汇与零秩抽取（`TensorRankRestrictGF3.agda`，115 行，2026-11-26 登记）

> 立项 B-T2（`docs/plan/matrix-rank-line-plan.md`）。下界机制的词汇层：2609.06725（F₂ 上 3×3 ≥ 21）
> 的证明对象 = 「限制界约束每个子空间里第一因子的个数」+ 陪集分析 + 穷举；Lean 的 DegreeBound
> 同样以这三把尺子（rows/cols/inner）计量。

| 符号 | 位置 | 命题 |
|---|---|---|
| `suppRows` / `suppCols` / `suppInner` | `TensorRankRestrictGF3.agda:51` / `:55` / `:59` | 完成集计数：同 (b,c) / 同 (a,c) / 同 (a,b) 的支撑格数（镜像 Lean Sparse/Model.lean:15-21 的 Finset.filter .card） |
| `sumℕ-const` / `sumℕ-one` | `:67` / `:72` | Σ_{i<n} c = n·c；Σ 1 = n |
| `supportSize-allT₁` | `:76` | 全 T₁ 加权的支撑数 = n·n·n（对 n 归纳；每层 sumℕ-const + 收尾 *-identityʳ/*-assoc） |
| `mm-cyclic` | `:98` | mm 在循环位 (a,c),(c,b),(a,b) 处 = T₁（三重 oneIf-refl + 双重 ⊗-identityˡ） |
| ★ `weighted-zero` | `:107` | **零秩抽取：WeightedRankLE₃ n 0 w ⟹ w ≡ T₀（处处）**——下界游戏的第一个约束：0 项分解只剩零张量；证明 = 实例化 (x,y,z) = ((a,c),(c,b),(a,b)) + sumFin{0} 定义 + ⊗-identityʳ |

验证：standalone exit=0（0 postulate / 0 REWRITE / 0 洞）；独立检查件 6 签名 exit=0。
诚实边界：陪集/子空间分析未镜像（2609.06725 的第二半）；条件熵词汇（conditional/premium）
要 ℝ 对数，有限口径属立项 B-T3/B-T4。

### 立项 A-T2 执行记录（2026-11-26/27）：Wang 框架 F₂ ⟨3,3,3⟩ ≥ 20 证书的独立复验

`engineering/wang_cert_check.py` + `engineering/tests/test_wang_cert_check.py`（立项书 A-T2/A-T4 的
Python 轨）。复验对象 = `wcgbg/tensor-rank-lower-bound` 的 `cert_matrix_q02_n333`（F₂ ⟨3,3,3⟩ ≥ 20,
arXiv:2603.07280 的机器可查证书; LFS 真身 115KB 文本 + 33MB .btp 回溯档案）。

- **全量 496/496 轨道独立核对通过**（两次全量套件独立 OK: 4133s + 4139s）: 结构规范 RREF 495/496
  （终轨道无约束）+ flatten 14 + forced 14 + degenerate 230 + backtracking 238（含终轨道 ≥ 20）;
- **负控制精确转红**: 篡改 orbit-300 声明 +7 → `claim 24 > proved 17` 在该轨道精确失败 ✓;
- 调试手段: C++ probe（ng-log/tbb shim 编译信任基）逐组合打印对拍, 定位两个移植 bug
  （T1 打包的跨步展平提取、query 群作用方向 Apply vs ApplyInverse）——移植 bug, 非证书问题;
- 意义: 我们的 GF(3) 下界路线（立项 A-T3 = F₃ 实例化自跑）的核对器范式已通（同一框架、同一格式）,
  A-T3 跑出 F₃ 证书后可直接入本核对管线。

## 二十、矩阵乘法指数线 M21——稀疏定律的有限口径（`TensorRankSparseLawsGF3.agda`，462 行，2026-11-27 登记）

> 立项 B-T3（陈述层）+ B-T4 的代理定义。Lean 上界机器的三条定律
> （`Rectangle/Weights.lean:19` DensityBound、`Rectangle/Mask.lean:17` CellBound、
> `Rectangle/Sparse/Law.lean:332` DegreeBound）都以 `exp(exponent F (log I)(log J)(log K))` 的形式出现,
> 那是实数。本件不用 ℝ: 把 `|U|·E ≤ C` 写成「对每个下斜率 p/q 的纯 ℕ 不等式」`|U|^q·(IJK)^p ≤ C^q`。

| 符号 | 位置 | 命题 / 状态 |
|---|---|---|
| `wmmRect` / `WeightedRankLERect` | `TensorRankSparseLawsGF3.agda:79` / `:84` | 矩形加权结构常数 + 加权矩形积的 r 项分解（镜像 Lean `Weights.lean:8`）; M19 的 `WeightedRankLE₃` 是 (n,n,n) 实例 |
| `supportSizeᵣ` / `suppRowsᵣ` / `suppColsᵣ` / `suppInnerᵣ` | `:109`–`:119` | 支撑数与三个完成集计数的矩形版（M19/M20 的方形版定义性相同, 独立检查件 `refl` 核对） |
| `LowerSlopeᵣ` / `UpperSlopeᵣ` | `:152` / `:157` | **指数的离散代理**: 格式 (I,J,K) 的下斜率（每个幂的每个分解都满足 体积^{(p/q)·幂} ≤ 项数）与上斜率（每个幂存在分解 ≤ 体积^{(p/q)·幂}） |
| `DensityBound₃` / `DegreeBound₃` | `:168` / `:177` | ★★ 定律的有限口径, **陈述, 无居民** |
| `CellBound₃` | `:190` | ★★ CellBound 的有限口径——**只有平方输出集实例**（见诚实边界）, 无居民 |
| ★ `lower-slope-boundary` | `:227` | ω₃-boundary ⟹ 方格式 (n,n,n) 的下斜率 3/4: `(n·n·n)^(3m) = (n^m)⁹ ≤ ρ⁴` |
| ★ `upper-slope-strassen` | `:245` | Strassen ⟹ (2,2,2) 格式的上斜率 15/16: `(7^m)^16 = (7^16)^m ≤ (8^15)^m` |
| `pow-exp-strict` / `pow-cancel` | `:267` / `:284` | 底 ≥ 2 时幂对指数严格单调、可约指数（自写, 不走类型类实例） |
| ★ `upper-lower-slope` | `:290` | 同格式的上斜率 ≥ 下斜率: `p′·q ≤ p·q′`（在 m = 1 处对拍） |
| ★★ `saving→upper-slope` | `:325` | **Saving₃ ⟹ 上斜率**: `RankLE₃ n r` 且 `r^q < n^p` ⟹ `UpperSlopeᵣ n n n p (3·q)`（指数换底: Saving₃ 以 n 为底, 格式体积是 n³; m = 0 一侧要用 `*-zeroʳ` 与 `1^k≡1`, 因为变元指数下 `p · 0`、`1 ^ k` 都不归约） |
| `saving-2-7` | `:385` | 可读实例: `UpperSlopeᵣ 2 2 2 17 18`（复用 `cert-strict`, 不重算） |
| `upper-slope-one` | `:369` | 上斜率的**非空性见证**（仅平凡格式）: `∀ p q → UpperSlopeᵣ 1 1 1 p q`——每幂取 `rank-one` 的张量幂; 一般格式的 schoolbook 非空性未做 |
| ★★ `degree-law-boundary` | `:451` | **应用示范**: DegreeBound₃ + ω₃-boundary ⟹ `支撑数⁴·(n·n·n)³ ≤ (432·n³·r)⁴`（U = 整个支撑, I = J = K = n, 下斜率 3/4） |

**数值子句的来源**: `cert-7¹⁶≤8¹⁵ = m≤m+n (7^16) 1951441519231`——7^16 = 33232930569601、
8^15 = 35184372088832 由 Python oracle 整数核对; 同一组里 7^15 ≤ 8^14 **不**成立, 所以 15/16 是这组分母下最紧的见证。

**验证**: standalone exit=0（0 postulate / 0 REWRITE / 0 洞）; 独立检查件 `engineering/kernel_checks/CheckM21.agda`
17 条主签名逐字核对 exit=0; 顶层名全库扫描无重复（首版 `cube` 与三处同名, 已改 `cubeₙ`）。

**诚实边界**:
- CellBound₃ 不是完整的 CellBound: Lean 的 `short i j |u| = min(log i, log j, log|u|/2)` 在一般 |u| 下给出
  实数边长, 格式不是整数格式; 其证明核心 `width`（`Sparse/Degree.lean:562`）是熵型实数量。
  本件只覆盖 |u| = A·A 且 A ≤ i、A ≤ j 的情形——此时 short = log A 精确成立 [边界标注]。
- 三条定律**不证**: 它们在 Lean 里是定理（`coeff_density` / `coeff_cells` / `coeff_degrees`）, 证明走
  Character 定价层（`exponent_le_of_characters`）, 本库没有 Character 对象。
- 斜率代理与 Lean 的 `exponent` 之间的等价（E = inf 上斜率 = sup 下斜率）是外部事实, 需要 ℝ 上的稠密性论证
  [阅读判断·外部]——本件**不陈述也不证明**它, 只保证有限形式自身成立、并与库内两半衔接。
- 上斜率的无条件非空性（schoolbook ⟹ 斜率 1 对一切格式可容）未做: 需要一般格式的 schoolbook 矩形分解, 库内没有。

**本轮踩坑（别再踩）**:
- **三层嵌套的 `sumℕ-cong` 不要手写括号**: 首版最后多关 3 层; 改成带类型的具名绑定（fb / gb / hb）才对。
  编译前跑括号深度自检（逐行累计深度, 负深度即多关）一次抓出两处。
- **单调性引理的「哪个因子固定」**又错了一次: `2 * V^a ≤ V * V^a` 是左因子变, 要 `*-monoˡ-≤`;
  已在 §「别重复实现」记过, 这次仍先写成了 `*-monoʳ-≤`。
- `cong (λ t → t * V) (*-comm V x)` 是把已经是乘积等式的东西又套一层——`*-comm V x` 本身就是 `V * x ≡ x * V`。

### 立项 A-T3 执行记录（2026-11-27）：Wang 框架的 F₃ 实例化——GF(3) 上 ⟨3,3,3⟩ ≥ 17 的机器可查证书

证书 = `engineering/wang_f3ext/certs/matrix_q03_n333_v1.{pb.txt,btp}`（322 KB + 13.0 MB; sha256 见 README §7.1）。
重跑核验 = `bash engineering/wang_f3ext/verify.sh engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt`。

- **结果**: `UNCONSTRAINED TENSOR RANK LOWER BOUND: 17`。逐维（界 / 证明类型）: dim 7: 6–12; dim 6: 9–13;
  dim 5: 10–13; dim 4: 12–14; dim 3: 13–15; dim 2: 15; dim 1: 16; dim 0: **17**。
- **三重核验**: ① 框架自带 C++ verifier `OK`（8.7 s CPU）; ② 独立核对器 `engineering/wang_cert_check_fq.py`
  736/736 轨道（flatten 15 + forced 2 + backtracking 339 + degenerate 380, 回溯重放 22,520,923 个节点, 60 s CPU）;
  ③ 负控制: 终轨道 17 → 24, 在 `orbit 735: claim > proved` 处拒绝; dim 9–5 检查点上四类证明各做过一个负控制, 都精确转红。
- **枚举完整性**（独立于枚举器实现的证明）: 轨道大小守恒 Σ|orbit| = [9 choose d]₃, 10 个维度逐维精确相等。
- **搜不到的边界（诚实）**: 17 < 域泛型已知的 19（Bläser 2003）, **没有刷新 F₃ 的下界**。差距不是数学上的:
  F₂ 公开证书用满 forced product 2^32 + 1e7 步, 这里是 2^28 + （dim ≤ 4）1e6 步; F₃ 每维的极小约束数约 2.5–3 倍,
  `Get` 一次探针原版 2.1 µs（F₂ 约 0.1 µs）。dim ≤ 5 的时间由回溯步数上限主导。
- **工程件**: `engineering/wang_f3ext/`（F₃ 扩展补丁 + 手工构建垫片 + 五处语义不变的快路径 / 剪枝 + 各自的对拍件 + README）。
  本机 bazel 构建崩溃（无 Xcode）, 走 clang++ 直编。
- **这轮修掉的自身 bug**（都不是框架的）: 垫片 `parallel_for` 分块差一（F₂ 回归「碰巧绿」）; 核对器把内核输出的
  `claim_ok` 标志当成了界。教训写入 README §8 与 memory。

**新坑（别再踩）**:
- **「回归通过 ≠ 替身件正确」**: 垫片要针对自己的逻辑单写测试（参数格点全扫 + 对旧版本的负控制）。
- **排查先在崩溃点打印输入**: 这次先怀疑了自己的群作用和上游枚举器（各写了一个独立检验, 都通过）才去加转储, 多走两轮。
- **先量再改**: 我先给 RREF 写了快路径, 空闲时一测只快约 1.7 倍; 微基准显示 `Get` 的时间 3/4 在群作用上。
- **可复现性要说准**: 产物差异全部落在 Mach-O 的 `LC_UUID` 与 ad-hoc 代码签名里（签名覆盖可执行文件名）,
  不能用 `cmp` 整文件比较不同名的产物; 按段比（`otool -l`）。
- **替换正在运行的二进制用 `mv`**（`cp` 覆盖会改写正在被映射的 inode）; 结束进程要按名字精确匹配
  （`pgrep -x`, 不要 `pgrep -f`——后者会匹配到监控自己的命令行, 也曾只杀掉了外层 `time` 包装而漏掉真正的搜索进程）。

**续跑 v2 与搜索层后续（2026-11-27 下午）**——细节在审计 §M.10 与 `engineering/wang_f3ext/README.md` §5.3 / §5.4 / §7.4:
- **续跑 v2**（v1 上 1e7 步全程）: 53 条中间轨道上涨（dim 4: 14 的轨道 151 → 172; dim 3: 15 的轨道 3 → 35）, **终界仍 17**;
  三重验证全过。证书不在 git（轨迹档案 114 MB）, 在 `~/work/wang-f3-certs/matrix_q03_n333_v2.{pb.txt,btp}`。
- **为什么不是再加预算就行**: 回溯证明是对「假想 (L−1) 项分解」的反证, 节点值取所有子节点的最小值;
  dim 0 的 18 以 dim 2 的 14 张平面全部到 16 为前提（v2 一张都没到）。
- **一处差点误报**: 回溯叶子里大量「基 ∪ 选中行」线性相关, 我一度当成可靠性缺口; 查论文后确认重复因子是设计
  （路径项 = 乘积项）。核对器保持与框架验证端逐条一致。
- **新加速**: `Get` 的 NEON 批量内核; 回溯搜索去重键 + 类子集求值（dim 6 CPU 56.79 s → 5.92 s, 轨迹逐字节相同）;
  核对器 `bt_fq.c` 两处越界修复。
- **一处更正（2026-11-27 晚）**: 去重键那一提交在 dim 5 上让搜索**慢了 1.9 倍**（同窗口 1813 → 3389 CPU 秒）, 当时只记了「没有提速」。
  换成紧凑键缓存后 dim 5 为 1086 CPU 秒（扇出 8: 785）, 轨迹仍逐字节相同。教训: 新旧二进制要在同一窗口、同一步数预算下背靠背计时。
- **又是一处更正（2026-11-27 深夜）**: 紧凑键缓存的首版（75de6fdc）在 dim 4 上比最初还慢（丢了上游的提前退出）,
  且缓存的淘汰有 bug（到上限后重建风暴）。重开的续跑 v3 在 dim 4 卡了五个多小时、零产出。两处已修:
  dim 4、1e5 步 最初 860 CPU 秒 → 688（扇出 8: 115）; dim 5、1e6 步 835 CPU 秒。
  教训: 逐字节等价回归只管对不对、不管快不快; 每换一层要在目标维度上同窗口计时, 并把「到上限」的分支单独逼出来测。
- **续跑 v3（2026-11-28 凌晨, 第四次才跑完）**: dim 3 步数 2e7、dim 2–0 步数 3e7; dim 3 有 2 条 14 → 15, **终界仍 17**;
  dim 2 的 14 张平面在 3 倍步数下一张没动。三重验证全过; 证书 `~/work/wang-f3-certs/matrix_q03_n333_v3.{pb.txt,btp}`
  （sha256 03efce71… / 376e8b43…）。另修了日志垫片 `LOG_EVERY_T` 判断写反的 bug（bc94dfe5）——搜索一慢进度行就全没了,
  前两次没能及时发现卡死有它一份。
- **加步数的上限（2026-11-28 01:25 实测）**: dim 2–0 开 3e8 步, 32 分钟后进程占用 25 GB、交换区 13.4 / 14.3 GB, 已杀。
  原因是回溯证明的轨迹全程在内存里、随步数增长。dim 4 卡在时间上、dim 2 卡在内存上: 这台机器上「加步数」走不到 18。
  我挂的内存哨兵量的是 RSS（3–4 GB）, 没响——macOS 上要看占用（top 的 MEM）或交换区。

## 二十一、矩阵乘法指数线 M22——指标集泛型的秩分解与结构引理（`TensorRankIndexGF3.agda`，252 行，2026-11-28 登记）

**起因**：用户问「3×3 能不能用代数结构闭包做数学证明、不靠暴力搜索」，要求先盘点、先规划、想清楚再尝试。
盘点与判断写在立项书「立项 C」；本件是按计划走的第一步。

**文件**：`src/Sovereign/Algebra/LinearAlgebra/TensorRankIndexGF3.agda`。

- §1 `RankLE X Y Z T r`：指标集泛型的 r 项秩分解（X Y Z 任意集合，T : X → Y → Z → Trit）；
  `rankLE₃→idx` / `idx→rankLE₃` 与 `RankLE₃` 往返。
- §2 ★ `rank-pull`（沿任意映射 g : X' → X 拉回）、★ `rank-invar`（g 有左逆 h 时搬回原张量）。
- §3 ★ `rank-restrict`（线性限制：子空间的基由 s : Fin k → Fin m 给出，限制后的结构常数
  Σ_x s j x ⊗ T x y z 仍有 r 项分解；核心等式 `restrict-eq`）。
- §4 ★ `rank-swap`（两个输入对换）、★ `rank-rot`（三变元轮回）。
- §5 `bläser₃-boundary : Set` = ∀ r → RankLE₃ 3 r → 19 ≤ r（陈述，无居民）；
  ★ `bläser₃→flatten`（它蕴含展平下界 r ≥ 9）；`sentinel-compatible`（19 ≤ 23）。

**核对**：`agda` exit=0；0 postulate / 0 REWRITE 规则 / 0 洞。
独立检查件 `engineering/kernel_checks/CheckM22.agda`（库外检查件，不进 `src` 门禁；2026-11-28 从 /tmp 转存，转存后重编 exit=0；2026-11-29 起在仓库的 `engineering/kernel_checks/`）：21 条（主签名逐字重述 + 读法检查：对换两次 = 没动、轮回三次 = 没动、
Laderman 分解先拉回再限制仍是 23 项、陈述层展开），exit=0。
oracle `engineering/oracle_tensor_rank_gf3.py` 新增 M22 一节，ALL_PASS：
rank-pull 3072/3072；rank-invar 384/384，负对照（非置换 g）0 个 h 能恢复；
rank-restrict 19216/19216，独立路径（三线性型 = 普通矩阵乘法）1200/1200，负对照（s = 2·e_x₀）恰 8 次；swap / rot 64/64。

**诚实边界**：不改进任何下界数字（库内 n = 3 仍是 r ≥ 9）。它交付的是以后任何一条下界证明都要用的结构事实
（Wang 框架 §3.1 命题 1 的 monotonicity / invariance）。一般线性换元的完全不变性（「(T∘s)∘s⁻¹ ≡ T」）未做。

**同日更正（文献）**：此前库内 4 处把 Bläser 的 19 写成「2n²+n−2」。按 arXiv:2603.07280v11 引言逐字核对：
R(⟨n,m,n⟩) ≥ 2mn + 2n − m − 2（m ≥ n ≥ 3），任意域，秩；出处是 2003 年 «On the complexity of the multiplication
of matrices of small formats»。1999 年那篇给的是 (5/2)n² − 3n。已改：立项书「现状」与 B-T6、审计 §L、
`TensorRankSparseGF3` 头注（改后重编 exit=0）、本文件 §十八。

**新坑（别再踩）**:
- **类型签名里的隐式变量不进函数体**: `restrict-eq {k m r} …` 的定义体里要用 m / r, 必须显式绑成模式
  `restrict-eq {m = m} {r = r} …`; where 块 / let 块的局部签名里同样取不到。
- **「提公因子」的 u 是函数不是值**: `sumFin-scale₃ k u c` 里 u : Fin r → Trit; 写成 `(ra ρ i)`(i 未绑定)是 NotInScope。
  要的是 `λ i → ra ρ i x`。
- **括号自检脚本别用 `line.split('--')`**: 它会把首行 `{-# OPTIONS --rewriting … #-}` 从 `--` 处切开, 误报一个没闭合的 `{`;
  而正文里真正的错误(第一行多一个右括号)反而被平衡计数掩盖——逐个应用各占一行, 再用脚本数, 才定位到。

## 二十二、矩阵乘法指数线 M23 / M24 / M24-a——Hopcroft–Kerr 的 2×2 排除论证：GF(3) 上 ⟨2,2,2⟩ 的秩恰为 7（2026-11-28 登记）

**起因**：用户对 C-T2（Hopcroft–Kerr）说「开始」。动笔前先读原始论证：Wang 论文（arXiv:2603.07280v11）§2 与附录 C
给出 F₂ 上 ⟨2,2,2⟩ ≥ 7 的完整走例；再让框架在 F₃ 上跑了一遍 ⟨2,2,2⟩（枚举与下界各 0.0 秒，10 个轨道，下界 7），
把它的证明树当作路线的预言。Agda 里的证明沿同一棵树：全空间 ≥ 1 + 超平面 → 每个超平面含一个 K 型子空间
（K = span{J, E₂₂}，X = [[0,a],[-a,d]]）→ K 上 forced product（两个单积切片 + 残差展平 4）。

**文件**（三件，全部 exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）：

- `src/Sovereign/Algebra/RingTheory/TritStdlibRing.agda`（M24-a，125 行）：Trit 作为标准库的 `CommutativeRing 0ℓ 0ℓ`
  （★ `trit-comring`，逐字段取 Base/Trit 的律）+ Trit 上的环求解器 `module TritSolver` + 可判定相等 `_≟ₜ_`。
  库内已有 12 个模块把 ℕ 的算术重排交给标准库 solver（ListBounds / GF3HammingCount / Ring3pow11 等），这是同一个做法在 Trit 上的实例。
- `src/Sovereign/Algebra/LinearAlgebra/TensorRankAlgebraGF3.agda`（M23，598 行）：指标集泛型、与 2×2 无关的四条操作。
  `skip` / `skip-sum`；★ `rank-drop`、`rank-drop₃`（去掉恒零的一项）；`TritInv`、`sumFin-nonzero`；
  ★★ `slice-normalize`（Hopcroft–Kerr 的代换：切片是非零的秩一张量 f ⊗ g ⟹ T = f⊗g⊗w ⊕ 余项，w c ≡ 1，余项少一项；
  证明就是 Gauss 消元）；
  ★ `SpanGen`（切片张成：`span-full` 一切切片组合都在第一因子的张成里；`bound` 计数下界：嵌入 Fin (3^d) ⟹ d ≤ r；
  这是 M16-B 展平下界的推广）；
  ★ `rank-linvar` / `rank-change₂` / `rank-change₃`（线性换元：M22 `rank-restrict` 的逆向一半）；`rank-cong`。
- `src/Sovereign/Algebra/LinearAlgebra/TensorRankHK2GF3.agda`（M24，977 行）：
  ★★ `rank-2x2-lower : ∀ r → RankLE₃ 2 r → 7 ≤ r`；`rank₂₂₂-is-7`（下半本件、上半 M13 的 `rank-strassen`）；
  ★ `K-bound`（K 上 ≥ 6：`slice-normalize` 两次 + `res-flatten`）；
  ★ `res-flatten`（残差的 y-切片张成 4 维：四个权重恒给出 δ₂, δ₃, −δ₀, −δ₁，与两次规范化留下的未知量 u, v 无关）；
  ★★ `hyper-wit`（80 个非零泛函各一个 K 型子空间的见证，`Good` 记录四条恒等式：`ker` / `inv-A` / `inv-B` / `move`）；
  ★ `transfer`（沿见证把 W 上的分解搬到 K 上）；`check-weaker`（与展平下界相容）。

**核对**：

- 三件 `~/.local/bin/agda -i src …` 各自 exit=0（本机没有全库门禁，只编了动过的模块与检查件；
  头注改过的 `TensorRankGF3` / `TensorRankFlattenGF3` 也重编 exit=0）。
- 独立检查件 `engineering/kernel_checks/CheckHK2.agda`（库外检查件，不进 `src` 门禁；运行方法见同目录 README.md）：54 条，exit=0。含主签名逐字重述，以及读法检查：
  `chk-no-below : ∀ r → r < 7 → ¬ RankLE₃ 2 r`（特别地 `chk-no-6 : ¬ RankLE₃ 2 6`）、
  `chk-strassen : 7 ≤ 7`（定理作用在库内真实的 7 项分解上）、见证行的闭值（`Wit.row … ≡ T₂` 等由内核算出）、
  计数下界在零张量上的实例。
- **负控制（M24，均在副本上做，做完恢复，文件哈希不变 `297ca25aed9d0d39…`）**：
  ① 把 trace 泛函 (1,0,0,1) 那一行的 (P,Q) 换成 (I,I)：内核在该行拒绝——`tt` 的类型 `True (good? …)` 归约成 ⊥，报 `⊤ is not a subtype of ⊥`；
  ② 定理结论改成 8 ≤ r：拒绝（`6` 与 `7` 不等）；③ `K-bound` 结论改成 7 ≤ r：拒绝。恢复后 exit=0。
- oracle `engineering/oracle_tensor_rank_gf3.py`（新增 M23/M24 一节）ALL_PASS：forced product 残差 26244/26244
  （6561 组 (u,v) × 4 个权重），负对照（λ₃ 漏一项）4374 组；超平面分类 80/80（实际用到 17 对 (P,Q)），
  负对照（(I,I) 对多少个泛函不成立）72 个，计数（ℓ 的矩阵秩 1 的 32 个、可逆的 48 个）；
  端到端（Strassen 的 7 项各当一次 i₀：限制 → 搬到 K → 两次规范化 → 残差权重）7/7；分类表对账 81 行逐字一致。
- `engineering/tests`：161 tests OK（2 skipped）。
- 重名：手工模拟门禁（本机 `check_duplicate.sh` 是薄壳）。`T₀≢T₁` 库内已有两处（`NumberTheory/DiscreteFibonacci`、
  `Synthesis/Analysis/EqualityTruncation`），本件改为 import 前者，不写第三处。其余无完全相同的签名。
- 框架的 2×2 证书入库：`engineering/wang_f3ext/certs/matrix_q03_n222_v1.{pb.txt,btp}`（README §7.7）；
  框架 C++ verifier exit=0，负控制（终界 7 → 8）rc=134。

**文献核对（2026-11-28，用户指出「C-T2 先核对 Hopcroft–Kerr 的域假设」——动笔前没做，事后补做）**：

- 动笔前实际做的是: 读 Wang 论文 §2 / 附录 C（F₂ 的走例）+ 让框架在 F₃ 上跑 ⟨2,2,2⟩。**没有对照 Hopcroft–Kerr、
  Winograd 的原文**。
- Hopcroft–Kerr，一手来源已读: Cornell 技术报告 TR69-44（1969-09，扫描件，`~/work/lit/HopcroftKerr_TR69-44_1969.pdf`）。
  报告第 15 页「Minimality of the number of multiplications」: 下界**只在 GF(2) 上证**——
  「we will assume that the elements of the matrix are binary numbers and addition and multiplication are modulo two」，
  靠「整数上的算法取模 2」约束整数情形，并明说反方向不一定成立。所以 **GF(3) 不在 Hopcroft–Kerr 的定理范围内**;
  用户的担心是对的。网络搜索的小模型摘要说「Hopcroft–Kerr 证的是任意域」——是错的，以一手来源为准。
- Winograd 1971（Linear Algebra Appl. 4, 381–388; zbMATH 0225.68018 只给书目）: **域假设没有查到**——原文付费墙，
  zbMATH 评论不开放;二手说法不一（Wang 引言说 ℚ;搜索摘要说特征 ≠ 2 且自标「不是引文」）。[未核对原文]
- 结论不变: GF(3) 上的 7 来自本件的内核证明, 不依赖上面两篇。证明里唯一与 F₃ 绑定的是那张 80 行的见证表;
  K 上的 forced product 与残差的切片下界对任意 u, v 成立, 不含特征假设。
- 顺带查到一处**文献自身的不一致**（未裁决, 留给 C-T3）: Ballard–Ikenmeyer–Landsberg–Ryder 2018（arXiv:1801.00843）引言写
  「M⟨3⟩ 秩的最好下界是 16 [17]」, [17] 是 Landsberg–Michalek 的**边界秩**界 2n²−n+1（ℂ）;
  而 Wang 2026 引言说 Bläser 2003 给 19（秩, 任意域）。两者的对象（边界秩 / 秩）与域（ℂ / 任意）都不同,
  谁对、是否只是措辞疏漏, 要读 Bläser 原文才知道。本仓库 `bläser₃-boundary` 的陈述依据的仍是 Wang 引言这一二手来源。
- 展平这条线的文献值（Landsberg–Michalek, arXiv:1608.07486 引言; 全是 ℂ 上的**边界秩**）:
  Strassen 3n²/2 → Lickteig → Landsberg–Ottaviani 2012 用 Koszul 展平 2n²−n → 2016 得 2n²−n+1 → 本文 2n²−⌈log₂n⌉−1。
  n = 3: 15、16、15。特征 3 下是否成立没有查。

**这次抓到的自己的错**（都发生在 oracle 或编译阶段，没有进内核）：

- 残差的第四个权重手算时把 R(a, b₁₁, c₀₁) 写成 1−v₃（实为 −v₃），6561 组全错——独立实现抓到；
- 残差的参数 u 写成 w₀ + w₀₁·w₁（实为 w₀ − w₀₁·w₁）——端到端 7 个里错 4 个；
- 一度想只用「带符号置换」类的对称搬分解，枚举发现 80 个泛函有 32 个覆盖不到 ⇒ 必须上一般的 P X Q⁻¹。

**诚实边界**：

- 这是把一个已知的、经典的证明形式化，不是新数学结论。n = 3 的下界不变（库内仍是 r ≥ 9；文献 19，搜索 17）。
- 超平面分类没有抽象证明：实现是一张 80 行的见证表，每行由内核归约核对（`mkW … tt`）。
  「80 个非零泛函分两个轨道」在本仓库是 [直觉·未验证]，表不依赖它。
- `span{I, J}` 那个轨道（框架用回溯）在 Agda 证明里用不到。
- 依赖标准库的 `Algebra.{Bundles, Structures, Solver}`（反射生成的证明项仍由内核检查）。
- 独立核对器 `wang_cert_check_fq.py` 写死了 n = 3，2×2 的框架证书没有做独立核对（只过了框架自己的 verifier）；
  它在仓库里只是路线图，定理的权威是 Agda 内核。
- M23 的 `_≡ₜ?_` 与 M24-a 的 `_≟ₜ_` 是两份可判定相等（类型相同、名字不同）；没有合并，因为不想让通用的 M23 依赖求解器模块。

**新坑（别再踩）**:

- **隐式集合变量要写 `: Set`**：`∀ {X Y Z} → (X → Y → Z → Trit) → …` 这种签名，若没有别的东西把 level 钉住，
  模式变量的类型就是悬着的 level 元变量，报 `UnsolvedMetaVariables`（位置在各个模式变量上，很容易误判成别的问题）。
  M22 的引理没事，只是因为返回类型 `RankLE … : Set` 顺带约束了它们。写成 `∀ {X Y Z : Set}`。
- **内联的等式链过不了，拆成具名带类型的步骤就过**：`trans (cong … (sym (sumFin-scale …))) (trans …)` 内联时，
  推断类型里留着未归约的 λ 应用，元变量解不出来；同样三步各给一个 `s1 : A ≡ B` 的签名就一次通过。以后每条链都这么写。
- **内核不会去反演 `sumFin` 的模式匹配来猜张量参数**：`rank-drop₃ _ record{…}`、`sumFin-nonzero _ h` 里的 `_` 都是
  `UnsolvedMetaVariables` + `Refusing to invert pattern matching of sumFin`。张量、被加项一律显式写出。
- **Trit 的 ⊕ / ⊗ 对中性项不归约**：`x ⊗ T₀`、`T₁ ⊗ x`、`x ⊕ T₀` 在 x 是变量时都不动（库里有 `⊗-zeroʳ` 等引理正是为此）。
  所以闭指标上的求和会留下「尾巴」，残差恒等式不能靠 `refl`。解法：给 Trit 建标准库交换环 + ring solver
  （`TritStdlibRing`），每步「具名 + 带类型」，环内重排交给 `TritSolver.solve`；它只认 ⊕ / ⊗ / negate / 字面量，
  δc、sumFin、Fin 的结构要先用手写引理化成干净形状（`sum₂-eval` / `sum₄-eval` / `Rc` / `Rd`）。
- **`trans A B` 后面没有括号**：我惯用的 `trans (cong f e)
 (solve …)` 形式里 `trans` 后面不跟左括号，
  所以第二参数结束处不要再补右括号——这次连续四处在同一个地方多写了一个。
- **where 块里的名字会遮蔽外层模式变量**：`Wemb u v κ y = trans (steps y) (cleanup y)` 里又写 `steps : ∀ y → …`，
  内层的 y 与外层的 y 不是同一个，报 `y₁` 与 `y` 不等。外层已经有的变量不要再量词化。
- **`λ` 是关键字**：不能给变量取名 `λ`（`∀ λ x →` 被读成 λ 抽象，报 `Missing body for lambda`）。
- **`T₁` 是 Trit 的构造子**：局部定义取名 `T₁` / `T₂` 会 `ClashingDefinition`。
- **`Record.field` 不随模块导出**：`open SpanGen …` 不写 `public`，外面就取不到 `W`；record 字段名要 `open` 过才能在
  record 字面量里裸用。
- **`toWitness {a? = d} tt` 在 d 是中性项时过不了**：`tt : ⊤` 对不上 `T (isYes d)`。把「判定为真」做成显式参数
  （`mkW … : True (good? …) → …`），表里每行传 `tt`，闭项时归约成 ⊤，不成立时是 ⊥。

**事故与更正（2026-11-28，下一轮自查发现）**：

- 当时的本地提交（`48ec3e70`、`1ac6961f`；按用户建议压缩后这两个提交已不在历史里，内容并入压缩后的那一个）里的
  `engineering/oracle_tensor_rank_gf3.py` 是**空文件**（0 字节）。
  上一节「核对」里「oracle … ALL_PASS」在那次运行时是真的，但提交进去的不是那个文件。
- 原因：改它的顶部说明时写成了 `open(p, 'w').write(open(p).read().replace(…))`——Python 先求值 `open(p, 'w')`
  把文件清空，再去读它。随后那次「oracle exit=0」是空脚本运行成功，被当成了通过；提交前既没有重跑测试，
  也没有看 `git diff --numstat`（那里会显示 567 行全删）。
- 影响范围：只有这一个文件、只有本地两个提交。远端 `c76d52d9` 的版本完整（24,178 字节 / 567 行）；
  同一天改过的其它文件、当时还在仓库外的检查件与 memory 都不空（逐个查过）。
- 恢复：以 `c76d52d9` 的版本为基底，把当天的 M23/M24 一节按原样重放（相对基底 **+325 行 / −0 行**，892 行）。
  忠实性核对：oracle ALL_PASS 且各项数字与截断前逐项相同（残差 26244/26244、负对照 4374；分类 80/80、
  试探 11478 对、实际 17 对、负对照 72、32/48；端到端 7/7）；重新生成的分类表与已提交的表 81 行逐字一致；
  `engineering/tests` 161 OK（2 skipped）。
- 别再踩：① 改文件一律「先读进内存、改完、再写」，禁止在 `open(p, 'w')` 的参数里读同一个文件；
  ② 改完任何文件先看 `wc -c`；③ 「exit=0」不算通过，要看预期的输出标记（ALL_PASS）且输出非空；
  ④ 提交前看 `git diff --cached --numstat`，任何文件出现「行数归零」先停；⑤ 最后一次编辑之后必须重跑测试。

**对一份外部评估文档的核对（2026-11-28，用户贴来并附建议；按「对照记录核」处理，不当指令）**：

- 「阶段 0：审计 17」——重跑 `engineering/wang_f3ext/verify.sh`（对 v1 证书）：① 框架 verifier `Verified. Rank lower bound … is 17`；
  ② 独立核对器 736 轨道全过（展平 15 / forced 2 / 回溯 339 / 退化 380，回溯节点 22,520,923）；③ 负控制（终界 17 → 24）
  `orbit 735: backtracking kernel rejected`，rc = 1。**17 是下界证书**（排除了 ≤ 16），仓库文档里没有任何「17 项分解」的说法
  （README §7.3 本来就写着「它是下界」）。不需要排查。
- 外部文档的数字：子空间总数（56,632 / 8,283,458 / 13,721,229,088）、各维子空间数、射影点数都对；
  **群阶三个数里两个与标准公式对不上**（⟨3,3,3⟩/F₃ 写 126,157,824 = |GL₃(F₃)|² 没算转置，而 F₂ 那一行算了；
  ⟨2,3,3⟩/F₃ 写 269,568，|GL₂(F₃)|·|GL₃(F₃)| = 539,136），「群阶放大 2,235 倍」同口径应为 4,470。
- 外部文档的代码库盘点是另一个代码状态（85–272 个文件、`jac_*` 模块名；本仓库 1066 个文件，点名的 18 个模块里
  只有 `Trit` / `A4Group` / `BurnsideT6` / `GF9` 存在）。它说「完全缺失」的三阶张量秩 / 双线性分解 / 商约化模块，
  库内有 12 个（`TensorRank*`，M16–M24）；它提议当「首个测试用例」的 Laderman 23 项正例早就在内核里（M17）。
- 文献（arXiv 摘要，经代理核）：Tomar 2610.11823（F₂ = 23）的摘要里没有「互补幂等」——
  是替换法 + 对 Wang 的 496 类中的 111 类收紧界 + 27×27 展平约束秩 + 列出全部可行的 22 个首因子集合 + **精确补全搜索**。
  「互补幂等」出自 Yang 等 2609.18722（F₂ ≥ 21 的结构证明）：容量约束与有限几何先把 20 项分解逼到秩剖面 (16,1,3)
  （Σ 秩 = 27），这时秩次可加性取等 ⟹ 各项两两零化的幂等元 ⟹ 与「至多一个首因子可逆」矛盾；全文（含有限商界）有 Lean 形式化。
  另两篇存在：Rudich–Rousseau 2610.01639（整数系数递归算法 ≥ 22，496 个子问题解出 359 个）、Wang 2609.06725（F₂ ≥ 21）。
- 互补幂等恒等式：手推复核成立；oracle 原型（`engineering/kernel_checks/proto-idem_oracle.py`，未入库）在真实分解上核对通过——
  Laderman 23 项（GF(3)）：首因子秩剖面 (17,4,2)，Σ 秩 31，Δ = 4，恒等式 529 对零失配；
  Strassen 7 项：剖面 (6,1,0)，Σ 秩 8 = 2³，**Δ = 0**，`R_tᵀ B_t C_tᵀ L_t = I` 成立；负对照（改一个系数）恒等式失败。
  两处与外部文档的写法不同：① 按行主序向量化，恒等式是 `A_t B_s C_tᵀ A_s = δ_ts A_t − l_t m_sᵀ`（C 带转置；
  不带转置时 Laderman 上 266 处失配）；② X、Y 不必满列秩（Laderman 的 rank X = 27 < N = 31），
  但 rank Γ = 27 与 rank Π = Δ 仍成立（幂等元的秩 = 迹 = n³）。
- F₃ 上 3×3 的低维商界（外部文档「阶段 3」的前两步）**本仓库证书里已有**：736 个轨道按余维 0–9 的个数是
  1, 3, 14, 84, 266, 266, 84, 14, 3, 1；直线 3 个轨道，下界 3 / 6 / 9（秩 1 / 2 / 3）；
  平面 14 个轨道，下界依次为 6, 6, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 12，其中不含秩-1 点的恰 8 个（下界 8, 9, 9, 9, 10, 11, 11, 12）。
  余维 1 的 3 个超平面轨道下界都是 16。

## 二十三、矩阵乘法指数线——F₃ 容量–剖面探针（2026-11-28 登记；工程件，不进内核）

**起因**：用户第六条消息定方向——「走探针，明确不做 C-T3（至少现在不做）」，并说 F₃ 容量–剖面枚举
「花一个会话就能决定幂等是否值得形式化」。

**结论先写**：主问题**未决**——没有找到 r = 19 下满足全部容量约束且 Σ 秩 ≥ 28 的首因子配置，也没有证明它不存在。
本节的产出是三样可复用的东西（容量表、查表件、五道验证）和若干实测事实。
**不改进任何下界；库里 n = 3 不变**（展平 r ≥ 9；工程证书 ≥ 17）。据此的建议是**现在不形式化幂等恒等式**（理由见末尾）。

**问题**。「互补幂等」恒等式（§二十二末）只在 Δ = Σ_t rank(a_t) − 27 = 0 时有刚性。所以先问：
r = 19 的假想分解是否被**容量约束**逼进 Δ = 0？若是，幂等法在 F₃ 上有抓手；
若能给出一个满足容量约束而 Δ ≥ 1 的首因子配置，这条路在 r = 19 就用不上。

**容量约束（推导）**。设 T = Σ_{t<r} a_t ⊗ b_t ⊗ c_t 是 ⟨3,3,3⟩ 的分解，首因子 a_t ∈ A（9 维）。
W ⊆ A 是子空间，N(W) = #{t : a_t ∈ W}。把第一变元限制到 V ⊆ W^⊥（零化子），首因子落在 W 里的项全消失，
剩下 r − N(W) 项给出 T|_{V×B×C} 的分解，所以 L(V) ≤ r − N(W)；取 V = W^⊥ 最强：**N(W) + L(W^⊥) ≤ r**。
证书 `certs/matrix_q03_n333_v1.pb.txt` 里「余维 c」的条目，其约束行张成的正是某个 c 维 W，
于是 736 个轨道给出一切 W^⊥ 的下界（§二十一 A-T3，三重验证过）。

**容量表**（r = 19；`engineering/wang_capacity_probe.py` 从证书重算；`test_capacity_table_r19` 守住）：

| dim W | 轨道数 | L(W^⊥) 的取值 | cap = 19 − L |
|---|---|---|---|
| 1（直线） | 3 | 16 | 3 |
| 2（平面） | 14 | 15 | 4 |
| 3 | 84 | 13 / 14 / 15 | 4–6 |
| 4 | 266 | 12 / 13 / 14 | 5–7 |
| 5 | 266 | 10–13 | 6–9 |
| 6 | 84 | 9–13 | 6–10 |
| 7 | 14 | 6, 8, 9, 10, 11, 12 | 7–13 |
| 8（超平面） | 3 | 3 / 6 / 9（= 3 × 法向量的矩阵秩） | 10–16 |

即每条直线最多 3 项、每个平面最多 4 项、每个 3 维子空间最多 4–6 项。
⚠ 上一会话摘要里那张表的「d」一列混用了两个含义，以本表为准。

**文件**：

- `engineering/wang_f3ext/standalone/orbit_lookup.cc`（查表件；`bash engineering/wang_f3ext/build.sh 3 lookup …`）：
  把证书的 736 个轨道装进上游 `OrbitMap`（Store = 右乘 GL₃ 共 11,232 个，Query = 左乘 GL₃ × 转置共 22,464 个；
  约 830 万个表项），之后任给 W 的一组基，一次查到 L(W^⊥)。`C` 命令完备地检查一个首因子配置：
  候选子空间用**子集法**枚举——违规的 W 满足 N(W) ≥ t := thr(dim W)，而它的点张成 W，故其中有 t 个点张成恰为 W。
- `engineering/wang_capacity_probe.py`（驱动：容量表 + 五道验证，`ALL_PASS`）与
  `engineering/tests/test_wang_capacity_probe.py`（10 项；查表件缺失时 5 项跳过、降级为 `TABLE_ONLY`）。
- `engineering/wang_f3ext/build.sh` 新增目标 `lookup`；`engineering/wang_f3ext/README.md` §7.8。
- 探索性脚本与会话日志在 `engineering/kernel_checks/probe-capacity/`（库外，不在 `src` 里）（会话级，原样保存，不保证可重跑）。
- 上游盘点：`wang-tensor-rank`（origin/main = `9db3d21`，无新提交）**没有**任何容量 / 剖面 / 幂等代码；本仓库此前也没有。
  归属（更正，凭 arXiv:2609.06725 摘要）：capacity-and-profile 策略出自 **D'Ambrosio**，Wang 那篇是把它与自己的自动化框架结合；
  本文首版写成了「Wang 论文的策略」。

**对三份外部总结的核对**（2026-11-28，用户贴来的外部文本；文献部分只到摘要级，经代理取 arXiv）：

- 与记录一致：全子空间数 F₂ 8,283,458 / F₃ 13,721,229,088；平面数 43,435 / 8,069,620；群阶 56,448 / 126,157,824；
  容量表；L = 12 平面的结构（808,704 = 10.02%）；H₀ 内部穷举；负控制是终轨道 17 → 24；全量测试跳过的 2 项是显式门控的
  （F₂ 496 轨道全量核对要 `WANG_FULL=1`，F₃ 全量核对要 `WANG_F3_CERT`）。
- 对不上（文献）：① ω < 2.371552 出自 Vassilevska Williams–Xu–Xu–Zhou（arXiv:2307.07970，2023），不是 Alman 等；
  Alman–Duan–Williams–Xu（arXiv:2404.16349）v3 摘要报的是 ω < 2.371177（配合 arXiv:2608.16884 的数值优化）。
  ② 「ℤ 上精确秩 23 已闭合」不成立：arXiv:2610.01639 摘要写的是「任何带整数系数的 3×3 **递归**算法」下界 22（不排除 22，且限递归类）。
  ③ F₂ 的 ≥ 20 出自框架论文 arXiv:2603.07280，≥ 21 出自 arXiv:2609.06725；外部文本把两者记在同一篇名下。
  ④ Burichenko 2022（arXiv:2211.03404）证的是：不存在长度 ≤ 23、以 S₄ × S₃ 为自同构群的算法（ℂ 上）——对；
  但「Laderman 23 正是破坏对称性的」不对：按 Burichenko 2015（arXiv:1508.01110）摘要，Laderman 算法的自同构群是 S₄。
  ⑤ Conner–Harper–Landsberg（arXiv:1911.07981，2019）：ℂ 上边界秩 ≥ 17——对；「2023」「Smirnov 2013 边界秩 20」没查到。
- 对不上（本地）：① 「F₉ 可用」不对：矩阵族只支持素域（`build.sh` 的 M 只能取 1）。② 「SIMD 2.1 µs → 0.55 µs（4.6–6.4×）」
  自相矛盾（那是 3.8×），且不是记录里的数（README §5.2 是每探针 24–61 ns 对标量 171–291 ns）。
  ③ 「dim 6 从 251 s → 10.9 s（23×）」记录里没有。④ 「8 个首因子落在 F₂₇ 子代数的可逆部分里」说反了：
  全可逆平面是 W 的**零化子**，8 个点落在 7 维的 W = {x : ⟨x, A⟩ = ⟨x, AN⟩ = 0} 里。
- 建议本身的问题：「主动构造一个坏类型的 8 点 + 其余 11 点」得到的是一个**至少有一处违规**的配置（那 8 个点所在的
  W 恰是坏类型），推不出「零违规配置存在」，更推不出「r = 19 被封死」。另外「零违规配置存在 ⟹ 幂等值得做」也不成立：
  若可行的配置里有 Δ ≥ 1 的，正是幂等刚性形式用不上的情形（见上文 (A)/(B)/(C)）。
- 这些「建议」没有执行，等用户定。

**验证**（2026-11-28，全部通过）：

| 验证 | 做法 | 结果 |
|---|---|---|
| 自检 | 每个证书条目取 4 个随机群像，`Get` 必须命中同一个界并由见证还原 | 736 × 4，0 失败 |
| 见证重放 | Python 用**自己写的**矩阵乘法重放 v ↦ (L·τᵗ(v))·R⁻¹，必须落回证书条目的子空间 | 60/60；穷举批各 40/40 |
| 两套完备枚举互证 | C 的子集法 vs 纯 Python 的子集枚举（独立实现） | 候选数与违规多重集逐项相同 |
| 真实分解 | Laderman 23 项的 23 个首因子在 r = 23 下必须零违规；对照 r = 22 应有违规 | 645 个候选、0 违规；r = 22 有 17 处 |
| L = 12 平面的结构 | 穷举过三条固定直线的全部 3,280 个平面；代表束全可逆与行列式型；全枚举 3×3 矩阵后双计数 | 见实测事实第 4 条 |

两条负对照在测试里：见证的界或所指轨道被改动后复核必须失败；一条直线上放 4 个点必须在 dim 1 被报出。

**实测事实**（都是「按证书界」的陈述；查表件 + 驱动给出）：

1. **随机 19 点配置的违规量级**：7 个互不相同直线的随机配置 665–1121 处。按类拆（4 个随机配置共 3,435 处）：
   「7 维子空间里恰 8 个点而零化子是 L = 12 的平面」38%，7 维的其它情形 34%，超平面 16%，6 维 12%，5 维以下 0.3%。
   所以「7 维 + 8 点 + L = 12」只是最大的一类，不是唯一的；再加上第 3 条，至少有两类约束没法靠「把点摊开」来满足。
2. **类型分布**（随机平面，大样本 6,000 个）：L = 6 / 8 / 9 / 10 / 11 / 12 各 8 / 3 / 1450 / 1994 / 1908 / 637 个——
   约 10.6% 的平面是 L = 12（见第 4 条的精确计数 10.02%）。
3. **码表事实**（codetables.de 的 Brouwer–Grassl 表，下界 = 上界）：[19, 9]₃ 的最大最小距离是 **7**，[19, 10]₃ 是 **6**。
   推论：任何 19 点配置必有某个超平面含 ≥ 12 个点（其法向量须为秩 ≤ 2 才不违规），且必有 ≤ 6 个点线性相关；
   「任意 7 点无关」的配置不存在，所以 8 点 7 维子空间躲不掉。
   [文献事实·未独立核验：Griesmer 界本身只排除到 d ≥ 10 与 d ≥ 9，更强的 d ≤ 7 / d ≤ 6 是表里的结果]
4. **L = 12 的那个平面轨道的精确结构**（证书位置 17；程序核对：穷举 + 双计数；测试守住）：平面里 8 个非零元素**全部可逆**，
   即 K = A·span{I, N}，A 可逆、N 的特征多项式在 F₃ 上不可约（N 生成 M₃ 里的一份 F₂₇）。
   代表元 span{A, B} = span{022110100, 020100001}（行主序 9 位），det(xA + yB) = x³ + x²y + 2xy² + y³。
   这类平面共 808,704 个 = 全部平面的 10.02%（全枚举 19,683 个 3×3 矩阵：没有 F₃ 特征值的 3,456 个；
   11,232 × 3,456 ÷ 48 与 576 × 11,232 ÷ 8 两种数法一致），与随机抽样的 10.1–10.6% 相符。
   含奇异矩阵（秩 1 或 2）的平面都不属于这一类。
   所以「8 个点张成的 7 维子空间 W 恰好是坏类型」⟺ 这 8 个点同时被两个矩阵 A、AN 零化（A、N 如上）；
   类型只由 W 自己决定，与配置里其余的点无关。
5. **穷举**（过一条固定直线的平面共 3,280 个，全查）：过秩 1 矩阵的平面 L 只取 6 / 9 / 10（152 / 2552 / 576 个）；
   过秩 2 矩阵的平面从不取 12；过可逆矩阵的平面有 576 个是 L = 12。
   **秩 1 法向量超平面 H₀ = {x₁₁ = 0} 内部**（全查）：7 维子空间 3,280 个，L 只取 6 / 9 / 10（152 / 2552 / 576），
   所以 9 个点以内自动合规；6 维子空间 896,260 个，L 只取 9–12（9,714 / 7,104 / 328,434 / 551,008），从不取 13，
   所以 7 个点以内自动合规，8 个点则只有 38.5% 的 6 维子空间放得下。跨超平面的子空间仍是通用类型。
6. **搜索都没到零**：稀疏族（矩阵单位 + 二元和）219–533 处；「12–16 个点放进 H₀、其余在外」的规范化族 685–1371 处；
   按「相关关系稀疏度」做局部搜索，罚项从 996 只降到 900–936 就卡死（每换进一个随机点就带来约 200 个新的 8 点相关关系，
   没有指向「任意 7 点无关」的梯度）；类型无关的放宽版（上限取 3, 4, 5, 5, 6, 7, 8, 12）退火 686 → 331–350 后冻住。

**诚实边界**：

- 证书界是下界，不是受限制张量的真实秩；「零违规」只针对按证书界写出的约束。
- 没找到 ≠ 不存在。F₂ 上同类枚举可行是因为空间只有 511 个点；F₃ 有 9,841 个点。
- 查表件依赖上游 `OrbitMap`；本节没有新增对 `OrbitMap` 本身的验证（它的证据是 README §6 的对拍与上游自测）。

**走过的弯路（如实记）**：

- 首版候选枚举（自顶向下取超平面 + 阈值剪枝）的完备性论证是**错的**（祖先维数更大、阈值也更大，中间节点可能被剪掉）。
  随机配置下靠鸽巢原理碰巧完备；换成可证明完备的子集法后全部数字逐项不变，Laderman 那道验证重跑仍是 645 / 0。
- 一组「对称候选」把轨道大小数错（3×3 的对称对只有 3 个，不是 6 个），配置只有 16 个点、r 也跟着设错，作废。
- 驱动首版一次性往管道写两万条查询，与查表件互等而死锁；改成分批往返。
- 测试首版有三处是测试自己写错（测试矩阵的秩、`ask` 的参数层数、奇异矩阵求逆的期望），逐个改正，被测代码未改。
- 给 `build.sh` 加目标时在同一行上两次把变量名打错，最后用程序从 HEAD 取回那一行并逐字节比对。
- **在对话里说错过一个数学事实**：把 L = 12 的平面说成「正则幂零束、非零元素秩都 ≥ 2」。依据是一次手算行列式，
  抄矩阵时错了一个元素（第三行第一列）。用程序对全部 (x, y) 重算后：det = x³ + x²y + 2xy² + y³，在 F₃ 上无零点，
  是「三个共轭特征值落在 F₂₇」的正则束；「非零元素全部可逆」这半句是对的。随后又把这类平面的占比错算成 5%
  （双计数时分子用直线数、分母用向量数），大样本一量是 10%，改正后两种数法都是 10.02%。
  教训与 §二十二同源：手算的数值结论进对话或文档之前先过一遍程序。

**对下一步的含义**：

- 决定：**现在不形式化幂等恒等式**。它的前提（容量逼出 Δ = 0）在 F₃ 上没有任何证据；
  探针显示容量约束强而带类型，「是否可行」本身是未解的组合问题。三种情形没有区分开：
  (A) 容量约束对 r = 19 不可行（容量本身就给出 ≥ 20，幂等用不上）；(B) 可行但全部落在 Δ = 0（幂等是下一步的工具）；
  (C) 存在可行且 Δ ≥ 1 的配置（幂等的刚性形式对它用不上）。随机配置违规上千、各种搜索都到不了零，
  这个现象对 (A) 和 (C) 都相容，不构成倾向任何一方的证据。
- [未验证·路线推测] 两条可能的下一步，都要新想法：(a) 在规范化族里（大部分点在秩 1 法向量超平面内，
  全部结构约化到 8 维坐标）做**精确**搜索（约束规划 / SAT），而不是随机撒点或盲退火；
  (b) 证明不存在「满足容量约束且 Δ ≥ 1」的配置。
  核对动作：先对「12 个点在 H₀ 内 + 7 个点在外」的 8 维版本做一次小规模精确求解（哪怕只解 dim ≤ 6 的约束）。
- 「只盯 7 维 + 8 点 + L = 12 这一类做局部分析」不够：它只占随机配置违规的 38%，而且它的类型只由那 8 个点决定，
  没有「被其余点破坏」这回事；难点在几百个这类子空间能否同时取好类型，以及超平面那一类（第 3 条）同时满足。

**它不改进什么**：没有新的下界，没有新的内核定理。

## 二十四、矩阵乘法指数线 M25 / M26 / M27——容量引理、秩剖面的算术、秩预算（2026-11-28 登记）

**起因**：用户「把现在的研究成果形式化，前面规划的形式化任务重新规划下」。§二十三的探针给出了三条不依赖机器证书的
代数事实，本节把它们写进内核；任务重排在立项书「形式化任务重排」一节。

**文件**（三件，全部 exit=0，0 postulate / 0 REWRITE 规则 / 0 洞；都在 `src/Sovereign/Algebra/LinearAlgebra/`）：

- `TensorRankCapacityGF3.agda`（M25，221 行）——**容量引理**。设 T 有 r 项分解（M22 的 `RankLE`），P 是项上的可判定谓词。
  `yesCnt`（成立个数）、`rank-cons` / `rank-tail` / `head-tail`（首项处的拆分与拼装）、`suc∸`；
  ★ `rank-drops`：P-项的首因子恒零 ⟹ T 有 r ∸ #{P-项} 项分解（对 r 归纳：首项属于 P 就用 M23 的 `rank-drop` 丢掉，
  否则对余项归纳再把首项拼回）；★ `capacity`：沿 ι : X' → X 拉回（M22 `rank-pull`）后丢掉在 X' 上恒零的 P-项；
  `LowerBound`（T 的任何分解都至少 L 项）；★ `capacity-bound`：N + L ≤ r；`inSpan` / `vanish-inSpan` /
  ★ `capacity-span`（W = span g、ι 的像与 g 逐点正交的版本）。
- `TensorRankProfileGF3.agda`（M26，173 行）——**秩剖面的算术**。`profile-Δ`（项数与秩和 ⟹ n₂ + 2·n₃ ≡ d）、
  `profile-param`（n₁ + d ≡ r + n₃）、`profile-2n₃≤` / `profile-n₃≤` / `halve`（n₃ ≤ d / 2）、`k≤suc-cases` /
  `≤4-cases` / `≤2-cases`；★★ `profiles-19`：r = 19、Σ 秩 = 27 的秩剖面恰是 (11,8,0) (12,6,1) (13,4,2) (14,2,3) (15,0,4)；
  `profiles-23`：r = 23 时恰是 (19,4,0) (20,2,1) (21,0,2)；`strassen-Σrank`（(6,1,0) 的 Σ 秩 = 2³）、
  `laderman-not-Δ0`（(17,4,2) 的 Σ 秩不是 27）。
- `TensorRankBudgetGF3.agda`（M27，372 行）——**秩预算**。`Pieces`：首因子由 N 个秩一片块拼成（片块有左向量 ℓ、右向量 rv、
  所属的项 own；`assemble`：a t (i,j) ≡ Σ_u [own u = t] ⊗ ℓ u i ⊗ rv u j）。
  ★★ `rank-budget : Pieces n N r (ra ρ) → n * n * n ≤ N`。证明：分割展平
  P[(i,a,b),(i'',i',k')] = Σ_t a_t(i,i'')·b_t(a,b)·c_t(i',k') 由 `mm` 的结构是 [i = i'][i'' = a][b = k']；
  `P-factor`：P = X·Yᵀ（X = ℓ u i ⊗ b_{own u}(a,b)，Y = rv u i'' ⊗ c_{own u}(i',k')，逐片块用 `pick` 挑出所属的项）；
  `P-collapse` / `rows-indep`：P 的行线性无关（三层 `collapseʳ`）；`row-expand`：行落在 Y 的 N 列张成的空间里
  （`scaleʳ₃` + 三次 `sumFin-swap-plain`）；`φ-injective`：Fin (3^(n³)) → Fin (3^N) 单射 ⟹ n³ ≤ N。
  计数论证的形状与 M23 `SpanGen.bound` 相同。

**验证**：

| 项 | 结果 |
|---|---|
| 三件内核检查 | exit=0（`~/.local/bin/agda -i src …`）；postulate / REWRITE / 洞 = 0 |
| `engineering/kernel_checks/CheckCapacity.agda`（34 条） | exit=0。端到端哨兵：Laderman 的 23 项在位置 (0,0) 有 **18** 项的首因子取零（个数由内核归约数出），`capacity` 给出切片的 **5** 项分解（M22 的 `sentinel-pull` 给的是 23 项）；负对照：1 不是零张量的下界、并非全部 23 项都在该位置取零、个数写成 17 即矛盾 |
| `engineering/kernel_checks/CheckBudgetProfile.agda`（56 条） | exit=0。端到端哨兵：Strassen 的 7 个首因子拆成 8 个秩一片块（6 个秩一矩阵 + 单位阵拆 2 片；28 条拼装等式逐条 refl），`rank-budget` 给出 **8 ≤ 8**（取等）；负对照：3 个片块、7 个片块拼不出这 7 个首因子（否则 rank-budget 给出 8 ≤ 3 / 8 ≤ 7） |
| oracle `engineering/oracle_tensor_rank_capacity_gf3.py` | ALL_PASS：随机分解上丢项后余和 = T（200/200，负对照 122 次）；Laderman / Strassen 上的容量不等式 N + L ≤ r；6 组 (r, n) 的 Δ = 0 剖面；分割展平的 δ 结构与 P = X·Yᵀ 在 Laderman / Strassen / 标准分解上零失配，N = Σ 秩 ≥ n³（Strassen 与两个标准分解取等） |
| 测试 `engineering/tests/test_oracle_tensor_rank_capacity_gf3.py` | 8 项：全部通过且非空转、负对照（丢错项 / 改一个系数 / 输出因子转置）、Agda 件在盘且签名在、19 的五种剖面与 oracle 逐项一致 |

oracle 先行抓到了我三处手算错误：漏了 mm 的一个指标条件、参数化里 n₁ 的系数写错、标准分解的输出因子写成 E_ki。
手数的 Laderman 零点数（16）也是错的，内核数出来是 18。

**诚实边界**：

- **不改进任何下界数字**。库里 n = 3 仍是展平 r ≥ 9（`TensorRankFlattenGF3.rank-lower`）+ 工程证书 ≥ 17；
  域泛型已知的 19 在内核里只有陈述层（`bläser₃-boundary`）。
- 容量引理只给「限制后的张量有 r − N 项分解」与「N + L ≤ r」；具体的下界 L 要另行证明。
  库内 GF(3) 矩阵秩理论不完整（`GF3Rank` 头注），所以直线容量（L = 3·rank）、平面容量都还没有。
- 秩预算的结论是对「片块数」说的。「Σ_t rank(a_t) ≥ n³」还要把每个首因子的最小片块分解拼成 `Pieces`，
  这一步没有写（Laderman 的 31 片表是下一步 F-T4）。
- M26 的「矩阵秩」只是剖面的读法，内核里没有 3×3 矩阵秩的定义。
- 检查件在库外（`engineering/kernel_checks/`，不在 `src` 里），不进库门禁。
- 命名: 四个通用名（`headT` / `tailT` / `double` / `pick` / `sum₃`）改成 `firstTerm` / `restTerms` / `twiceLaw` / `pickOwn` / `sumIdx₃`——
  它们与别的模块**同名不同型**（`PClass` / `YM_SpectralGap` / `SP2Ternary` / `DCCharacter` / `FreeAbImSubsetPlane`）,
  Agda 里不冲突, 但权威机器的重名门禁比较方式本机核实不了, 所以避开。

**新坑（本轮）**：

- `Data.Nat.Properties` 不导出 `suc≤suc`，`≤-step` 已弃用：用构造子 `s≤s` 与 `m≤n⇒m≤1+n`。
- `+-cancelʳ-≡` / `+-cancelʳ-≤` / `m∸n+n≡m` 的第一个显式参数是**被消去的加数**（m），再是 x、y。
  `*-cancelˡ-≤` 的非零证明是实例参数，写 `*-cancelˡ-≤ 2 le`。
- `≤-reflexive : _≡_ ⇒ _≤_` 方向是 `a ≡ b → a ≤ b`（我一度怀疑它反了，其实错在别处的 `trans` 方向）。
- `fromFun-toFun : fromFun d (toFun d k) ≡ k`，`toFun-fromFun : toFun d (fromFun d f) x ≡ f x`；
  `fromFun-cong` 直接给 `fromFun d f ≡ fromFun d g`，不要再套 `cong`。
- `subst P eq p`：`eq : x ≡ y`、`p : P x`、得 `P y`；动机里谁是 x 谁是 y 要对着这条写。
- where 块里**后面的定义前面用不了**（兄弟定义之间要按顺序；函数体可以用块里任何定义）。
- 左边的隐式模式不能写 `{r = r}`，按位置写 `{X} {Y} {Z} {r}`。
- `with d fzero` 之后目标里的 `yesCnt d` 能不能归约，取决于归一化后目标里是否露出 `d fzero`；
  给 `yesCnt` 配 `yesCnt-yes` / `yesCnt-no` 两条引理更稳。
- `sumFin-swap₃ m r g c`：左边是 Σ_{i ∈ Fin r} (Σ_{q ∈ Fin m} g q i) ⊗ c i（**外层 i 走 r，内层 q 走 m**）。
  由它派生的 `sumFin-swap-plain m r g : Σ_i Σ_q g q i ≡ Σ_q Σ_i g q i`。
- `n * n * n` 是左结合 `(n * n) * n`；与 `n * (n * n)` 之间要 `*-assoc`。
- 子句左边的 Fin 模式：必须是**构造子**（写已定义的名字 `t₀` 会被当成一个新变量，不归约）；
  复合模式要套括号，嵌套的 `fsuc` 要嵌套括号；`Fin 7` 的荒谬子句把 `()` 放在最里层：
  `(fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc ())))))))`。
- 字面量 `8 ≤ 3` 对覆盖检查器不是空类型（`s≤s`、`primHComp` 都算合法模式）：用 `<⇒≱`（给一个 `s≤s` 链）证。
- 括号计数：「(λ u → …」只有一个左括号。我把它数成两个，白走三四轮；`paren2.py` 是对的，
  应该早点把内联的长链拆成具名的单步等式（与 §二十二的教训同源）。

**它不改进什么**：没有新的下界，没有新的内核秩定理；三件都是把 §二十三 的探针所依赖的代数事实写进内核。

**追加（同日）：M28 `TensorRankLadermanPiecesGF3.agda`（F-T4，384 行；exit=0，0 postulate / 0 REWRITE / 0 洞）**——
Laderman 的 23 个首因子拆成 **31** 个秩一片块（A = L·Rᵀ：L 取主元列、Rᵀ 取 RREF 非零行；逐项片块数 = 各首因子的秩
1 / 2 / 3 = 17 / 4 / 2 项），即 `pieces-laderman : Pieces 3 31 23 (ra ρL)`；★ `budget-laderman : 3 * 3 * 3 ≤ 31`
由 M27 `rank-budget` 给出——秩预算第一次作用在真实的 3×3 分解上。片块表 ℓL / rvL / ownL 与拼装等式 `assembleL`
（23 × 9 = 207 条 refl + 一条荒谬子句）由 `oracle_tensor_rank_capacity_gf3.py --laderman-pieces` 生成
（标记块 `BEGIN/END laderman-pieces`），缺省运行时逐字对账（319 行）。
检查件 `engineering/kernel_checks/CheckLadermanPieces.agda`（29 条）exit=0：27 ≤ 31、27 + 4 = 31、负对照 **26 片拼不出**
（否则 rank-budget 给出 27 ≤ 26）、逐项片块数的读法（第 0 项 1 片、第 6 项 2 片、第 4 项 3 片，由内核数出）。
**诚实边界**：「31」是片块数；它等于 Σ 秩依赖「这些首因子不能用更少的片块拼成」，内核里没有证（F-T5）。
所以本件只声称「存在一种 31 片的拼法」，**不**声称 Laderman 分解的 Δ = 4。
检查件新坑：签名里的 `per (fsuc (fsuc fzero))` 要套括号；with 用的 `yes` / `no` / `_≟_` 要导入。

---

## 二十五、矩阵乘法指数线 M29——3×3 行列式与子式：秩一片 / 两片拼不出什么（`Matrix3DetGF3.agda`，2026-11-28 登记）

立项书 F-T5（3×3 矩阵的秩理论）的第一步（5a，下界一侧）。`src/Sovereign/Algebra/LinearAlgebra/Matrix3DetGF3.agda`
（190 行；exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）。

- **定义**：`Mat₃ = Fin 3 → Fin 3 → Trit`；`det₉`（九个数上的 Sarrus 展开式）、`det₃`；`minor₂ A i k j l`（行 i k、列 j l 的 2×2 子式）；`I₃ = δc`。
- **外延性**：`cong₄` / `cong₉`（点态同余，全 `refl` 时两边合一）；`det₃-ext`、`minor₂-ext`。
- **恒等式（无前提，TritSolver）**：`minor₂-rank₁`（秩一矩阵的每个 2×2 子式为零，4 个变量）、`det₃-rank₁`（6 个变量）、
  ★★ **`det₃-sum₂`**：`det₃ (λ i j → (u₀ i ⊗ v₀ j) ⊕ (u₁ i ⊗ v₁ j)) ≡ T₀`——两个秩一矩阵之和的行列式为零。
  12 个变量、按 `det₉` 展开 48 个单项式，一次 `TritSolver.solve 12` 证完（探针整文件 2 秒）。
- **推论（「拼不出」）**：★ `det₃≠0→¬sum₂`（行列式非零 ⟹ 不是两个秩一矩阵之和）、`minor₂≠0→¬rank₁`（有非零子式 ⟹ 不是秩一矩阵）；
  锐性 `I₃-¬sum₂`（单位阵不是两片之和，所以「两片」不能改进成「三片」）。
- **求解器块**：`det₃-rank₁` / `det₃-sum₂` 在标记块 `BEGIN/END det-solver` 里，由 `engineering/oracle_matrix_rank3_gf3.py --emit-solver`
  生成，缺省运行时逐字对账（39 行）。

**oracle**（`engineering/oracle_matrix_rank3_gf3.py`，全枚举，1.2 秒，ALL_PASS）：

- ① 全部 3⁹ = 19683 个矩阵上「行列式–子式层级」= RREF 秩（独立实现 `gf3_rank`），分布 (1, 338, 8112, 11232) = 闭式计数；
- ② 全部 27⁴ = 531441 组两片之和零违例，像的大小 8451 = 行列式为 0 的矩阵数。
  负对照：同一循环里再加一片 `e₃ ⊗ e₃` 后 186624 组行列式非零；抽样 9416 对奇异矩阵，有 5116 对和的行列式非零
  （所以前提得是「秩一」，不能只假设「奇异」）；
- ③ 全部 27² = 729 组 (u, v) 的 36 个有序子式零违例，像的大小 339。
  负对照：RREF 秩 2 的 8112 个、秩 3 的 11232 个都各有非零子式；
- ④ Laderman 23 个首因子的层级 = M28 的逐项片块数（17 / 4 / 2，Σ = 31）。

测试 `engineering/tests/test_oracle_matrix_rank3_gf3.py`（15 项）：M29 的 11 项含区分力（行列式少一项、子式写错号都必须被抓到），
另有 5b 预核对的 4 项（含区分力：2×2 分解写错必须被抓到）。
检查件 `engineering/kernel_checks/CheckMatrix3Det.agda`（21 条）exit=0：`diag(1,2,1)` 的行列式 = 2、`det₃-ext` / `minor₂-ext` 的非空转、
三条恒等式在具体向量上的实例、负对照（「单位阵 = e₀⊗e₀ + e₁⊗e₁」与「单位阵是秩一矩阵」都推出 ⊥）、
锐性（`diag(1,1,0)` 是两片之和、单位阵是三片之和）。

**诚实边界**：

- **不改进任何下界**。n = 3 仍是展平 9 + 证书 17。
- 没有定义「秩」。只证了下界一侧（两片 / 一片拼不出什么）；上界一侧（每个矩阵都能用 rank 片拼成，闭式分解）与
  「Σ 秩 ≤ 片数」的聚合（把 M27 的 N 换成 Σ 秩）都还没有。所以「Laderman 分解的 Δ = 4」与
  「真实分解的 Σ 秩 = 27 ⟹ 剖面是五种之一」目前仍只是 oracle 事实（④ + M26）。
- 3×3 专用的 Sarrus 形式；「交错 / 多线性」没有单独形式化（恒等式是整条交给求解器的）。
- 检查件在库外（`engineering/kernel_checks/`），不进库门禁。

**新坑（本轮）**：

- **Trit 的 `⊕` `⊗` 没有 fixity 声明：三项以上的链 `a ⊕ b ⊕ c` 解析失败**（`NoParseForApplication`）。必须逐层加括号
  `((a ⊕ b) ⊕ c)`。库内写法一直如此，所以以前没撞上；写行列式这种六项表达式时才暴露。
- TritSolver 的调用：目标与求解器表达式必须定义等价，所以定义里的括号分组要与表达式**逐层相同**
  （`((a ⊗ e) ⊗ i)` 的三个项自己也是乘积，各自要带括号）。第一版把项当成了裸变量，`UnequalTerms` 报出来了。
- 括号内部可以自由换行（`(λ x₁ … x₁₂ →` 之后每项一行），不受 layout 约束。
- 长表达式不要手抄：生成器放进 oracle、带标记块、缺省对账（与 M28 同一做法）。生成本身也会错
  （丢了 `(fsuc fzero)` 的括号、实参元组拼错），所以先把生成的块放进探针编译，再写进库。
- `open(...).read()` 不关文件，在 unittest 里有 `ResourceWarning`（已提交的 M25–M28 oracle 里也有两处，这次一并改成 `with`）。
- 检查件用错了编译命令会报 `ModuleNameDoesntMatchFileName`：库外的检查件必须用 `engineering/kernel_checks/README.md` 里的命令
  （`-i src -i engineering/kernel_checks`），不能用 `ag.sh`（它的 include 路径是 `archive/scratch-2026-11/hk2/chk`）。

**5b 预核对（同日追加；`engineering/oracle_matrix_rank3_gf3.py` 戊 / 己，全枚举；Agda 侧未做）**：

- 闭式秩分解 `factor3`：秩 3 用列分解；秩 ≤ 2 取第一个非零元 (r, c) 作主元，看交叉子式 μ(p, q) = a·A(p,q) − A(p,c)·A(r,q)：
  全为零 ⟹ 秩 1，`A = col_c(A) ⊗ (a⁻¹·row_r(A))`；否则秩 2，令 k_p = A(p,c)·a⁻¹，消元块 B′(p,q) = A(p,q) − k_p·A(r,q)（p ≠ r, q ≠ c）
  行列式为 0，`A = (e_r + k) ⊗ row_r(A) + u ⊗ v`。19683 个矩阵上片数 = RREF 秩、逐项重建零失配；交叉子式判据 ⟺ 秩 ≥ 2；
  秩 2 的 8112 个矩阵的消元块行列式全为 0。
- 行列式恒等式 `μ(S₀T₀)·μ(S₁T₁) − μ(S₀T₁)·μ(S₁T₀) = (−1)^{r+c}·a·det A`：177147 个 (矩阵, 位置) 零失配；
  **去掉符号 (−1)^{r+c} 就不成立**（奇合位置失配 31104 个）。我手推 (0,0) 位置时漏了符号，是全枚举抓到的——
  这正是「手算的数值结论先过程序」的又一次实例。前提 a·det A ≠ 0 的 (矩阵, 位置) 有 69984 个（非空转）。

**追加（同日）：M30（第一块）`Matrix3SumOfGF3.agda`（164 行；exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）**——
「k 个秩一矩阵之和」的记录与拼接引理，是 F-T5c（聚合）的机制核对：

- 记录 `SumOf k A`（字段 `ℓ` / `rv` / `isSum`）；构造 `sumOf-0`（零片）、`sumOf-suc`（多加一片）、`sumOf-pad`（补一片零）、
  `sumOf-cong`（点态相等可互换）；去头 `tailM` / `sumOf-tail` / `sumOf-head-tail`。
- ★ **`sumOf-++`**：`SumOf k A → SumOf m B → SumOf (k + m) (λ i j → A i j ⊕ B i j)`（对 m 归纳，每步把 B 的第一片接上去）。
  配上 5b 的 upper / lower 两个字段，它就是秩的次可加性。
- M29 的推论换成 SumOf 的形状：`det-sumOf2`、★ `det-sumOf≤2`（k ≤ 2 ⟹ `det₃ A ≡ T₀`）、`≤1-cases`、
  `minor-sumOf≤1`（k ≤ 1 ⟹ 全部二阶子式为零）。
- 检查件 `engineering/kernel_checks/CheckMatrix3SumOf.agda`（18 条）exit=0：零片 → 三次 `sumOf-suc` → `sumOf-cong` 把单位阵拼成三片；
  `sumOf-++` 把三片与三片拼成六片；「一片 ⊕ 一片」经 `sumOf-++` 得到两片，`det-sumOf≤2` 正好用得上；
  负对照：单位阵不是至多两片、不是至多一片。测试并入 `test_oracle_matrix_rank3_gf3.py`（共 16 项）。

立项书里 5c 的路线原先标着「先写 SumOf 的拼接引理，写不出来这条机制就不成立」—— 现在写出来了，那条标注撤掉。
**诚实边界**：没有定义「秩」，没有「Σ 秩 ≤ N」，不改进任何下界。

新坑（这一块）：`isSum s i j` 读作「A ≡ Σ」，接 `cong (λ z → A ⊕ z)` 时多数地方要 `sym`。我把 `trans (h i j) (isSum s i j)` 的方向写反，
却先去怀疑「记录字面量里后面字段的期望类型不代入前面字段的值」——那是误诊；报错信息指的就是那一项的类型，先对着它看。
另：`⊕-comm _ _` 的两个空位推不出来（两个元变量互相卡住），要显式给；`suc (suc k) ≤ 1` 的荒谬子句是 `(s≤s ())`，只套一层。

**追加（同日）：M30（第二块）`Matrix3CrossGF3.agda`（205 行；exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）**——
交叉子式与九个位置的行列式恒等式（F-T5b 的第一小步）：

- `xminor A r c p q`（以 (r, c) 为主元：`A(r,c)·A(p,q) − A(p,c)·A(r,q)`）；`o₀` / `o₁`（{0,1,2} 去掉 r 之后剩下的两个指标，升序）。
- ★ **`cross-det-r-c`**（九条）：`xminor(S₀,T₀)·xminor(S₁,T₁) − xminor(S₀,T₁)·xminor(S₁,T₀) = (−1)^{r+c}·a·det A`（a = A(r,c)）——
  无前提的九元多项式恒等式，每个位置一次 `TritSolver.solve 9`。标记块由 `oracle_matrix_rank3_gf3.py --emit-cross` 生成，缺省运行逐字对账（110 行）。
- ★★ **`cross-det-0`**：`det₃ A ≡ T₀` ⟹ 以任意 (r, c) 为主元的 2×2 交叉子式块的行列式为零（九个子句：偶合位置右边是 `a ⊗ det₃ A`，奇合位置带负号）。
- 检查件 `engineering/kernel_checks/CheckMatrix3Cross.agda`（9 条）exit=0：奇异矩阵在九个位置上都给 `T₀`；可逆矩阵在偶合位置给 `T₁`；
  **符号的内核对照**：可逆矩阵在奇合位置 (0,1) 的右边是 `T₂`，声称不带负号（`T₁`）会推出 ⊥。测试并入 `test_oracle_matrix_rank3_gf3.py`（共 17 项）。

**诚实边界**：没有定义「秩」，没有给出任何矩阵的分解，不改进任何下界。5b 余下：2×2 奇异矩阵的秩一分解、消元块 `B′ = a⁻¹·xminor` 的装配、搜索与 `RankF`。

**追加（同日）：M31 `Matrix3Factor2GF3.agda`（152 行；exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）**——两个闭式分解（F-T5b ②）：

- 带逆元的小引理：`⊗-inv-cancel`（a·(x·a⁻¹) = x）、`⊗-invʳ`（a·a⁻¹ = 1）；`⊖-zero→≡`（X − Y = 0 ⟹ X = Y）、`neg-zero→zero`。
- ★ **`factor₂`**：2×2 奇异矩阵 [[x, y], [z, w]] 是秩一的——x ≠ 0 时取 (x, z) ⊗ (1, y·x⁻¹)；x = 0 时 y·z = 0，第一列全零取 (y, w) ⊗ (0, 1)，第一行全零取 (0, 1) ⊗ (z, w)。
- ★ **`factor₁`**：A(r,c) ≠ 0 且以 (r,c) 为主元的交叉子式全零 ⟹ `SumOf 1 A`（A = col_c(A) ⊗ (a⁻¹·row_r(A))）。
- 同日给 `Matrix3CrossGF3.agda` 补两条读法：`xminor-minor`（交叉子式就是二阶子式 `minor₂ A r p c q`）、`xminor-rank₁`（秩一矩阵的交叉子式全为零；由 M29 的 `minor₂-rank₁`）。
- 检查件 `engineering/kernel_checks/CheckMatrix3Factor2.agda`（17 条）exit=0：`factor₂` 三种情形各一个具体矩阵、读出的 (u₀, u₁, v₀, v₁) 由内核计算；`factor₁` 在 u ⊗ v 上的左右向量恰是 u、v；补零片后 `det-sumOf≤2` 用得上；负对照：单位阵不满足 `factor₁` 的前提。测试并入 `test_oracle_matrix_rank3_gf3.py`（共 18 项）。

**诚实边界**：没有定义「秩」，不改进任何下界。5b 余下：`factor₂₃`（主元非零 + det A = 0 ⟹ `SumOf 2 A`：消元块 B′ = a⁻¹·xminor，用 `cross-det-0`）、搜索（`find₁` / `find₂`）与秩记录 `RankF`。

新坑（这一块）：`TritSolver.solve n` 的 n 必须等于 λ 的绑定符个数（少写一个时报的类型看不出是这个原因）；`x ≟ T₀` 的 `yes refl` 分支里 x 已被替换，别的假设的类型随之归约；构造子的名字没导入时（`T₂`）它会被当成模式变量，警告名是 `PatternShadowsConstructor`——名字叫「遮蔽」，其实是没导入；`_,_` 是右结合，`(a , b , c , d)` 就是 `(a , (b , (c , d)))`，写成 `((a , b) , (c , d))` 类型对不上。

**追加（同日）：M32 `Matrix3Factor23GF3.agda`（248 行；exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）**——主元非零且 det A = 0 ⟹ 至多两片（F-T5b ③）：

- ★ **`factor₂₃`**：`A(r,c) ≠ 0`、`det₃ A ≡ T₀` ⟹ `SumOf 2 A`。构造：k i = (1 − δ(r,i))·A(i,c)·a⁻¹，消元块 `blk(p,q) = A(p,q) − k_p·A(r,q)`；
  `blk-inv`（p ≠ r 时 blk = a⁻¹·交叉子式）、`det-blk`（2×2 块行列式为零：四项换成 a⁻¹·交叉子式后就是 ★★ `cross-det-0` 乘 (a⁻¹)²）、
  `factor₂` 给出 2×2 块的秩一分解、嵌回 3×3（`emb-blk`），最后按 i ≟ r、j ≟ c 三个情形逐项核对（`case-r` / `case-r-c` / `case-ij`）。
- 辅助：`dec⊎`（Dec → ⊎）、`δ-pick`（δ 挑选）、`o₀≢` / `o₁≢` / `o₀≢o₁`、`≢→o`（不在 {r} 里的指标是 `o₀ r` 或 `o₁ r`）。
- 检查件 `engineering/kernel_checks/CheckMatrix3Factor23.agda`（19 条）exit=0：秩 2 的矩阵 R2 在主元 (0,0) 上两片由内核算出——
  (1,0,1) ⊗ (1,0,0) 与 (0,1,1) ⊗ (0,1,0)，合起来逐项等于 R2（我第一版把第一片的左向量写成 e₀，是检查件抓到的：它是 e₀ + k）；
  主元在 (0,1) 的秩一例子；负对照：单位阵只差 det = 0 这一个前提。测试并入 `test_oracle_matrix_rank3_gf3.py`（共 19 项）。

**诚实边界**：没有定义「秩」，不改进任何下界；`factor₂₃` 不分辨秩 1 与秩 2。5b 余下：搜索（找主元、分辨秩 1 与 2）与秩记录 `RankF`。

**新坑（这一块，四条都实测过）**：

- **with 抽象跑不完**：在带一大块 where 的定义里写 `emb-blk i j i≢r j≢c with ≢→o i r i≢r | ≢→o j c j≢c`（再 `... | inj₁ refl | inj₁ refl = …`），
  检查器 10 分钟不出结果（内存 1.5 GB）。被抽象的项的类型里含着 i、j，with 把它们换成新的元变量。改成把 ⊎ 当参数传给辅助函数 `go`、在 `go` 里匹配，
  同一个文件 2 秒编完。`isSum₂` 里的 `with i ≟ r` 顺手也换成了 `dec⊎ (i ≟ r)` + 辅助函数（没有单独验证它是否也慢）。
- **Trit 运算对中性参数的归约**（一条一个文件测的）：只有 `T₀ ⊕ x` 是定义等价；`x ⊕ T₀`、`T₀ ⊗ x`、`T₁ ⊗ x`、`x ⊗ T₀` 都不是，
  一律显式用 `⊕-identityʳ` / `⊗-zeroˡ` / `⊗-identityˡ` / `⊗-zeroʳ`。`sumFin {2} g` 展开成 `g 0 ⊕ (g 1 ⊕ T₀)`，陈述的括号要照这个写。
- **二分时「快」不等于「对」**：截断的草稿副本因为引用了被截掉的名字而早早报错退出，看起来只有 2 秒；必须确认唯一的报错就是预期的那条（缺字段）。
  另：一个探针文件里第一条错之后其余的没有报出来，我把它们当成了通过——判定「是否定义等价」要一条一个文件。
- `o₀≢ o₁≢ : ∀ r → o₀ r ≢ r` 给两个名字同一个类型（第二个错了）；类型不同就要分开写签名。

**追加（同日）：M33 `Matrix3RankGF3.agda`（185 行；exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）**——3×3 矩阵的秩，写成「计算 + 证据」的记录（F-T5b ④；**5b 至此完成**）：

- 记录 **`RankF A`**：`rk : ℕ`、`upper : SumOf rk A`（能用 rk 片拼成）、`lower : ∀ k → SumOf k A → rk ≤ k`（用更少的片拼不成）。
  这里的「秩」就是「能写成的秩一片数的最小值」；没有另立数值定义再去证引理。
- ★★ **`rankF : ∀ A → RankF A`**，三步搜索（Dec 与 ⊎ 当参数传给辅助函数，不用 with）：det ≠ 0 ⟹ rk = 3（列分解 `col-decomp₃`）；
  否则找非零元 (r, c)，找不到 ⟹ rk = 0；以 (r, c) 为主元看 9 个交叉子式，全为零 ⟹ rk = 1（`factor₁`），否则 rk = 2（`factor₂₃`）。
  下界一侧用的都是已入库的定理：`lower3`（至多两片 ⟹ det = 0）、`lower2`（至多一片 ⟹ 全部二阶子式为零，而交叉子式就是二阶子式）、`lower1`（零片 ⟹ 矩阵为零）。
- 辅助：`≮→≥`（¬(k < n) ⟹ n ≤ k，库内与 stdlib 都没有这个方向）、`≤0→≡0`、`nz?`、`≢-no`、`find₁` / `find₂`、`col-sum₃`。
- 检查件 `engineering/kernel_checks/CheckMatrix3Rank.agda` exit=0（43 条）：零矩阵 / 秩一 / 秩二 / 单位阵的秩为 0 / 1 / 2 / 3；秩一矩阵那一片的左右向量恰是原向量；
  负对照（`lower` 用起来）：秩二矩阵不是一片、单位阵不是两片也不是零片；**Laderman 23 个首因子**：第 4、14 项秩为 3，第 6、11、15、16 项秩为 2，
  其余 17 项逐项秩为 1，秩的和 = 31——全部由内核计算。测试并入 `test_oracle_matrix_rank3_gf3.py`（共 20 项）。

**诚实边界**：没有「Σ 秩 ≤ 片数」（5c）；没有证「秩 = 行空间维数」「秩在行变换下不变」这类等价刻画；不改进任何下界。
「Laderman 分解的 Δ = 4」还差最后一步：把 M28 的 31 片与 Σ 秩 = 31 用 5c 接起来。

**新坑（这一块）**：`n ≢ T₀` 的否定形式是 `¬ (x ≢ T₀)`, 用它证 `x ≡ T₀` 时传入的是「荒谬函数」`λ ()` 而不是 `refl`；
`1 ≤ 0` 的荒谬子句是 `()`（整体就是空类型），不是 `(s≤s ())`；`sumFin-δ` 的形状是 Σⱼ δ(i,j)·f(j) = f(i)（δ 的目标指标在后），右因子取 `λ k j → δc j k` 就正好对上；
数字字面量在这里被当成 ℕ 而不是 `Fin 23`（`using (Fin)` 没把 Number 实例带进来），要写 fsuc 链——
我用脚本生成链时写成了 `fsuc ((((fzero))))`（加了冗余括号的第 1 项），内核算出「第 4 项的秩 = 1」，与 oracle 的 3 不符；
对着 Agda 表与 oracle 的矩阵逐项核对后确认是生成脚本的错（两边矩阵相同、行列式都非零）。**数值结论先核对输入再怀疑内核**。
通用名 `col-decomp` / `col-sum` 与别处同名不同型（查重报出），加了下标 ₃。

**追加（同日）：M34 `Matrix3SigmaRankGF3.agda`（220 行；exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）**——聚合（F-T5c 主体）：

- ℕ 值的和 `Σℕ` 与三条引理：`Σℕ-mono`（逐项 ≤ ⟹ 和 ≤）、`Σℕ-cong`、★ `Σℕ-point`（只给一项加 1, 和恰加 1）；`δN`（按结构递归的「是不是 t₀」）。
- `rk-cong`（点态相等 ⟹ 秩相同）、`rk-sub`（`rk (X ⊕ u ⊗ v) ≤ rk X + 1`；由 `RankF` 的 upper / lower 直接得到，不用行列式）。
- ★★ **`Σ-rank`**：`Pieces 3 N r a → Σℕ (λ t → rk (rankF (matP a t))) ≤ N`——首因子由 N 个秩一片块拼成 ⟹ 秩的和 ≤ N。
  对 N 归纳：去掉第一片（属于第 t₀ 项），其余片拼出 a′；第 t₀ 项的秩至多加一（`rk-sub`），其余项不变（`rk-cong`）；
  再用 `Σℕ-point` 与 `Σℕ-mono`。
- ★★ **`laderman-Σrk`**：Laderman 的 23 个首因子的秩之和 = 31（内核计算）；★ **`laderman-30→⊥`**：`Pieces 3 30 23 (ra ρL)` 是空类型——
  **M28 的 31 片少一片就拼不出来**。也就是「Laderman 分解的 Σ 秩 = 31 = 27 + 4」现在是内核定理。
- 检查件 `engineering/kernel_checks/CheckMatrix3SigmaRank.agda`（约 20 条）exit=0：M28 上 Σ 秩 ≤ 31 且 = 31；一个一片的小 Pieces（Σ 秩 = 1 ≤ 1）、零片的 Pieces 不存在；
  `Σℕ-point` / `rk-sub` / `rk-cong` 在具体值上的读法。测试并入 `test_oracle_matrix_rank3_gf3.py`（共 21 项）。

**诚实边界**：「对真实分解 Σ 秩 ≥ n³」还差一步（下面）。没有证秩的其它等价刻画；不改进任何下界数字。

**新坑（这一块）**：`Pieces` 的项是 `Fin r → Pos 3 → Trit`（`Pos 3 = Fin 3 × Fin 3`），与 `Mat₃ = Fin 3 → Fin 3 → Trit` **不是同一个类型**
（ curry / uncurry）, 中间要有一个显式换形 `matP a t i j = a t (i , j)`；`f a b {c}` 解析成 `((f a) b) {c}`（花括号参数归给整个应用）, 要给内层就加括号 `(g {c})`；
`+-monoˡ-≤` 的第一个显式参数是不变的那个加数（`+-monoˡ-≤ 1 le`）；`≤-antisym` 两个参数的顺序是「m ≤ n」「n ≤ m」；
`<⇒≱` 的隐式参数名是 `x` `y`；`open M using (…) renaming (a to b)` 是 `using` 之后的另一个子句, 不是 `using` 里面的；
隐式变量 `{r}` 要在左边写成模式才能在函数体里用（`Σ-rank zero {r} a pc`）。通用名 `mat` / `head-tail` 与别处同名不同型（查重报出），改名 `matP` / `pieces-head-tail`。

**追加（同日）：M35 `Matrix3PiecesOfGF3.agda`（213 行；exit=0，0 postulate / 0 REWRITE 规则 / 0 洞）**——把每一项的秩一分解拼成一个 Pieces，接上 M27（F-T5c 余下一步；**F-T5 的三小步至此全部在内核里**）：

- `fsuc-inj′`、`oneIf-fsuc`（oneIf 对 fsuc 不变）、`Pieces-cong`（项点态相等可换）、`consA`。
- ★ **`pieces-cons`**：一项的 k 片接在已有的 N 片前面——索引取 `Fin (k + N)`，用 `splitAt k` 分流，求和用库内 `sumFin-↑` 拆成低段（这一项）⊕ 高段（原有的片）。
- ★ **`piecesOf`**：`(∀ t → SumOf (k t) (matP a t)) → Pieces 3 (Σℕ k) r a`（对项数归纳）。
- ★★★ **`Σ-rank-budget`**：对 ⟨3,3,3⟩ 的任何 r 项分解 ρ，`27 ≤ Σℕ (λ t → rk (rankF (matP (ra ρ) t)))`——「真实分解的 Σ 秩 ≥ n³」。
  与 M34 合起来：★ **`Σ-between`**：片数为 N 的拼法 ⟹ `27 ≤ Σ 秩 ≤ N`；★ **`laderman-Σrk-between`**：Laderman 分解上 `27 ≤ Σ 秩 ≤ 31`。
- 检查件 `engineering/kernel_checks/CheckMatrix3PiecesOf.agda`（约 20 条）exit=0：`piecesOf` 在一项的例子上拼出的片（所属第 0 项、左右向量都是 e₀）由内核算出；
  Laderman 上 27 ≤ Σ 秩 ≤ 31 且 = 31；负对照：26 片拼不出（第二条路线）。测试并入 `test_oracle_matrix_rank3_gf3.py`（共 22 项）。

**诚实边界**：不改进任何下界数字。Σ 秩 ≥ 27 对每个首因子秩 ≤ 3 的分解只给出 r ≥ 9，与展平下界 9 相同；对 Laderman 分解得到 27 ≤ 31，是松的。
「19 项分解若 Σ 秩 = 27 则剖面是五种之一」是条件命题（M26），库里没有 Σ 秩 = 27 的分解，也没有「Σ 秩 = 27 是必要的」的论证（容量–剖面探针的主问题仍未决，见 §二十三）。

**新坑（这一块）**：四段等式链和两条拼装等式我手写括号连错五次（多一个、少一个、位置错位都会被解析成另一个结构）；
改成用脚本逐层构造证明串（每层显式代入、自检括号平衡与无占位符）后一次编过。脚本里的两次错也很典型：把「包一层」写成直接赋值（内层没代进去）、
排版函数把刚插入的缩进又压掉。其它：stdlib 的 `pred` 不能直接用来证 `fsuc u ≡ fsuc v → u ≡ v`（类型对不上），按构造子分四种情形写；
函数值的相等不能 `refl`（两边的中性项不归约），要逐点写；`oneIf-yes fzero fzero refl` 的隐式指标要显式给（`{suc r}`）；
通用名 `fsuc-inj` 与别处同名不同型（查重报出），改名 `fsuc-inj′`。

**F-T5 的现状**：5a = M29；5b = M30 第二块 + M31 + M32 + M33；5c = M30 第一块 + M34 + M35。下一步是 F-T6（直线容量）。（2026-11-28 追记：F-T6 已完成 = M36，见 §二十六。这里原先写的「`capacity-span` + 切片张量的下界 3·rank」不是正确的形式：3·rank(a₀) 是切片自身的秩，不是限制后张量的下界。）

**它不改进什么**：没有新的下界，没有新的张量秩定理；只是把「秩」放进内核并与片数、预算接上。

## 二十六、矩阵乘法指数线 M36——直线容量：限制到超平面至少 10 项（`Matrix3HyperplaneGF3.agda`，795 行，2026-11-28 登记；立项书 F-T6）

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
- 检查件 `engineering/kernel_checks/CheckMatrix3Hyperplane.agda`（exit=0）：主签名重述；切片与投影在具体输入上由内核计算；
  ★★ `line-capacity` 作用在库内真实的 Laderman 分解上——内核数出 N = 1（第 0、1 个首因子所在的直线，以及标量倍），离线 N = 0，
  于是 1 + 10 ≤ 23；HT 确有 23 项分解（`hyp-decomp ρL`），其方程在具体输入上由内核算对，假设 9 项分解则得 ⊥。
- 测试 `engineering/tests/test_oracle_matrix_hyperplane_gf3.py`（9 项：非空转、区分力、两轨对账）。全量 213 项 OK（跳过 2），291 秒。

**诚实边界**
- 不改进任何下界数字（当时 n = 3 是展平 9 + 工程证书 17；追记：全空间 ≥ 11 已由 M37 进内核，见 §二十七）。这只是第一条带具体下界的容量约束进了内核。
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
- 工具：本机 `archive/scratch-2026-11/hk2/ag.sh` 把报错截到 10 行，关键信息（「when checking that … has type …」）被切掉；`archive/scratch-2026-11/hk2/ag_full.sh` 打全。
  逐行括号深度追踪（`archive/scratch-2026-11/hk2/probe-rank3/depth_trace.py`）比眼睛数可靠：这次又抓到 3 处，外加两次替换时把外层 `trans` 弄丢。
  这些是 /tmp 下的临时件，重启后没了。

**下一步（2026-11-28 当天追记，分析做完后的更正）**：F-T7 不单独立项，强版并入 F-T8。立项书「F-T7 的前置分析」一节记了数：
初等机制（M36 §5 的鸽笼论证取最大）在证书 736 个轨道上的可达界是 全空间 11、超平面 10 / 11 / 11、余维 2 是 9 / 10 / 11，证书是 17 / 16 / 15；这里原先写的「余维 2 的最小秩事实」证了也只多给 1–2。强界靠带重数的代换（`capacity-bound` 的递归使用），一次只消一项的递归顶层只到 11 / 10 / 9–15。顺手可拿的确定数字：**全空间 R(⟨3,3,3⟩) ≥ 11**（当时库内是展平 9）→ 立项 F-T6b ✅ = M37（§二十七）。
（追记：全空间的 E 恰为 11——上界是两条初等维数论证，没有进内核 [直觉·未验证]，见立项书「F-T7 的前置分析」①；为此开的 8 个穷举分片各跑 49 分钟 CPU 没跑完，已停。
教训：启动长穷举前先估规模、先找上界论证。）
分析的教训：`e_bound.cc` 首版有 bug（系数里的 0 当成 2 倍），E 表整体作废，是写文档前核 d₂ / d₃ 时发现的；`dp_techniques.py` 首版查表方向反了，自检恒真。两处都补了有区分力的自检。
**它不改进什么**：没有新的下界数字；F-T6 的结论（N + 10 ≤ r）对库内已知的分解（Laderman）只给出 N ≤ 13。

## 二十七、矩阵乘法指数线 M37——全空间下界 11：GF(3) 上 ⟨3,3,3⟩ 的秩至少 11（`TensorRankLower11GF3.agda`，250 行，2026-11-28 登记；立项书 F-T6b）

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
- 检查件 `engineering/kernel_checks/CheckTensorRankLower11.agda`（exit=0）：主签名重述；Laderman 上 11 ≤ 23；
  **负对照**：`chk-flatten-accepts-9 : RankLE₃ 3 9 → 9 ≤ 9`（展平下界对「9 项分解」毫无异议）与 `chk-no-9 : RankLE₃ 3 9 → ⊥`、
  `chk-no-10 : RankLE₃ 3 10 → ⊥`（新界说它不存在）；`chk-11→flatten`（新界蕴含展平）。
- 数值内容就是 M36 oracle 的乙（全部 19683 个矩阵上切片的秩 = 3·rank(A)，非零 A 的切片秩 ≥ 3）。本件没有新 oracle。
- 测试 `test_oracle_matrix_hyperplane_gf3.py` 加了 1 项（共 10 项）。全量 214 项，593.089 秒，OK (skipped=2)。
- 查重：无重复签名。

**诚实边界**：
- 11 不是新的数学：这是「鸽笼 + 非零切片至少 3 项」在 n = 3 的直接推论。
  一般形式 R(⟨n,n,n⟩) ≥ n² + n − 1 [直觉·未验证：一般 n 没有进内核，库内只有 n = 3 的实例]。
- 初等机制在 3×3 上的天花板就是 11（立项书「F-T7 的前置分析」；全空间上恰为 11：上界是两条初等维数论证，没有进内核 [直觉·未验证]）；再往上要靠带重数的代换，或 Bläser 的方法（C-T3，未做）。
- 与 M36 是同一机制的两个实例：证明主体是照抄改写的（生成脚本从 M36 逐字抽取 57 行，只做 4 处替换），没有抽成公共引理。
- 对 F-T7 强版（并入 F-T8）没有帮助。

**新坑（这一块）**：
- `SL-diff` 的方向我记反了一次（它的陈述本身就是 `SL (A + 2·B) ≡ SL A + 2·SL B`）；手写尾段里一处括号错位（把 `i` 括进了函数参数里）。都是一次改对。
- 生成脚本的三处自检断言（抽取块里 `HT` 出现 4 次而不是我数的 3 次、注释里残留的 `HT`、引号）各拦下一次错。
- 检查件首稿里 `<⇒≱` 的第一个参数我胡乱拼了一个「证明」（`≤-refl , m≤m+n 1 1`），编译前自查发现并重写：
  `9 < 11` 是 `≤-step ≤-refl`（即 10 ≤ 11），`10 < 11` 是 `≤-refl`（即 11 ≤ 11）。

**它不改进什么**：相对库外没有超过任何已知的界；只是把库内下界从 9 提到 11。
**下一步**：按立项书重排后的顺序——F-T6c `sub-le`、F-T6d `SL-sum-rank`（按需）、F-T7s 试验田；都不改进内核下界数字。

## 二十八、矩阵乘法指数线 M38 / M39——一般子空间的容量不等式与切片秩（`Matrix3SubspaceGF3.agda` 453 行 / `Matrix3SliceRankGF3.agda` 478 行，2026-11-28 登记；立项书 F-T6c / F-T6d）

**结果**（0 postulate / 0 REWRITE 规则 / 0 洞；本地提交未推送）：
- **M38**：★ `sub-le`（`par B` 的每个非零取值至少需要 n+1 个秩一项 ⟹ 切片族 `(c, y, z) ↦ SL (par B c) y z` 至少 (u+1)+n 项）、
  ★★ `cap-sub`（`#{P-项} + (u+1+n) ≤ r`：P-项的首因子落在一个与 `par B` 的像正交的子空间 W 里）、`cap₃`（n = 2）、`cap₃-plane`、
  `lin-dim`（单射 `(Fin k → Trit) → (Fin m → Trit)` ⟹ k ≤ m）、`sumX-fubini`、`par-at₃`、`par-orth`、`full-le11′`。
- **M39**：★★ `SL-sum-rank : SliceSum A m → 3·rk (rankF A) ≤ m`、★★ `SL-det≥9`（可逆矩阵的切片至少 9 项）、
  ★ `rows-le`（切片分解里线性无关的行数 ≤ 项数）、★ `SL-rows`、★ `row-wit`（行无关见证的三步搜索）、
  `row₁` / `row₂` / `elim₂₀` / `elim₂₁` / `row-dep→sum₂` / `row₃`、`sumOf-ᵀ` / `rk-ᵀ` / `det-ᵀ` / `xminor-ᵀ`。
- **合起来的具体实例**（检查件 `chk-traceless-9`）：对 ⟨3,3,3⟩ 的任何 r 项分解，首因子迹为零的项数 N 满足 **N + 9 ≤ r**。
  M36 是「首因子落在一条**直线**里的项 + 10」（限制到超平面）；这里是「首因子落在一个**超平面**里的项 + 9」
  （限制到直线 span{I₃}，用到 I₃ 的秩是 3）。Laderman 分解上 N = 12，12 + 9 = 21 ≤ 23。
- **不改进内核下界数字**：全空间仍是 11（M37）。

**做法**：
- M38 的鸽笼与 M36 / M37 同构，只是「被限制的子空间」改为用单射线性映射 `par B c = Σₖ cₖ·Bₖ` 参数化：
  k 项分解里取后 k − n 项的系数 Ψ；两个系数向量的像相同 ⟹ 差分只剩前 n 项 ⟹ 差为零矩阵 ⟹（单射）系数相同 ⟹ Ψ 单射 ⟹ u+1 ≤ k − n。
  `cap-sub` 再用 M25 的 `rank-drops` 丢掉 P-项：P-项的首因子在 W 里，`par-orth` 说它在 `par B` 的像上恒零。
  `full-le11′` 是 M37 的 11 的另一个排版（B = 9 个基矩阵）。
- M39：切片的行 `(a, b)` 在 `(k′, k)` 处是 `A k′ a·[b = k]`，固定 k 是 Aᵀ；所以 Aᵀ 有 n 个线性无关的行时 SL A 有 3n 个线性无关的行
  （行 `(σₜ, b)`），`rows-le` 给 3n ≤ m；见证 `row-wit` 给出 n 且 rk ≤ n。`rows-le` 的鸽笼取「第 t 项的系数在这 k 行上的值」Φ。
- 转置四条（`sumOf-ᵀ` / `rk-ᵀ` / `det-ᵀ` / `xminor-ᵀ`）是为了把 §2 的行无关用在 Aᵀ 上。

**核对**：
- 检查件 `engineering/kernel_checks/CheckMatrix3Subspace.agda`（exit=0）：主签名重述；`full-le11′` 排除 10 项分解；
  **`cap-sub` 的具体实例** V = span{I₃}（W = 无迹超平面的八个显式生成元，正交性是八条全字面量的 `refl`）：n = 8 给 `N + 9 ≤ r`，n = 2 给 `N + 3 ≤ r`。
- 检查件 `engineering/kernel_checks/CheckMatrix3SliceRank.agda`（exit=0）：主签名重述；**非空转且取等**——E₀₀（秩 1）的切片有显式的 3 项分解
  （`sE`），`SL-sum-rank` 给 3 ≤ 3；**负对照**——E₀₀ 的 2 项切片分解 ⟹ ⊥、I₃ 的 8 项切片分解 ⟹ ⊥。
- oracle `engineering/oracle_matrix_subspace_gf3.py`（ALL_PASS，2.9 秒）：甲 行无关见证的搜索在全枚举 19683 个 A 上给 n = rk(A)，
  嵌进切片后 3n 行线性无关且 3n = rank(切片)（`SL-sum-rank` 在每个 A 上取等的数值对应）；负对照「见证取在 A 的行上」在 2600 个矩阵上失败。
  乙 转置恒等式全枚举（det 19683、xminor 1594323 组、rk 19683）零失配；可逆矩阵 11232 个。丙 无迹超平面（生成元秩 8，无迹矩阵 3⁸ 个）、Laderman N = 12。
- 测试 `test_oracle_matrix_subspace_gf3.py` 8 项（含三条区分力：搜索少一步、嵌入时行指标次序写反、转置恒等式指标不换位）。
  全量 222 项，289.565 秒，OK (skipped=2)。
- 查重：只有已知误报（TritSolver 的 open 行）与异型同名（`NonZero`、`par`、`sum₃`）。

**诚实边界**：
- 两件都不改进任何下界数字。`cap-sub` 的 n 是调用方给的：只用 M36 时是 2（`dim V + 2`），配上 M39 是 3·rk − 1。
- 「超平面两型 10 → 11、余维 2 是 9 → 10 / 11」这类按型的读法没有单独写成定理 [未验证·路线推测]；
  要做的是对具体的 V 写出 B、单射性、正交性，套 `cap-sub`。
- `row-wit` 与 M33 的 `rankF` 是两段平行的三步搜索，不共享代码；靠 `rk ≤ n` 连接（每一步带一个 `SumOf n A`）。
- M39 的行无关说的是 Aᵀ 的行。我最初把切片的行读成 A 的行，类型检查报 `A j (σₜ)` 与 `A (σₜ) j` 对不上才改。
- Laderman 上 N = 12 是算出来的（我原先凭印象猜 14）；`N + 9 = 21 ≤ 23` 余 2，不是紧的。
- 初等机制的天花板不变（立项书 F-T7 前置分析）；这两件只是把「叶子」的接口补齐。

**新坑（这一块）**：
- `TritSolver` 不知道 3 = 0：带系数 2 的消元恒等式（要化简 3·x = 0）过不了 `refl`；改成只用交换律的
  `d₀·Δ − E₁·y + E₂·b = 0`、`d₁·Δ + E₁·x − E₂·a = 0`，再用 `⊕-absorb` 把为零的项补进去。
- 求解器的目标式必须与陈述**逐字同序**（`det-ᵀ` 里我把 `(c e g)` 写成 `(g e c)`，值相同但 unify 不上）；
  `:- (X :+ Y)) :+ Z` 这种括号错位总括号数不变，分块自检抓不到，要逐块数。
- `with` 不能作用在父子句模式绑定的变量上（where 块里的 `i₀`）：拆成以 `i₀` 为模式变量的顶层函数（`row-dep-isSum`）；
  顶层函数的 `with` 子句顶格，where 里的要缩进。
- `with` 之后子句体里要写具体模式（`ℓ₂ c fzero k fzero`），原来的抽象变量不再出现在目标里。
- 未标类型的绑定子（`∀ c → …`）在 `RowsIndep` 这种类型级定义里留下未解元变量；一律写 `(c : Fin k → Trit)`。
- `combine-surjective` / `remQuot` 的隐式维数要从 `Fin (3 * n)` 里解出来时解不出（`3 * n` 先归约成 `n + (n + (n + 0))`），显式给 `{3}`。
- `sumFin-zero'` 的第一个显式参数是函数本身（`sumFin-zero' _ h`）；`⊗-zero-cancel a x` 得出的是第二个因子为零；
  `sumFin-scale₃` / `sumFin-swap₃` / `⊗-assoc` / `neg≡T₂⊗` 的方向各记反过一次。
- `<⇒≱` 的隐式参数名是 `x y`；`2 < 3` 就是 `≤-refl`。
- oracle 第一版把行 `(a, b)` 的序号写成 `3b + a`，甲立刻报 8450 个「不独立」——错在 oracle，不在定理；同一天在 Agda 里犯的是同一个「行 / 列」错。

**它不改进什么**：内核下界数字（仍是 11）；相对库外没有超过任何已知的界。
**下一步**：M40（具体子空间的实例：span{I, N, N²}，全可逆）或 F-T7s；都不改进内核下界数字。

## 二十九、矩阵乘法指数线 M40——F27 的容量：余维 3 的全可逆子空间上 N + 11 ≤ r（`Matrix3F27GF3.agda` 328 行，2026-11-28 登记）

**结果**（0 postulate / 0 REWRITE 规则 / 0 洞；本地提交未推送）：
- ★ `F27-det`：27 个 (x, y, z) 逐个算行列式，只有 (0, 0, 0) 为零 ⟹ F27 = span{I, N, N²}（N 是 x³ + 2x + 2 的友矩阵）的 26 个非零元全可逆。
  `F27-inj`（参数化单射：位置 (0,0)、(0,2)、(2,0) 上各只有一个基矩阵非零）、`F27-det-par`、`H₈`（F27 的非零元的切片没有 8 项分解）。
- `w`（W 的六个生成元）、`orth`（十八条全字面量：w 与 I、N、N² 正交）、`W-eq` / `W-eq?`（三条定义方程，可判定）、
  `W-eq→span`（三条方程 ⟹ 落在 w 的张成里；系数就是第 0、1 行六个位置上的值，第 2 行由方程定出来）。
- ★★ `F27-cap`：对 ⟨3,3,3⟩ 的任何 r 项分解，首因子落在 W 里的项数 N 满足 **N + 11 ≤ r**；`F27-cap⊥` 是取判据 P = W-eq 的读法。
- **不改进内核下界数字**（全空间仍是 11）。这是立项书「F-T7 的前置分析」里初等机制在全空间之外取到 11 的那一类
  （3 维、非零元全可逆：3 + 9 − 1），此前只是路线推测。

**做法**：M38 的 ★★ `cap-sub` 取 d = 6、u = 2、n = 8（M39 的 ★★ `SL-det≥9`）。新证的部分只有 F27 这一个子空间的数据：
- 单射：`par-pick` 把 `par B c i j` 读成三项（去掉 sumFin 的零尾）；三个位置各用一条 `tri₀ / tri₁ / tri₂`（环恒等式 x·1 + y·0 + z·0 = x）。
- 可逆：`F27-det` 是 27 条 `with` 子句，每条里 `det₃ (par-val x y z)` 直接归约成字面量；换成一般的 c 时经 `par-read` 与 `det₃-ext`。
- W：第 2 行的三个元素是 a₂₂ = −(a₀₀ + a₁₁)、a₂₀ = a₀₀ − a₀₁ − a₁₂、a₂₁ = −(a₀₂ + a₁₀ + a₁₂)。九个位置各一条子句：
  第 0、1 行只用环恒等式；第 2 行先用 `⊕-absorb` 补上一条或两条方程（乘 2 的那条），再是环恒等式。

**核对**：
- 检查件 `engineering/kernel_checks/CheckMatrix3F27.agda`（exit=0）：主签名重述；**内核在库内真实的 Laderman 23 项分解上归约出 N = 1**
  （`chk-N = refl`），`1 + 11 = 12 ≤ 23`；生成元 w₀ 满足三条方程；I₃ 不满足（第三条方程的左边是 2）。
- oracle `engineering/oracle_matrix_subspace_gf3.py` 丁（ALL_PASS）：27 个元素里非零且不可逆 0 个；六个生成元都满足三条方程、秩 6、
  与 F27 正交 18 / 18；三条方程定义的集合 729 = 3⁶ 个且全部与 F27 正交；第 2 行的三个公式在集合上全部成立；Laderman 里 N = 1（第 15 项，
  首因子 000201200）。负对照：去掉 w₀ 的一个修正项后 ⟨w₀, I⟩ = 1；少一条方程后集合是 3⁷ 个。
- 测试 `test_oracle_matrix_subspace_gf3.py` 加到 10 项。全量 224 项，316.837 秒，OK (skipped=2)。查重：只有已知误报（TritSolver 的 open 行）。

**诚实边界**：
- 「W-eq 恰是 F27^⊥」只做了数值核对（729 个矩阵全部正交），没有进内核 [直觉·未验证：缺 dot₃ 的读法引理]；
  定理只用到 `orth` 与 `W-eq→span`，不用到这个等价。
- 对 Laderman 只读出 N ≤ 12（实测 1），`N + 11 = 12 ≤ 23` 余 11，不是紧的。这个 3 维轨道的证书数值我没有核对 [未验证·路线推测]。
- 立项书原先的推测写的是「含 F27 的超平面与平面上 N + 11 ≤ r」；实际证的是 V = F27 本身（余维 3）。已回填立项书。
- 「26 个非零元全可逆」是 27 条逐个算的，不是由 x³ + 2x + 2 的不可约性推的。

**新坑（这一块）**：
- `par B c i j` 与去掉零尾的读法只**命题**相等：`x ⊕ T₀` 对变元 x 不归约，所以要经 `par-pick` 用 `sym` 接上（我第一次把方向写反）。
- 生成器里的格式化函数会把连续空格压成一个：带换行的求解器文本要先格式化再代入（占位符），否则 λ 的续行缩进被破坏。
- `c s = a (i , j)`：对的一对括号在 `(i , j)` 外面；我先写成了 `(a i , j)`。
- 测试里我先猜 Laderman 落在 W 里的是第 6 项，实测第 15 项——数值一律先算再写。

**它不改进什么**：内核下界数字（仍是 11）；相对库外没有超过任何已知的界。
**下一步**：F-T7s 试验田（测强技术的单位成本），或其他由用户定；都不改进内核下界数字。

## 三十、矩阵乘法指数线 M41——3×3 上 forced product 的试验田：证书轨道 5 上的张量至少 9 项（`TensorRankForced3GF3.agda` 418 行，2026-11-29 登记；立项书 F-T7s）

**结果**（0 postulate / 0 REWRITE 规则 / 0 洞；本地提交未推送）：
- ★★ `V₅-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ r → 9 ≤ r`。V₅ = span{E₁₂ + 2·E₂₁, E₂₂} 是工程证书（736 个轨道）里
  两条 forced product 条目中的一条（轨道 5，余维 7），T₅ 是 ⟨3,3,3⟩ 限制到 V₅ 的张量（M38 的 `TB B₅`）。
- 这是库内第一片「强叶子」：初等机制（M38 + M39）在 V₅ 上只到 4（直接套 `sub-le₃`）/ 6（E 表值），证书给 9，内核现在也是 9。
- 中间件：★ `T₅-eval`、★ `slice₅`（三个单积切片 y = (1, b)）、`slice₅′`（三个秩 2 切片）、★ `normalize₅`（三次规范化 ⟹ 余项 r ∸ 3 项）、
  ★ `S₅-eval`（余项的显式形状）、★★ `res-bound₅`（余项至少 6 项）。
- **不改进全空间的内核下界数字**（仍是 11，M37）。

**做法**（与 M24 在 2×2 上的 `K-bound` 同构，全部用 M23 的通用件）：
- 沿第二因子 y 有三个单积切片：y = (1, b) 处 T₅ c y z = c₀·2·[z = (2, b)]。每个单积切片经 ★★ `slice-normalize` 强制吃掉一项；
  第二、三次切片的第二因子减掉前面强制项的贡献，留下三个任意函数 u、v、w（未知量）。
- 余项限制到 c = 基向量、y = (2, b) 后的显式形状是 [b = k]·(c₀·[k′ = 1] + c₁·[k′ = 2]) − [k′ = 2]·c₀·E₅ u v w b k：
  一条 14 个原子的环恒等式，不分情况；未知量只通过 E₅ 进入。
- 取 (c, b) 的线性组合把 E₅ 消掉（`emb₅`），得到只在 z = (1, k)、(2, k) 处非零的组合，值是两个独立系数（`Wemb`）：
  6 维嵌入 ⇒ 6 ≤ r ∸ 3（M23 的 `SpanGen` + M38 的 `lin-dim`）。
- 框架对这一片要枚举 3⁹ 个未知量的组合；证明里未知量只是三个任意函数，一次证完。

**单位成本**（按声明实测，418 行）：轨道数据与读法 91 行；`normalize₅` 72 行（照这个轨道的三个单积切片写的）；
余下约 150 行是给定余项显式形状之后的骨架（换位、张成、算术、主定理）。

**核对**：
- 检查件 `engineering/kernel_checks/CheckTensorRankForced3.agda`（exit=0）：主签名重述；T₅ 不是零张量；**库内真实的 Laderman 23 项分解限制到 V₅ 上：9 ≤ 23**；
  **负对照**：假设 T₅ 有 8 项分解 ⟹ ⊥（`chk-no-8`），而初等机制给出的 `LowerBound T₅ 4` 对「8 项分解」毫无异议（`chk-elem-accepts-8`）。
- oracle `engineering/oracle_matrix_subspace_gf3.py` 戊（ALL_PASS，3.2 秒）：非零元的秩分布 1,1,2,2,2,2,2,2；沿 y 的 9 个切片的秩 0/1/2 各三个；
  有效未知量 E 的全部 3⁹ 种取值里 z-展平秩都不低于 6；余项的闭式与直接按定义算出的余项在 30 组随机未知量上逐点相同（0 失配）；
  镜像框架的枚举（全部 3⁹ = 19683 组，3.7 秒）最小界 9 = 证书的 claim。
  **负对照**：我最初的错误模型（以为 k ≠ b 处强制项为零）在同样的随机未知量上失配 112 处。
- 测试 `test_oracle_matrix_subspace_gf3.py` 加到 12 项。全量 226 项，305.475 秒，OK (skipped=2)。
- 查重：只有已知误报（TritSolver 的 open 行）与异型同名（`R₁`、`R₂` 在 Application/Homotopy/FreeAbQuotient）。

**诚实边界**：
- 只做了证书两条 forced product 条目的一条。另一条（轨道 20，余维 6，界 12）未做 [未验证·路线推测：框架分类同为 3 个秩 1 切片 + 3 个其余，
  我没有逐个核对切片的位置；核对动作 = 用 `wang_cert_check_fq.py` 的 `forced_classify` 打印切片指标]。
- 没有做成「对任意子空间」的引理：切片的位置、单积的形状、`normalize₅` 的三次规范化都是这个轨道的数据。
  骨架能否原样复用于下一片 [未验证·路线推测；核对动作 = 做轨道 20 时把 `ResSpan₅` 抽成以「S₅-eval 型引理」为参数的模块]。
- 9 是下界，不是 T₅ 的真实秩的断言 [直觉·未验证：没有算过 T₅ 的真实秩]。（2026-11-29 更新：已算出，真实秩恰为 9，见 §三十二。）
- 对 F-T8（证书内核化）只给了一个成本读数：forced 2 条、flatten 15 条已有原型；backtracking 339 条、degenerate 380 条的 Agda 形状还没有原型。

**新坑（这一块）**：
- **数值模型先写错了一次**：我最初以为「强制项在 k ≠ b 处为零」，据此写了一个带因子 [b = k] 的模型，还用一段手写代码「验证」了它（模型自己验自己）。
  写第三块之前重新推了一遍才发现：第一个单积切片的第二因子含 [k = 0]，强制项在 (y = (2,b), z = (2,0)) 这类位置并不为零。
  更正后的闭式多出一个因子 [k′ = 2]，反而成了不需要分情况的环恒等式。oracle 里现在有两个独立的编码互相对账，错误模型留作负对照。
- **嵌入里的符号**：消去未知量要用 β ⊕ ΣE，不是 β ⊕ −ΣE（−2ΣE ≠ ΣE）。求解器只证整系数恒等式，这一步拦下了我的算术错。
- **手数括号错了十来次**（Trit 的 ⊕ ⊗ 没有结合律与优先级，三项链必须括起来）。两道自检都在起作用：生成器里「去注释后逐块数括号」，
  以及逐行深度追踪；全部在编译前或首次编译时抓到，没有一个进了提交。
- `combine fzero b` 里 `fzero` 的类型会被推成 `Fin 1`：显式写 `combine {2} {3}`；`combine-surjective {2} {3} j` 同理，
  它返回三层嵌套 Σ（模式写 `x , k , hij`），而 `with` 抽出的 x 在子句的 where 里仍是抽象变量——要对它做模式匹配才能读系数。
- `module ResSpan₅ (u v w …)` 的参数名 `v` 与局部 `λ v →` 撞名（把函数 v 当成了 Trit）。
- (x, y, z) ↦ (x, z, y) 是「对调前两个、再轮回一次」，不是四个轮换。
- 算术引理：`suc d ≤ 6` 是 `s≤s` 套 (5 − d) 层 `≤-step` 套 `≤-refl`；`≤-step` 是一元函数，嵌套要加括号（M24 的 `arith` 用的 `s≤s` 嵌套在这里不对）。
- 求解器调用的占位符 `(SOLVE := RHS) refl args`：λ 要一直开到 RHS 之后；生成器里左右括号的约定要一次定死。

**它不改进什么**：全空间的内核下界数字（仍是 11）；相对库外没有超过任何已知的界。
**下一步**：F-T8（证书内核化）是否启动由用户定；按上面的成本读数，forced 与 flatten 两类已有原型，回溯与退化两类还没有。

## 三十一、矩阵乘法指数线 M42 / M43——forced product 的通用骨架与证书轨道 20：张量至少 12 项（`TensorRankForcedGenGF3.agda` 188 行 / `TensorRankForced3bGF3.agda` 294 行，2026-11-29 登记；立项书 F-T7s 续）

**结果**（0 postulate / 0 REWRITE 规则 / 0 洞；本地提交未推送）：
- ★★ `V₂₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ r → 12 ≤ r`。V₂₀ = span{E₁₂ + 2·E₂₀, E₂₁, E₂₂}（= 第 0 行为 0 的矩阵）
  是工程证书（736 个轨道）里两条 forced product 条目中的第二条（轨道 20，余维 6，claim 12），T₂₀ 是 ⟨3,3,3⟩ 限制到 V₂₀ 的张量（M38 的 `TB B₂₀`）。
- 初等机制（M38 + M39）在 V₂₀ 上只到 5（直接套 `sub-le₃`）/ 6（E 表值），证书给 12，内核现在也是 12。
  至此证书的 forced 两条都进了内核（轨道 5: 9，M41；轨道 20: 12，M43）。
- **不改进全空间的内核下界数字**（仍是 11，M37）。

**M42（通用骨架，188 行）**——从 M41 里抽出与轨道无关的三块，M43 建在它上面（M41 本身没动）：
- `arith₃ : ∀ d r → suc d ≤ r ∸ 3 → suc d + 3 ≤ r`（M41 的 `arith₉` 是 d = 5 的特例）。
- ★ `span-bound`：把 M23 `SpanGen` 的坐标嵌入接上 M38 `lin-dim`——切片组合的嵌入若「取值处处相同则系数相同」，维数 ≤ 项数
  （M41 的 `res-bound₅` 里约 23 行的手工拼接，变成一次调用）。
- `G¹ G² R¹ R² Res`（余项的通用定义，按切片读法 f、g、ζ 参数化）、`G¹-val`、`G²-val`、★ `module Normalize3`
  （`normalize`：三个单积切片 ⟹ 余项只有 r ∸ 3 项）。前提比 M41 的内联版宽一点：见证值是任意 t ≠ 0（轨道 5 是 2，轨道 20 是 1）。
- 检查件 ⑤：同一个 `Normalize3` 接受轨道 5 的读法（M41 的 `T₅′ y₅ f₅ g₅ slice₅ z₅`），结论与 M41 的 ★ `normalize₅` 逐字相同；
  配上 M41 自己的 `res-bound₅` 与 `arith₃ 5` 又拼出轨道 5 的 9。

**M43（轨道 20，294 行）**：
- 切片轴已经在第三位（不用 M41 那次换位）：z = (1, k) 处 T₂₀ c y = c₀ ⊗ [a = 2][b = k]（三个单积切片）；z = (2, k) 是秩 3 切片；z = (0, k) 是零切片。
- ★ `normalize₂₀` = `N₃.normalize`（14 行，取自 M42）。
- ★ `S₂₀-eval`：余项限制到 c = 基向量、z = (2, k) 后是 [b = k]·m(a, x) − [a = 2][x = 0]·E₂₀ u v w b k，
  m(a, x) = 2[a = 0][x = 0] + [a = 1][x = 1] + [a = 2][x = 2]；一条 13 个原子的环恒等式，不分情况
  （g₂₀ k (a, b) = [a = 2]·g₂₀ k (ω₂₀ b)，所以三个强制项都带 [a = 2]）。
- ★★ `res-bound₂₀`（9 ≤ r ∸ 3）。做法与轨道 5 同构，只是三行而不是两行（M41 的 6 个也不是「干净」切片：那里 x = 0 行同样带 [k′ = 2]·E，
  靠 x = 1 行上的修正项消掉）：取 (x, k) 的组合、在 x = 2 那一行加上修正项 ΣE，把未知量从 a = 2 那一行里消掉（★ `Wemb`），
  得到 9 个而不是 6 个；单靠不含未知量的切片在这里不够（x = 1、2 两行作为 z 的函数是同一个，只得 1）。
  （我先把这一处写成「轨道 5 靠干净切片、这里才需要修正项」，回看 M41 的 `row₀` / `Wemb` 后改正。）
  得到 9 个线性独立的 y-切片 [a = 0]·2α(b) + [a = 1]·β(b) + [a = 2]·γ(b)（读出 α 要用乘 2 可消去，`⊗-cancel`）。
- 主定理 `V₂₀-bound` = `arith₃ 8 r (res-bound₂₀ … (normalize₂₀ r ρ 的分量))`。

**复用读数（按声明实测行数）**：

| 部分 | M41（内联） | M43（建在 M42 上） |
|---|---|---|
| 三次规范化（余项定义 + normalize） | 101 行 | 14 行（实例化 + 转发） |
| 计数下界的最后一步（lin-dim 拼接） | 23 行 | 1 次调用（`span-bound`） |
| 算术 | 11 行（`arith₉`） | 1 次调用（`arith₃ 8`） |
| 轨道数据与读法 | 91 行 | 52 行 |
| 余项的显式形状 | 一条 14 原子恒等式 | 18 行（一条 13 原子恒等式） |
| 张成嵌入（tm / st / row / Wemb / 读数） | 约 127 行 | 120 行（三行而不是两行） |

- 通用部分（约 135 行）确实被抽走并复用了，而且被两个轨道各检验一次。**张成嵌入这一大块（约 120 行）没有复用**——
  它取决于余项的显式形状，是每个轨道自己的工作。F-T7s 当初问的「单位成本」在这里：一片 forced 叶子 ≈ 190 行实例工作 + 约 16 行接线。
- 把张成嵌入也做成通用件 [未验证·路线推测]：需要一个以「显式形状的数据」为参数的消元引理；
  核对动作 = 把 M41 与 M43 的 emb / val 写成同一张输入表，看差异是否只有表的规模。

**核对**：
- 检查件 `engineering/kernel_checks/CheckTensorRankForced3b.agda`（exit=0）：主签名重述；T₂₀ (δ₀) (0,0) (2,0) = 2（非零）；
  **库内真实的 Laderman 23 项分解限制到 V₂₀ 上：12 ≤ 23**；
  **负对照**：假设 T₂₀ 有 11 项分解 ⟹ ⊥（`chk-no-11`），而初等机制给出的 `LowerBound T₂₀ 5` 对「11 项分解」毫无异议（`chk-elem-accepts-11`）；
  ⑤ 通用件接受轨道 5 的读法（`chk-generic-normalize₅`、`chk-generic-orbit5`）。M41 的旧检查件仍 exit=0。
- oracle `engineering/oracle_matrix_subspace_gf3.py` 己（ALL_PASS，2.0 秒）：26 个非零元全部奇异（秩分布 1×8、2×18）；
  沿 z 的 9 个切片的秩 0/1/3 各三个；有效未知量 E 的全部 3⁹ 种取值里，限制在 z = (2, k) 上的余项的 y-展平秩都是 9；
  余项的闭式与直接按定义算出的余项在 40 组随机未知量上逐点相同（0 失配）；
  镜像框架的枚举（全部 3⁹ = 19683 组）最优展平秩的最小值 9，3 + 9 = 12 = 证书的 claim。
  **负对照**：E 变号失配 225 处；去掉强制项的因子 [a = 2] 失配 450 处。
- 测试 `test_oracle_matrix_subspace_gf3.py` 加到 15 项。全量 229 项，291.670 秒，OK (skipped=2)。
- 查重：`T₁≢T₀` 库里已有六份（早于查重闸门）→ 不再写，实例化处内联 `λ h → T₀≢T₁ (sym h)`；其余只有已知误报（TritSolver 的 open 行）与异型同名。

**诚实边界**：
- 12 是下界，不是 T₂₀ 的真实秩的断言 [直觉·未验证：没有算过 T₂₀ 的真实秩]。（2026-11-29 更新：已算出，真实秩恰为 12，见 §三十二。）
- 骨架只在 forced 这一类（2 条，都已做）上检验过；flatten 15 条、backtracking 339 条、degenerate 380 条能否用 [未验证·路线推测]。
- M41 仍是内联版本，没有回改成建在 M42 上；检查件 ⑤ 证明了这样做在类型上行得通，但 M41 文件里那约 135 行还在。
- 主定理不能用 `with` 写：`V₂₀-bound r ρ with normalize₂₀ r ρ` 的类型检查 25 分钟跑不完，显式投影 3 秒；
  M41 的 `with normalize₅ r ρ` 没有这个问题，**原因我没有查明** [未验证：核对动作 = 只对 `N₃.normalize r ρ` 与 `normalize₅ r ρ` 各写一个 with 探针，用 `-v` 看卡在哪一步]。

**新坑（这一块）**：
- **求解器的左右式必须与目标两侧定义等价**（`solve` 的结论类型是 `⟦lhs⟧ ≡ ⟦rhs⟧`）：结合顺序不能改、`c₀ ⊗ (x ⊕ y)` 不能分配、
  `(T₂ ⊗ T₁) ⊗ e₀` 不能写成 `T₂ ⊗ (T₁ ⊗ e₀)`。生成器里加了两道自检：每个求解器调用的左右式先当整系数多项式代随机整数对账（抓到 3 处真错）；
  Trit 层的语句与 λ 体里不许出现环层算符（抓到 4 处）。
- 多项式恒等式是在**原子**上判断的：会归约的闭项（`f₂₀ (δc fzero)` = 1，`row₂₀ (δc x) a` 在 x = 0 / 1 / 2 处的值）必须直接写成归约形，不能当原子传进去。
- `δc a 2` 与 `δc 2 a` 是不同的原子（只命题相等）：语句里 δ 的参数顺序必须与定义一致（`g₂₀` 用 `δc a 2`，`row₂₀` 用 `δc a x`）。
  `sumFin-δ` 的形式是 `Σ_j δc i j ⊗ f j`（固定指标在前）：对 k 求和而 b 固定时，形式本来就是 `δc b k`，不需要 δc-sym（我多绕了一步）。
- Trit 的 `_⊗_` 先在第二变元上分裂，`T₁ ⊗ x = x` 对卡住的 x **不归约**（检查件里的 `refl` 被拒）；`_⊕_` 没有 `x ⊕ T₀ = x`。
- 求解器只证整系数恒等式：`2·c₀ = c₀` 证不了，乘 2 可消去要走 `⊗-cancel`（因子在左：`T₂ ⊗ a ≡ T₂ ⊗ b`）。
- 主定理的 `with` 抽象跑不完（见上）。二分定位的办法：把文件截成几段分别计时（截到 `Wemb`、截到 `res-bound₂₀` 都是 3 秒，加上最后一行就 7 分钟不止）。
- 放在 /tmp 下的探针文件没有库的 `.agda-lib`，要带检查件那行 OPTIONS，否则报的是 InfectiveImport。
- Agda 的布局：求解器调用第一行括号闭合完整之后，下一行的 `refl …` 会被当成新声明——调用写在一行里。
- `Normalize3` 的切片读法把 y 当一个参数（`∀ b c y → …`）：实例要把 `slice₂₀ k c (a , b)` 写成对 y 的模式匹配，M41 的 `slice₅` 要包一层。
- 读数先算后写（又两次）：我把 T₂₀ 取 2 的位置写成 y = (2,0)（实为 (0,0)：a 是 A 的列、k′ 是 A 的行）；把「x = 1 处的干净切片」写在 a = 2 上（实为 a = 1）。都是程序读数抓到的。

**它不改进什么**：全空间的内核下界数字（仍是 11）；相对库外没有超过任何已知的界。
**下一步**：F-T8（证书内核化）是否启动由用户定；forced 两条已全部有原型，flatten 15 条有原型形状，回溯与退化两类还没有。

## 三十二、矩阵乘法指数线 M44——forced product 两片叶子的精确秩：T₂₀ 的秩恰为 12，T₅ 的秩恰为 9（`TensorRankForcedExactGF3.agda` 212 行，2026-11-29 登记；立项书 F-T7s 再续）

**起因**：用户要求算 T₂₀ 的真实秩。M43 / PROVEN §三十一把它留作「[直觉·未验证]：没有算过」。

**结果**（0 postulate / 0 REWRITE 规则 / 0 洞；本地提交未推送）：
- `dec₂₀ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ 12`（12 项分解）与 ★★ `T₂₀-min`
  （Σ r：有 r 项分解 × 任何分解至少 r 项）= 12。下界分量就是 M43 的 ★★ `V₂₀-bound`。
- `dec₅ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ 9`（9 项分解）与 ★★ `T₅-min` = 9。下界分量是 M41 的 ★★ `V₅-bound`。
- 即工程证书这两片 forced product 叶子的界（9、12）都是**紧的**。不改进全空间的内核下界（仍是 11，M37）。

**做法**：
- 结构：把 ⟨3,3,3⟩ 限制到子空间 V ⊆ Mat₃ 的张量按 Y、Z 的列切开——`TB B c (a, b) (k′, k) = [b = k]·(par B c)(k′, a)`，
  所以每一列 k 上是同一个 3×3×3 小张量 𝒯(c; u; v) = Σ_{k′,a} (par B c)(k′, a)·u(a)·v(k′)，u、v 是 Y、Z 的第 k 列。
- ★ `DiagBlock.dec`（通用件）：若每个基矩阵都是若干秩 1 块（系数·e_u·e_vᵀ）的线性组合，共 P 块，则 `TB B` 有 P·3 项分解：
  项 = (系数 ⊗ c_t) ⊗ [a = v][b = k] ⊗ [k′ = u][k = k]，指标 Fin (P·3) 经 combine 读成 (块, 列)。
  证明链全是现成件：`sumFin-combine` 拆和 → `read-a/b/c`（`remQuot-combine`）读出因子 → 一项的环恒等式 → `inner`
  （一个块内只有 j = b = k 的项活着：Σ_j C ⊗ ([b = j] ⊗ [k = j]) = C ⊗ [b = k]，用 `sumFin-δ` + `δc-sym`）→
  `sumFin-⊗ʳ` 提出 [b = k] → `core-eq` → 前提 H（par 的读法）→ `SL-eval`。
- 轨道 20：V₂₀ 的 4 个秩 1 块（系数, 行, 列, 所属基矩阵）= (1, 1, 2, 0) (2, 2, 0, 0) (1, 2, 1, 1) (1, 2, 2, 2)，即
  E₁₂ + 2·E₂₀、E₂₁、E₂₂；轨道 5：V₅ 的 3 块 = (1, 1, 2, 0) (2, 2, 1, 0) (1, 2, 2, 1)。
- 为什么是 4 / 3 块：V₂₀ 的 26 个非零元里秩 1 的只有 8 个、全在 c₀ = 0 这个平面上，所以 3 个秩 1 矩阵张不成 V₂₀
  （数值核对；论证一行：若 ℬ = span{R₁, R₂, R₃} 且 dim ℬ = 3，则至少一个 Rᵢ 不在那个 2 维平面里，而 ℬ 在平面外没有秩 1 元素）。
  V₅ 里秩 1 的只有 2 个、在同一条直线上。**注意**：「至少 4 / 3 块」只是这个构造里块数的下限，不是张量秩的下界；
  张量秩的下界仍由 M41 / M43 的 forced product 论证给出，两边相合才得到「恰为」。

**核对**：
- 检查件 `engineering/kernel_checks/CheckTensorRankForcedExact.agda`（exit=0）：主签名重述；分解的读数由内核归约给出——
  第 0 项 = c₀ ⊗ [a = 2][b = 0] ⊗ [k′ = 1][k = 0]，在 b = 1 处为零，第 1 项的第一因子是 2c₀；最小项数读出是 12 与 9；
  **「12 项分解存在」与「11 项分解不存在」并排**（`chk-dec₂₀` / `chk-no-11`），9 与 8 同理。
- oracle `engineering/oracle_matrix_subspace_gf3.py` 庚（ALL_PASS）：两个显式分解在全部点上逐点正确（T₂₀：2187 点 0 失配；T₅：729 点 0 失配），
  抽掉任何一项都拼不出（没有凑数的零项），秩 1 块按所属基矩阵加起来恰是 V 的基矩阵。
  **负对照**（测试里）：块表里行、列写反 → 失配；多塞一个零块 → 项数 15、其中 3 个可抽；去掉任何一块 → 失配。
- 对照：Laderman 的 23 项限制到 V₂₀ 后首因子不为零的还有 16 项，不如这个 12 项分解。
- 测试 `test_oracle_matrix_subspace_gf3.py` 加到 17 项。全量 231 项，286.562 秒，OK (skipped=2)。
- 查重：只有已知误报（TritSolver 的 open 行）。
- 连带更新：M41、M43 文件头里「真实秩 [直觉·未验证]」两条改为指向本件（只改注释，两个模块与三个检查件重编 exit=0）。

**诚实边界**：
- 只对这两片叶子给出了精确秩；别的子空间上 forced product 的界是否紧 [未验证·路线推测：核对动作 = 对 flatten 类的 15 条叶子各写一张秩 1 块表]。
- 「限制到 V 的张量的秩 ≥ 3·（张成 V 所需秩 1 矩阵的最少个数）」在一般情形下是否成立 [直觉·未验证]——本件只给了上界方向（`DiagBlock.dec`）；
  这两片叶子的下界方向是 forced product 论证另外给的。

**新坑（这一块）**：
- **列求和先写错**：我把块内求和写成 Σ_k [b = k]·[k = k] = 1，实为 Σ_j [b = j]·[k = j] = [b = k]（两项都要求和项等于 j）。
  生成器里的「左右式当整系数多项式对账」当场拦下（右式多出一个因子）。上一块加的这道自检第一次直接拦下证明思路里的错。
- **每一步写成带类型签名的具名引理再串**（`term-read` / `term-eq` / `block` / `core-eq`）：把求解器内联在 `trans` 里的版本只报「函数类型不匹配」，
  拆开之后一步一处。签名与函数体的括号全部由构造器生成（这一块手写括号错了四次，全在编译前拦下）。
- `sumFin` 在 Fin P 上展开是右嵌的、末尾带零尾 ⊕ T₀（`x ⊕ T₀` 不归约），环表达式要照实镜像 `(t₃ :+ conₜ T₀)`。
- 手抄秩 1 块的表时行、列写反一次：E₁₂ 的 1 在第 1 行第 2 列，行给 Z 的指标、列给 Y 的指标。数值对账抓到（216 处失配），已留作测试的负对照。
- 主链里 `block` 要部分应用 `(block c a b k′ k)`——p 由后面的 λ 绑定，不能一并填上。
- 读数先算后写（又两次）：检查件里把轨道 5 第 0 项在 c 全 1 处的读数写成 0（实为 1）；测试里把项的次序写成按列为外层（实为按块为外层），后者是全量测试抓到的，改正后重跑。

**它不改进什么**：全空间的内核下界数字（仍是 11）；相对库外没有超过任何已知的界。
**下一步**：同前——F-T8（证书内核化）是否启动由用户定；forced 两条的界现在知道是紧的。

## 三十三、矩阵乘法指数线 M45–M48——证书的 degenerate 与 backtracking 两类叶子进内核：通用形状、四片小叶子实例、深度 7 的回溯树（立项书 F-T8）

**起因**：用户要求「解决问题，backtracking 339 条和 degenerate 380 条还没有原型」。

**结果**（四个新模块都是 0 postulate / 0 REWRITE 规则 / 0 洞，自身无警告；本地提交未推送）：
- M45 `TensorRankLeafGF3.agda`（308 行，通用形状）：`ix` / `TB-ix` / `rank-ix` / `rank-coef`（基指标形式与系数形式互相搬）、
  `kill` / `kill-drop`（限制到超平面并丢掉一项）、`rows-bound` / `rows-bound-y`（独立行数 ≤ 项数）、
  ★ `bt₁`（一级回溯的可靠性）、★ `module FlattenRows`（每列 3 行独立 ⟹ 沿 y 展平秩 9）、★ `degen`（退化：限制到由系数给出的子空间）。
- M46 `TensorRankLeaves3GF3.agda`（1326 行，生成器 `gen_m46.py`）：★ `V₁₉-bound′`、`V₂₂-bound′`（轨道 19 / 22 上的张量至少 9 项，
  经 M41 的 `V₅-bound`）；★ `V₂₈-bound`、`V₆₃-bound`（轨道 28 / 63 上至少 10 项：`bt₁` + 13 个超平面各一张展平 9 证书）。
- M47 `TensorRankTreeGF3.agda`（258 行）：★ `argmax`、`data BT`、`res-eq`、★ `res`、★ `zero-sound`、★ `sound`、`nz-or-zero`、★★ `bt-sound`
  （叶子的 mask 取整条路径的任意深度回溯树的可靠性）。
- M48 `TensorRankLeaves2GF3.agda`（670 行，生成器 `gen_m48.py`）：轨道 11（2 维、7 条约束）上深度 7 的树，★★ `V₁₁-bound`（至少 10 项）。
- 五个子空间上的限制张量都是非零的（非空转：非零表值 162 / 216 / 324 / 324 / 72），三个循环展平秩只到 6 / 6 / 9 / 9 / 9，
  都低于内核的界。不改进全空间的内核下界（仍是 11，M37）。

**盘点**（oracle 辛，程序读数）：
- 条目 flatten 15 / forced 2 / degenerate 380 / backtracking 339；回溯叶子总数 18,822,872。
- degenerate 380 条**全部是继承**：目标界 = 本条界。目标按 (技术, 界)：backtracking (11) 19、(12) 85、(13) 152、(14) 74、(15) 4，
  degenerate (12) 17、(13) 19，forced (9) 2（轨道 19、22 → 轨道 5）、(12) 8（→ 轨道 20）。指向 forced 的 10 条不需要级联；
  指向 backtracking / degenerate 的 370 条要等目标先有。
- backtracking 的最大深度分布：1: 32、2: 12、3: 8、4: 13、5: 19、6: 34、7: 31、8: 32、9: 31、10: 46、11: 50、12: 27、13: 4。
  叶子 mask **恰为整条路径**的 52 条（深度 1 的 32 条 + 深度 ≥ 2 的 20 条）；其余 287 条有叶子只选路径的一部分。
- 最顶上的条目（界 17）是深度 1 的树：9841 片叶子，每片指向一条界 16 的 backtracking 条目（不是 flatten），所以要级联。

**语义上的三处纠正**（都先在数值上撞到、再回到核对器源码确认）：
1. **证书的「极小约束」候选不在 V 里**。轨道 11 的候选是 E₀₂、E₂₂、E₀₂ + E₂₂、E₀₂ + 2·E₂₂，与约束行的内积非零；
   `build_minimal_fq` 取的是「主元列上为零、首位为 1」的向量，它们是 V^⊥ 在全空间里的陪集代表。对 V 起作用的是它限制到 V 上的泛函
   ⟨B_k, m_i⟩；核事实例的候选用这个泛函，超平面直线才与证书叶子（`约束行 ∪ {m_i}` 的零空间）逐条相同。
   负对照：把候选的数字直接当成 V 里的坐标，四条直线全部不同（oracle 辛(4)，`wrong = 4`）。
2. **证书条目的「维数」是约束行数**，V 是零空间（维数 9 − 行数）。我此前摘要里写的「轨道 20 dim 7」之类的数不可靠；
   以本节的读数为准（轨道 19 / 22 / 28 / 63 都是 6 条约束、3 维；轨道 11 是 7 条、2 维）。
   独立核对器的 `build_mul_tensor` 是 `T[3i+j][3j+k][3k+i] = 1`，首因子的数字下标是 3·行 + 列，与内核的读法一致。
3. **回溯的语义**（README §5.3）：路径的每一项是假想分解里的一个乘积项，不是一条约束；同一条候选在路径上重复是设计
   （两项的第一因子成比例时，置零一次消掉两项）。所以不能按线性无关的约束条数去数。

**做法**：
- degenerate（M45 ★ `degen` + M46 §1、§2）：证书那一步加上的约束不排斥 V₅（数值核对），所以它的超平面恰好是 V₅；
  把 V₅ 的基写在 V 的基上（`s₁₉ = (1,2,0), (0,0,1)`；`s₂₂ = (0,2,0), (0,0,1)`），逐点读法 `eq` 由内核归约核对，
  可靠性 = 限制单调（M22 的 `rank-restrict`）+ M41 的 `V₅-bound`。证书里这一步是靠群作用的见证指到轨道 5 的，内核里不需要搬运。
- 一级回溯（M45 ★ `bt₁`）：T 非零；每个非零向量都与某条候选 ω i 成比例；每个候选超平面（基 A i 的行都与 ω i 正交）上至少 b 项
  ⟹ T 至少 1 + b 项。取一个非零项，用它的候选超平面限制并丢掉它（`kill-drop` = `rank-restrict` + `rank-drop`）。
  轨道 28 / 63：13 条候选就是 3 维 V 的 13 个类，每个超平面 2 维、6 行 (x, k′) 堆叠矩阵的秩都是 3（展平 9）；
  证书格式是「每列上 3 行独立拼成 9 行独立」（★ `module FlattenRows`，每张证书是 3×3 的 C·R = I，内核归约核对）。
- 任意深度的树（M47，只做 mask = 整条路径的情形）：节点带深度 j、当前空间的基 A（原坐标）、孩子下标的上界 b；
  每条边带一步限制矩阵 S 与正交性。★★ `sound` 的不变量：每一项的第一因子都是「某个候选在当前空间上的限制」的倍数（类 cl、倍数 μ），
  类都在上界之内。内部节点用 ★ `argmax` 取类最大的项 t：它的类 i′ 在上界之内，所以孩子存在；沿孩子的一步限制矩阵限制
  （`kill-drop`：t 的第一因子与 ω i′ 的限制成比例，新基与之正交）并丢掉 t；其余项的类与倍数照搬（换序用 `sumFin-swap-lin`）；
  得「项数 + 深度 ≥ L」。叶子：至少 hb 项且 j + hb ≥ L。
  两个细节：① 零项分解走不到叶子（★ `zero-sound`）：叶子的界 ≤ 0 而深度 < L，矛盾；这正是轨道 11 那种「同一条约束重复七次」
  能走通的原因——第一步之后同类项全为零，后面每步丢一个零项。② 第一因子恒零的项没有类：指到任意一个候选 n₁、倍数取 0，
  所以要求候选集非空（验证端同样断言）。`leaf` 带 `j < L`、`node` 带 `suc j < L`，来自验证端「内部节点深度 < L−1」。
- 轨道 11（M48）：四条候选的泛函 (2,0)、(0,1)、(2,1)、(1,1)；超平面直线 (0,1)、(1,0)、(1,1)、(2,1)；直线上的矩阵的秩 1、3、3、3。
  候选 0 的直线上张量至少 3 项（`hyp₇`：第二变元取第 2 行的三条，`rows-bound-y`），候选 1 / 2 / 3 的直线上至少 9 项（`hyp₁₋₃`：`FlattenRows`）。
  树：根上 4 个孩子；孩子 0 是内部节点，唯一的孩子还是 0，七层到叶子（`nd₁ … nd₇`，`A₁ … A₇`，每层的基由内核归约读出都是 (0, 1)）；
  叶子 7 + 3 ≥ 10，其余三个孩子是叶子，各 1 + 9 ≥ 10。与 `.btp` 轨迹重放的 (路径, mask, 目标界) 逐条相同。

**核对**：
- 四个模块各自 exit=0、自身无警告；查重只有已知误报（TritSolver 的 open 行）；`vec₃` 与 `TensorRankLadermanPiecesGF3` 的顶层签名重复，已改为 import 复用。
- 检查件 `engineering/kernel_checks/CheckTensorRankLeaf.agda`（135 行，exit=0）：四条主签名逐字重述；V₁₉ 的基与 V₅ 的坐标、`par` 的读法、ω₂₈ 的候选、
  A₂₈ 都由内核归约读出；Laderman 的 23 项限制到 V₁₉ / V₂₂ / V₂₈ / V₆₃ 上 9 / 9 / 10 / 10 ≤ 23；「8 项 ⟹ ⊥」「9 项 ⟹ ⊥」。
- 检查件 `engineering/kernel_checks/CheckTensorRankTree.agda`（164 行，exit=0；**这个文件后来已删**，M47 / M48 退役时由 `CheckTensorRankBacktrack.agda` 取代，当时的日志在 `archive/scratch-2026-11/hk2/probe-rank3/m47/CheckTensorRankTree.log`）：主签名与树的七层类型逐字重述；V₁₁ 的基、四条候选、
  `A₁` 与 `A₇`、深度 7 叶子上的张量 `TL` 由内核归约读出；Laderman 的限制上 10 ≤ 23；「9 项 ⟹ ⊥」；两类叶子的界都是必要的
  （展平 9 的直线上 8 项 ⟹ ⊥，深度 7 的直线上 2 项 ⟹ ⊥），而深度 1（4 ≤ 10）与深度 6（9 ≤ 10）都闭合不了——这就是树要走七层的原因。
- oracle `engineering/oracle_matrix_subspace_gf3.py` 辛（ALL_PASS）：上面的盘点数字、轨道 19 / 22 / 28 / 63 / 11 的实例数据、
  四条直线上的循环展平界 3 / 9 / 9 / 9（用独立核对器的 `apply_constraints_fq` + `rank_lower_bound_flatten_fq` 算）。
  **负对照**：换成 V₂₀ 的生成元，有 2 个不在轨道 19 的超平面里；一级回溯把声明提到 11 就有 13 片叶子不闭合；
  轨道 11 的候选错读（见纠正 1）；链截到深度 6 的闭合值 9 < 10。
- 测试 `test_oracle_matrix_subspace_gf3.py` 加到 23 项（Agda 文件签名与表逐字核对、oracle 的数字、负对照的区分力）。
  全量测试：237 项，333.899 秒，OK (skipped=2)。
- Laderman 的 23 项限制到这五个子空间后首因子非零的还有 20 / 20 / 23 / 23 / 22 项，都不如证书的界。

**诚实边界**：
- 只把 5 片叶子做进了内核（轨道 19 / 22 / 28 / 63 / 11），719 条 degenerate + backtracking 条目的证书没有内核化。
- M47 只覆盖 mask = 整条路径的树。**其余 287 条回溯条目的可靠性引理还没有** [未验证·路线推测：核对动作 = 写一条「按单射族同时丢弃若干指定项」的引理
  （现成的只有丢一项的 `rank-drop` / `kill-drop`），把 `sound` 的不变量改成对原分解而非限制后的分解叙述，叶子的张量按 mask 的超平面之交写]。
- 指向 backtracking / degenerate 轨道的 370 条 degenerate 条目要级联（目标先有界）；最顶上的 17 要 9841 片级联的叶子。
- 这些界都是下界，不是真实秩：T₁₁ 的真实秩 [直觉·未验证]（已知 10 ≤ 秩 ≤ 12，上界 12 = 3·rk(B₁₁ 0) + 3·rk(B₁₁ 1) = 9 + 3 由 M39 的
  `SL-sum-rank` 沿切片给出，两个矩阵的秩是数值读数）；T₁₉、T₂₂、T₂₈、T₆₃ 同样 [直觉·未验证]。
- 轨道 11 这棵树的形状（哪些孩子是叶子、深度 7）取自 `.btp` 轨迹的重放，不是从约束推出来的。

**新坑（这一块）**：
- **定义名写在模式位置是一个新变量**：`read₁ x₀ a b k′ k = refl` 里的 `x₀` 不是 M48 的 `x₀ = fzero`，内核报的是「闭项不相等」而不是「变量遮蔽」。
  模式里要写构造子 `fzero`。
- **奇迹模式在 `--cubical` 下不可靠**：`(fsuc i″) ()` 报 ShouldBeEmpty，列出的合法构造子是 `s≤s _` 与 `primHComp`。
  写成函数 `no-s≤0 : ∀ m → suc m ≤ zero → ⊥`（这一层的 `()` 可靠）与 `no-lt₁`。
- **在「函数给出的子树」上递归，终止检查不认**（`zero-sound` 的递归参数是从孩子函数里取出来的）：改成按一个精确的「剩余深度」燃料 f
  （`j + f ≡ L`）做结构递归，内部节点 `suc j < L` 保证 f ≥ 1；`leaf` 因此要带 `j < L`。`sound` 按项数递归，一次过。
- `where` 块里隐式 telescope 变量不可见（坑集 #11 再现）：`{N} {L} {d}` 要绑成模式。
- 嵌套 `with` 之后的同层子句会被归到内层 `with`：拆成 `cls₀` / `cls₁` 两个具名函数。
- `<-irrefl refl (…)`：隐式的 x 被第三个参数的左侧先统一成 `suc j`，报 `suc j < suc j` 应为空。改用 `<⇒≱` 与 `m≤n⇒m≤1+n ≤-refl`。
- `Data.Product` 没进 scope 时，对子写法 `(a , b)` 报的是「`, 不在 scope 里」。
- `_` 不能当函数的参数占位（`hyp₇ = rows-bound-y TL _ rows₇ inj₇`）：要写 `hyp₇ ρ = …`。
- `s≤s ≤-refl` 是 `suc n ≤ suc n`，不是 `9 ≤ 10`（那是 `m≤n⇒m≤1+n ≤-refl`）；stdlib 这版 `+-identityʳ n : n + zero ≡ n` 的方向别猜，看报错。
- **手填的断言值三次被程序读数否掉**：degenerate 目标的分布、轨道 22 的约束行数（6，不是 7）、反射子句的计数。
  规则不变：数字先让程序打印，再写进断言、文档和文件头。
- 生成器的括号：用「每行括号净变化 + 末尾总深度为 0」的脚本检查，手数了三次都错。

**它不改进什么**：全空间的内核下界数字（仍是 11）；相对库外没有超过任何已知的界。
**下一步**：F-T8 余下的是 287 条部分 mask 的回溯条目（需要多项同时丢弃的引理）与级联；是否继续由用户定。

## 三十四、矩阵乘法指数线 M49–M51——一般 mask 的回溯树（取代 M47）与 d = 2 的六条回溯条目进内核（立项书 F-T8a 第一步）

**起因**：用户「F-T8 启动」。按既定顺序先盘点、再规划、再走一小步；盘点与分步计划写在立项书「F-T8 执行计划」。

**盘点（程序读数）**：证书叶子总数 18,822,872 的 99.4% 在 d = 4、5 的 271 条回溯条目里（界 13、14），最重的一条 138 万片叶子、深度 12；
其余条目合计约 11.5 万片。叶子极多而不同的叶子子空间极少（d = 3 有 145 个，d ≥ 6 合计 375 个，重条目抽样每条 8–46 个）。
结论：轻条目可以逐片进内核；重条目按逐片表示不可行（M51 每片叶子约 2.8 KB），要换表示 [未验证·路线推测：核对动作 = 先测内核对 1000 片合成叶子的求值耗时再外推]。

**结果**（三个新模块都是 0 postulate / 0 REWRITE 规则 / 0 洞，自身无警告；本地提交未推送）：
- M49 `TensorRankBacktrackGF3.agda`（419 行）：★ sumFin-cut（Fin (m + n) 上的和拆成两段）；pad / pad-inject+ / pad-raise、rank-pad、
  ★ rank-pad′（补零项到任意多项）；unskip / unskip-skip / skip≢ / skip-inj、★ inj-≤（单射 Fin m → Fin n ⟹ m ≤ n）、
  ★ drops（第一因子恒零的 k 个互不相同的项同时丢弃）；BPath / path-nth、argmax-ℕ、data BT（一般 mask 的回溯树）；
  ★ module Walk（walk）；nz-or-zero、bt-refute；★★ bt-sound：与验证端的树格式一致，叶子的 mask 可以只取路径的一部分。
- M50 `TensorRankLineGF3.agda`（68 行）：★ line-bound、★ line-bound≡——Fin 1 上的张量至少 3·rk(M) 项（M39 的 SL-sum-rank 的读法），与直线的坐标无关。
- M51 `TensorRankLeavesPlaneGF3.agda`（4467 行，生成器）：d = 2 的 6 条回溯条目——轨道 8 / 11 / 13 / 14 / 16 / 17 上的张量
  至少 8 / 10 / 11 / 10 / 11 / 12 项（★★ V₈-bound … V₁₇-bound）；合计 96 片叶子、200 个内部节点，其中 72 片叶子是部分 mask。
- **退役**：M47 `TensorRankTreeGF3.agda`、M48 `TensorRankLeaves2GF3.agda` 已删除。M47 只做 mask = 整条路径的树，是 M49 的特例，
  两个 `BT` / `bt-sound` 的顶层签名相同（查重拦下），所以让 M49 取代它；`nz-or-zero` 搬进 M49，轨道 11 的树在 M51 里重做，M45 的文件头改指 M49。
- 不改进全空间的内核下界（仍是 11，M37）。

**做法（M49）**：反设分解少于 L 项。用第一因子恒零的哑项补成恰好 L−1 项（rank-pad′），给每项贴上候选类与倍数（恒零的项指到一个固定候选、倍数 0）。
走树：内部节点在「还没被挑走的项」里取类最大的（argmax-ℕ），它的类不超过节点的上界，所以孩子存在。还没挑走的项用一个单射 unp : Fin u → Fin (L−1) 枚举，
u + 深度 = L−1：内部节点深度 < L−1 保证 u ≥ 1，**不需要鸽笼原理，也不需要「每一项都被枚举到」**。走到叶子，mask 各格对应互不相同的被挑走的项，
它们的第一因子与各自那格的候选成比例，在叶子的子空间上恒零：限制（rank-restrict）之后用 ★ drops 一起丢弃，剩下 L−1−m 项，而叶子至少 hb 项、m + hb ≥ L，矛盾。
子树是从孩子函数里取出来的，终止检查器看不见它变小，按燃料递归。与 M47 相比，节点不再带每条边的限制矩阵与各层的基，叶子直接带自己子空间在根坐标下的基。
叶子的界全是直线（证书的三个直线轨道 3 / 6 / 9 = 3·rk），M50 的引理对任何直线成立，所以这 6 条**不需要群作用搬运**。

**核对**：
- 三个模块各自 exit=0、自身无警告；查重 0；删除两个旧模块后 M45、M46、M49、M50、M51 重编 exit=0。
- **内核第一次编译 M51 就抓到一个真错**：证书的 mask 从路径最早的一格数起，而 M49 的 path-nth 从最新的一格数起（0 = 最新），
  我把证书位置照抄进 M，内核在轨道 8 的第 2 片叶子上报「T₂ ≡ T₀」（orth 不成立）。改正：M 的值取 n−1−证书位置。oracle 壬把它留作负对照：
  方向读错时读出的候选与证书不同的叶子 72 片（恰好是全部部分 mask 的叶子；全选的叶子倒过来还是同一组格子）。
- 检查件 `engineering/kernel_checks/CheckTensorRankBacktrack.agda`（243 行，exit=0）：六条界的签名与引理签名逐字重述；path-nth 的方向；
  深度 7 的叶子（mask 全选）与部分掩码的叶子（轨道 14 叶子 3：路径 (1,1,1,0,0,0,0)，mask 只选后四格）的读数；
  Laderman 的 23 项限制到六个平面上 8 / 10 / 11 / 10 / 11 / 12 ≤ 23；每个平面「少一项 ⟹ ⊥」；直线界读出 3 / 6 / 9；drops / rank-pad′ / inj-≤ 在具体数据上的读数。
- oracle `engineering/oracle_matrix_subspace_gf3.py` 壬（ALL_PASS）：六棵树按验证端的 DFS 重放，叶子数、内部节点数、部分 mask 的叶子数
  = 15/16/11、4/7/0、15/40/11、7/16/3、15/40/11、40/81/36；每片叶子的直线与证书叶子相同、界 = 3·rk；负对照：方向读错 72 片、候选用原始数字（不取泛函）时 95 / 96 片的直线不同。
- 测试 `test_oracle_matrix_subspace_gf3.py`：25 项（M47 / M48 的两项换成 M49 / M50 / M51 的三项，新增 `test_bt_plane_trees`）。
  全量测试：239 项，372.356 秒，OK (skipped=2)。
- 轨道 11 在 M51 里的树与上一轮 M48 的树结论相同（都是 10 ≤ r），但短得多：不再需要 A₁ … A₇ 七层的基。

**诚实边界**：
- 只做了 6 条；d = 2 还差 3 条直线（界 3 / 6 / 9，M50 的引理直接给）与 7 个展平平面（界 6 / 9，要一条「子矩阵可逆 ⟹ 独立行数」的通用引理，形状同 M45 的 FlattenRows）。
- 把叶子子空间搬到轨道代表上的**搬运引理**还没有； d = 3 起的叶子指向平面，离不开它 [未验证·路线推测：核对动作 = 先对 M46 里已经直接证过的 13 个超平面各写一次搬运，与直接证明对照]。
- 重条目（d = 4、5）按逐片表示不可行；路线未定（见盘点）。
- 这些界都是下界，不是真实秩。树的形状取自 .btp 轨迹的重放，不是从约束推出来的。

**新坑（这一块）**：
- **mask 的方向**：证书从最早的一格数起，内核的 path-nth 从最新的一格数起；两者混用时间距最短的叶子先报错。这类「两套编号」要写进生成器的注释并在 oracle 里留负对照。
- **隐式尺寸变量要在模式里细化**：`unskip (fsuc i₀) fzero ne = fzero` 造不出 `fzero : Fin r`，要写 `unskip {suc r} …`（stdlib 的 punchOut 同款写法）；
  不细化时 unskip 卡住，下游 `unskip-skip` 的 refl 也不成立。
- **`_↑ˡ_` / `_↑ʳ_` 的参数次序不同**：`i ↑ˡ n : Fin (m + n)`（Fin 在前），`n ↑ʳ i : Fin (n + m)`（ℕ 在前）；inject+ / raise 已弃用。
- **同名顶层签名不能并存**：M49 的 `BT` / `bt-sound` 与 M47 相同，查重拦下——取而代之，而不是改名共存。
- **序的引理**：`<⇒≱ {x} {y}` 吃「x < y」与「y ≤ x」；`<⇒≤ hl : suc j ≤ L`，再套 `≤-pred` 就多剥了一层；`+-monoʳ-≤` 是右因子单调，`+-monoˡ-≤` 是左因子单调；
  `j + suc f` 在 j 是变量时不归约，要 `+-suc`。
- **Walk 模块里的 L 要与 L′ 绑定**（L := suc L′ 作为模块内的定义）：分开传时叶子的闭合等式 `L ≤ m + hb` 接不上 `suc L′ ≤ …`。
- **检查件里重述签名**：隐式参数夹在显式参数之间时，无子句的等式无法按位置绑定（WrongHidingInLHS），要写成完整子句；闭项路径的候选数 N 是元变量，要给 `BPath 4 3` 的类型。
- **生成器**：叶子项的列表要按条目重置（跨条目串了以后叶子被放错深度）；`printf '%s'` 不处理参数里的 `%%`；树的最外层 `node` 必须缩进在 `tree =` 之下。
- 手填的断言值两次被程序读数否掉（负对照合计 105 → 95；M-inj 子句计数把签名行也数了进去）。

**它不改进什么**：全空间的内核下界数字（仍是 11）；相对库外没有超过任何已知的界。
**下一步**：F-T8a 余下的 3 条直线与 7 个展平面（d = 2 收口），然后 F-T8b 的搬运引理。

## 三十五、矩阵乘法指数线 M52–M53——y-展平的子矩阵证书与 d ≤ 2 的收口：证书里 1 ≤ d ≤ 2 的 17 条全部进内核（立项书 F-T8a 完成）

**起因**：F-T8a 余下的部分——d = 1 的 3 条直线与 d = 2 的 7 个展平平面（都是 flatten 类）。

**结果**（两个新模块都是 0 postulate / 0 REWRITE 规则 / 0 洞，自身无警告；本地提交未推送）：
- M52 `TensorRankSubmatrixGF3.agda`（88 行）：★ `module SubMatrix`（bound）——沿第二变元展平，任取 b 行 (a, b) 与 b 列 (x, k′, k)，
  只要 b×b 子矩阵 G j q = [b_j = k_q]·Hm x_q k′_q a_j 有右逆 C（Σ_q G j q ⊗ C q j′ = [j′ = j]），这 b 行就线性无关，张量至少 b 项。
  M45 的 `FlattenRows` 是它「行 = Y 的全部 9 个点、列按块选取」的特例；两件并存（`FlattenRows` 的证书格式更短）。
- M53 `TensorRankPlaneFlatGF3.agda`（1363 行，生成器）：★★ `V₁-bound` / `V₂-bound` / `V₃-bound`（直线，至少 3 / 6 / 9 项，用 M50 的 `line-bound≡`）；
  ★★ `V₄-bound` / `V₆-bound`（平面，至少 6 项）、★★ `V₇-bound` / `V₉-bound` / `V₁₀-bound` / `V₁₂-bound` / `V₁₅-bound`（平面，至少 9 项，用 `SubMatrix`）。
- **汇总**：证书里 1 ≤ d ≤ 2 的 17 条——直线 3 条（M53）、平面 14 条 = flatten 7（M53）+ forced 1（M41，轨道 5）+ backtracking 6（M51）——
  的界全部是内核定理，数值与证书的 `rank_lower_bound` 逐条相同（检查件 ⑤ 把 17 条并排）。d = 0 的那一条是零空间，界 0。
- 不改进全空间的内核下界（仍是 11，M37）。

**做法**：
- 直线：张量是 x ↦ SL (M x)，M50 的引理给 3·rk(M)；三条直线的基矩阵秩是 1、2、3。把基指标形式搬到 Fin 1 上的系数形式只要一次 `rank-cong`（`sumFin-δ`）。
- 平面：先算三个循环展平秩（程序读数）：轨道 4 是 (2, 6, 3)，7 / 9 是 (2, 9, 6)，6 / 10 / 12 / 15 是 (2, 9, 9)——
  **沿 y 的展平秩都恰好等于界**，所以不需要轮换，直接用 `SubMatrix`。界 9 的五条取 Y 的全部 9 行；界 6 的两条（轨道 4、6，基矩阵都是秩 1）
  取 a ≠ 0 的 6 行 (1,0) (1,1) (1,2) (2,0) (2,1) (2,2)；列按字典序贪心取到子矩阵满秩，C 是子矩阵的逆（Gauss–Jordan），全部是闭项、由内核归约核对。
- 论证（`SubMatrix.inj`）：若 κ 给出 b 行的线性关系，在选中的列上取值得 κ·G ≡ 0；于是 T₀ ≡ Σ_q C ⊗ T₀ ≡ Σ_q C ⊗ (κ·G) ≡ … ≡ Σ_j [j′ = j] ⊗ κ j ≡ κ j′。

**核对**：
- 两个模块各自 exit=0、自身无警告；查重 0。
- 检查件 `engineering/kernel_checks/CheckTensorRankPlaneFlat.agda`（250 行，exit=0）：十条界的签名与 `SubMatrix.bound` 逐字重述；
  轨道 1 的基矩阵读出是 E₂₂、秩读出 1 与 3；轨道 4 的行、列、右逆与一条证书等式的读数；Laderman 的 23 项限制到这十个子空间上
  3 / 6 / 9 与 6 / 6 / 9 / 9 / 9 / 9 / 9 ≤ 23；每个子空间「少一项 ⟹ ⊥」；⑤ 把 1 ≤ d ≤ 2 的 17 条的界并排。
- oracle `engineering/oracle_matrix_subspace_gf3.py` 癸（ALL_PASS）：十条的基矩阵秩、三个循环展平秩；七个平面的行、列、右逆（G·C = I）。
  **负对照**：界 6 的平面若行改取字典序前 6 行，子矩阵的秩掉到 3；七个平面若列改取字典序前 b 列（全在 x = 0 里），子矩阵全部降秩（2 / 7 与 7 / 7）。
- 测试 `test_oracle_matrix_subspace_gf3.py` 加到 28 项（M52、M53 的签名与表逐字核对；`test_flat_entries`）。全量测试：242 项，323.859 秒，OK (skipped=2)。

**诚实边界**：
- 17 条的界都是针对证书里那条**规范的**子空间（约束行的零空间）。d = 3 起的叶子子空间是别的坐标表示，要用它们就得有**搬运引理**（F-T8b），还没有
  [未验证·路线推测：核对动作 = 对 d = 3 的某个平面叶子写一次搬运，与直接证明对照]。
- d = 3 的 4 条 flatten 条目（界 9）没有做（它们同样只需要 `SubMatrix`，e = 3）。
- 都是下界，不是真实秩；不改进全空间的内核下界。

**新坑（这一块）**：
- **cong 的方向要看目标的两端**：`SubMatrix.col-eq` 里目标是 Σ κ ⊗ G ≡ T₀，`read` 的左边是 TH，所以要 `sym (read …)`；
  把基指标形式搬到 Fin 1 上的系数形式时 `rank-cong` 的等式要是 `sym (sumFin-δ …)`（源是 `ix B`，目标是带 δ 的和）。
- `SL-eval` 的右端是「矩阵元 ⊗ [b = k]」，`SubMatrix` 的读法是「[b = k] ⊗ 矩阵元」，中间要一次 `⊗-comm`。
- `par B c` 的 c 是系数向量（`Fin d → Trit`），不是基指标；`Fin 1` 上写 `λ k → δc fzero k`。
- `module SubMatrix` 的第二个参数 b 是显式的，实例里不能漏。
- 测试里的常量名撞车：`AGDA_SUB` 已被 `Matrix3SubspaceGF3` 的测试占用，再加同名常量会把旧测试指向别的文件（旧测试当场报「签名缺失」）；`str.maketrans` 返回的是表，要 `str(n).translate(表)`。
- 生成器：贪心选行时把「已选行 + 候选行」拼错（`cur + [[…] for y in cur + [y]]`）；条目数据少存了逆矩阵；子矩阵不是 3×3 时 `vec₃` 不能用，C 的子句要按 (q, j′) 两层写。

**它不改进什么**：全空间的内核下界数字（仍是 11）；相对库外没有超过任何已知的界。
**下一步**：F-T8b——搬运引理（对群作用元素 g，T 限制到 gV 与限制到 V 同秩），然后 d = 3 的 84 条（38 条回溯、41 条 degenerate、4 条 flatten、1 条 forced 已有）。

## 三十六、矩阵乘法指数线 M49 增补 / M54 / M55——搬运定理与 d = 3 的回溯轻条目进内核（立项书 F-T8b 第一步，2026-11-29 登记）

**起因**：F-T8b——d = 3 起的叶子子空间是别的坐标表示，要用 d ≤ 2 的 17 条已证的界，就得靠证书见证里的群作用元素把规范平面上的分解搬过去。

**结果**（三个模块都是 0 postulate / 0 REWRITE 规则 / 0 洞，自身无警告；本地提交未推送）：
- M54 `TensorRankTransportGF3.agda`（338 行）：
  - ★ `SL-·ʳ` / `SL-·ˡ` / `SL-ᵀ`：右复合落在第二变元（SL (M·R) y z = Σ_i αR R y i ⊗ SL M i z）、左复合落在第三变元
    （SL (X·M) y z = Σ_j βT X z j ⊗ SL M y j）、转置对换两个变元（SL (Mᵀ) y z = SL M z y）；与坐标无关，证一次。
  - ★★ `transport-mat` / `transport-matᵀ`：实例只给逐项的闭项矩阵等式 B′_k = Li·C_k·Ri（无转置）或 B′_k = Li·C_kᵀ·Ri（有转置），
    内核归约核对（这同时核对了 Li、Ri 确是逆），C 上的 r 项分解就给出 TB B′ 的 r 项分解。
  - ★ `leaf-coef`（叶子的基 A 在 V 的基上读出来是 C ⟹ 叶子张量的分解给出 TB C 的分解）；
    更一般的 ★★ `transport`（任意两张 9×9 的 Trit 表 + 逐点等式）与 ★ `push₂` / `push₃`、`swap-yz`——两条定理都经它们证出。
- M49 `TensorRankBacktrackGF3.agda` 增补（419 → 496 行）：`tab₁ / tab₂ / tab₃` 与 ★ `tab₁-inj / tab₂-inj / tab₃-inj`
  （格两两不同 ⟹ mask 单射；实例的叶子不必逐片列 m² 条子句）；`emb / emb-≡`、`kids / kids-tab` 与 ★ `upto`
  （挂在下标 m 下的节点只写它的真实孩子，一个从大到小的嵌套元组）。
- M55 `TensorRankLeaves3TreeGF3.agda`（16,620 行，生成器）：d = 3 的 backtracking 38 条里 15 条的
  ★★ `V₂₃-bound` / `V₂₄-bound` / `V₂₅-bound` / `V₂₇-bound` / `V₂₉-bound` / `V₃₀-bound` / `V₃₃-bound` / `V₃₇-bound` / `V₃₈-bound` /
  `V₅₁-bound` / `V₇₁-bound` / `V₇₃-bound` / `V₇₉-bound` / `V₁₀₀-bound` / `V₁₀₁-bound`（至少 10 / 10 / 10 / 10 / 10 / 10 / 12 / 11 / 11 / 12 / 12 / 12 / 13 / 13 / 13 项，
  与证书的 `rank_lower_bound` 逐条相同）。另 2 条（轨道 28、63，深度 1）已在 M46。
- **汇总**：d = 3 的 84 条里，backtracking 17 条（M46 2 + M55 15）与 forced 1 条（M43）是内核定理；
  其余 backtracking 21 条（叶子数 133–2663）、degenerate 41 条、flatten 4 条未做。不改进全空间的内核下界（仍是 11，M37）。

**做法**：
- 读法（M36 的 `mm-δ`）：SL M (a, b) (k′, k) = [b = k]·M(k′, a) = tr(M·E_ab·E_kk′)——**第三因子的点 (k′, k) 读作 E_kk′（行 = 第二个分量）**。
  证书的见证 (q_l, q_t, s_r) 满足叶子子空间 W = {(q_lᵀ·N·s_r⁻ᵀ)^(ᵀ) : N ∈ V′}（数值上对 d = 3 的 18,068 片叶子逐片成立）。
  记 L = q_lᵀ、R = s_r⁻ᵀ，C_k = L·B′_k·R（有转置时取转置），A 是 C 在叶子所在空间 V 的基上的坐标（`eqA`），
  L̂ = q_l⁻ᵀ、R̂ = s_rᵀ（`eqB`）。无转置用 `transport-mat`，有转置用 `transport-matᵀ`（两个变元交叉，源张量 S k y z = SL (C_k) z y）。
- 直线叶子不需要搬运（M50 的 `line-bound≡` 与坐标无关）；这 15 条的 380 片叶子全是平面叶子，每条恰 13 个平面块 = V 的 13 个超平面（按叶子子空间去重，见证取第一片叶子的）。
- 轨道 5：M41 的 `B₅` = span{E₁₂ + 2E₂₁, E₂₂} 与证书规范代表的零空间基 span{2E₁₂ + E₂₁, E₂₂} 是同一个平面的两组基；
  落到规范基 `Bc₅` 之后再搬一次（`X₅ = Y₅ = diag(1, 2, 1)`，`eqBc₅`）才得到 `B₅`。其余 13 个平面目标的库基就是规范基。
- 树：节点用 `upto`（根用 `node`），mask 的格数 ≤ 3 的用 `tab₁ / tab₂ / tab₃`（380 片里 345 片：格数 1 / 2 / 3 的各 207 / 90 / 48 片），格数 4 / 5 的 35 片逐片写。

**规模实测**（这一步的主要读数；按片存数据的体量）：
- 第一版（每块存 162 条逐点 refl）：试点轨道 27 一条 2,898 行；38 条全量生成 766,425 行、68.0 MB
  （树 34.4 MB——每个内部节点写满 13 个分支；orth 子句 11.0 MB；M-inj 7.6 MB；逐点等式 7.3 MB）。没有编译，直接否定这种存法。
- 第二版（上面三条通用件）：轨道 27 一条 956 行；15 条轻条目 16,620 行、1.34 MB，编译约 20 秒。
- 最重的一类（轨道 35：2,663 片叶子、3,789 个内部节点、界 12）在 scratch 里生成并编译通过：**34,814 行、3.34 MB、84 秒、峰值内存 4.59 GB**
  （`/usr/bin/time -l`；文件没有进仓库）。其中 orth 子句 16,124 行、1.8 MB（55%）。
- 外推 [未验证·路线推测：按叶子数线性外推，核对动作 = 把其余 21 条全部生成后量字节、逐条编译计时]：其余 21 条回溯条目约 17,700 片叶子，
  约 22 MB 源码、合计约 10 分钟编译，且必须一条一个模块（内存峰值随模块大小增长）。**这个量没有单方面加进仓库，等用户定**；
  要压下去的下一处是 orth（把正交性表按块共享，预计减半 [未验证·路线推测]）。

**核对**：
- 三个模块各自 exit=0、自身无警告；查重 0（只剩 import 行的已知误报）。
- 检查件 `engineering/kernel_checks/CheckTensorRankTransport.agda`（402 行，exit=0）：三条恒等式、两条搬运定理、`leaf-coef`、M49 增补的签名逐字重述；
  15 条界与树的签名重述；Laderman 的 23 项限制到 15 个子空间上 10 / 10 / 10 / 10 / 10 / 10 / 12 / 11 / 11 / 12 / 12 / 12 / 13 / 13 / 13 ≤ 23；
  每个子空间「少一项 ⟹ ⊥」；两格的 mask 推出 2 ≤ 4。
- **内核负对照（第一版的公式）**：轨道 23 的块 4（无转置，目标轨道 7）的点 k = 0、y = (0, 0)、z = (1, 0) 上，检查件 ② 由内核归约读出
  左端 = T₀（`chk-pt-L`）、修正公式的右端 = T₀（`chk-pt-new`）、第一版公式的右端 = T₁（`chk-pt-old`），`chk-old-no` 把它们接成矛盾。
  scratch 里另有两件（`archive/scratch-2026-11/hk2/probe-rank3/ft8/NegOld.agda` 被内核拒绝，报 `T₀` 与 `T₁` 不等；`PosNew.agda` exit=0）。
- oracle `engineering/oracle_matrix_subspace_gf3.py` 子（ALL_PASS）：15 条逐条重放（叶子、节点、直线/平面、块数、有转置的块、落到轨道 5 的块），
  每块的 `eqA` / `eqB` / 修正公式的逐点等式失配合计 (0, 0, 0)；**负对照**：第一版公式在 195 个块里的 104 个上不成立（4,328 个点）。
- 测试 `test_oracle_matrix_subspace_gf3.py` 加到 32 项（M54、M55 的签名与表逐字核对；`test_d3_light_trees`；`test_oracle_catches_wrong_transport`：
  忘了交叉、用第一版的表、把 `B₅` 当成规范基，三种错读都必须被抓到）。全量测试：246 项，346.607 秒，OK (skipped=7：5 项是 `test_wang_f3ext_fastpath` 的上游副本未就绪、1 项是 F₂ 证书未克隆、1 项是需要 `WANG_FULL` 的全量核对，都是环境跳过)。

**诚实边界**：
- 见证 (q_l, q_t, s_r) 的来源是证书，内核只核对闭项矩阵等式，不搜索群元素，也不证明「W = {L·N·R}」这句话本身；
  进内核的是：给定这些矩阵，分解可以搬过去，且矩阵等式成立。
- 都是下界，不是真实秩；不改进全空间的内核下界。

**新坑（这一块）**：
- **试点要有区分力**：第一版把第三因子的点按 E_k′k 读，β 用了「左乘」的矩阵。试点轨道 27 的 13 个块见证全是 q_l = I，
  数值与内核都查不出来；全量数值核对（14,806 片平面叶子）才否掉——旧公式只在 8,185 片上成立，且全部是无转置的叶子。
  正确的读法下，有转置时两个变元是交叉的（源张量对换），β 仍是 `βT`。
- **库基 ≠ 规范基**：M41 的 `B₅` 是手选的基。内核在 `eqA` 处报 T₁ ≠ T₂ 才发现。读它的值要逐项求值
  （`probe/ProbeB5`：我还把子句里的 `(δc j (fsuc fzero))` 误读成 `(δc j fzero)`，所以后来直接让内核逐项读）。
- **查重门禁抓到重复**：M55 第一版重做了轨道 28、63，它们已在 M46。先查后写没有做到位。
- **生成器里的「旧公式」统计一度不是旧公式**（表的分支被改掉了），与 oracle 的独立实现一对就露出来（5 对 104）。两处独立实现必须都在。
- Agda：`with` 上的 λ 的覆盖检查要把 `Fin 13` 的所有情况写全（空分支也算），所以节点改成「孩子表」`kids`（右嵌套的元组，`_,_` 是右结合）；
  `fromℕ` 进不了 `Fin N`，要用 `fromℕ<` 加证据（`emb`），证据在闭项上会归约；`Pos 3` 与 `Out 3` 定义相等，所以 `swap-yz` 的结果可以直接喂给 `transport`；
  `sumFin-combine` 用在 `trans` 里会被单化成错误的拆法，要先用 `sumFin-cong` 把逐点等式接上、再 `sym`；
  `combine p q` 里 p、q 的类型是元变量（3·9 = 9·1 也行），签名里要写 `(p : Fin 3)`。

**它不改进什么**：全空间的内核下界数字（仍是 11）；相对库外没有超过任何已知的界。
**下一步**：d = 3 的 41 条 degenerate（每条约 55 行 [未验证·路线推测：核对动作 = 先做一条读出行数]）与 4 条 flatten（`SubMatrix`，e = 3）；
21 条回溯重条目是否进仓库等用户定；F-T8c（d ≥ 6 的 102 条）。

## 三十七、矩阵乘法指数线 M54 增补 / M56 / M57——d = 3 的 degenerate 与 flatten 条目进内核：d = 3 的 84 条里 63 条是内核定理（立项书 F-T8b 第二步，2026-11-29 登记）

**起因**：§三十六 余下的两类轻条目——d = 3 的 degenerate 41 条与 flatten 4 条。盘点（程序读数）：degenerate 的目标只落在轨道 5（2 条）、13（6 条）、16（13 条）、17（20 条），全在内核；
flatten 4 条（轨道 18 / 21 / 26 / 42）界都是 9，三个基矩阵都是秩 1，沿 y 的展平秩恰为 9。

**结果**（三个模块都是 0 postulate / 0 REWRITE 规则 / 0 洞，自身无警告；本地提交未推送）：
- M54 `TensorRankTransportGF3.agda` 增补（338 → 360 行）：★ `restrict-basis`——V 上的分解限制到 A 给出的子空间（基指标形式，基 C k = Σ_l A k l ⊗ B l）；
  它是 ★ `leaf-coef` 的反方向：先把第一因子换成 Σ_k c k ⊗ C k，按 B 展开再交换两个和，最后用 δ 取基向量。
- M56 `TensorRankLeaves3DegenerateGF3.agda`（2,661 行，生成器）：d = 3 的 41 条 degenerate 里 39 条的 ★★ `V-bound`
  （目标轨道 13 的 6 条至少 11 项、16 的 13 条至少 11 项、17 的 20 条至少 12 项，与证书逐条相同）；另 2 条（轨道 19、22）已在 M46。
- M57 `TensorRankLeaves3FlatGF3.agda`（898 行，生成器）：d = 3 的 4 条 flatten 条目 ★★ `V₁₈-bound` / `V₂₁-bound` / `V₂₆-bound` / `V₄₂-bound`（至少 9 项）。
- **汇总**：证书里 d = 3 的 84 条——flatten 4、forced 1、degenerate 41、backtracking 38——里 **63 条是内核定理**
  （M43 1、M46 4、M55 15、M56 39、M57 4）；余下 21 条 backtracking 重条目（叶子数 133–2663）未做，规模见 §三十六。
  测试 `test_d3_coverage` 把这句话钉住：84 条逐条查名字、模块与数值，63 在、21 不在。不改进全空间的内核下界（仍是 11，M37）。

**做法**：
- degenerate：在 V（3 维）上加一条独立的约束，剩下一个超平面 H；证书的见证 (q_l, q_t, s_r) 把 H 搬到目标轨道的规范平面。
  与 M55 的平面块完全相同的四个矩阵与两条闭项矩阵等式（`eqA`、`eqB`），只是源分解换成 `restrict-basis B A C eqA ρ`。
  39 条的见证全部无转置。
- flatten：与 M53 的平面一样用 M52 的 ★ `module SubMatrix`，e = 3：取 Y 的全部 9 行 (a, b) 与 9 列 (x, k′, k)（x 是基向量的编号），
  右逆 C 是 9×9 子矩阵的逆（Gauss–Jordan）。三个循环展平秩分别是 (3, 9, 3) / (3, 9, 6) / (3, 9, 6) / (3, 9, 9)：其余两个循环位都低于 9，
  所以这四条的 9 只有沿 y 这一个读法给得出（不需要轮换）。

**核对**：
- 三个模块各自 exit=0、自身无警告；查重 0（M54 只剩 import 行的已知误报）。
- 检查件 `engineering/kernel_checks/CheckTensorRankLeaves3Rest.agda`（528 行，exit=0）：43 条界的签名重述；第一条的 `eqB`、`restrict-basis`、
  `SubMatrix.bound` 在 e = 3 上的签名；Laderman 的 23 项限制到这 43 个子空间上 11 / 12 与 9 ≤ 23；每个子空间「少一项 ⟹ ⊥」。
  两个检查件合起来：M55 的 15 条 + 这 43 条 = d = 3 里 58 条经本两步进内核的条目。
- oracle `engineering/oracle_matrix_subspace_gf3.py` 丑（ALL_PASS）：39 条 degenerate 逐条——加的约束独立（7 条约束秩 7）、搬来的基张成 H、
  `eqA` / `eqB` 失配 0；目标 (轨道, 界) 计数 {13: 6, 16: 13, 17: 20}。4 条 flatten：循环展平秩、行、列、G·C = I。
- 测试加到 36 项（M56 / M57 的签名与表逐字核对，行、列、右逆与 oracle 的贪心选法逐字相同；`test_d3_degenerate_and_flat`：列取字典序前 9 列时降秩；`test_d3_coverage`）。全量测试：250 项，271.078 秒，OK (skipped=7，同 §三十六 的环境跳过)。

**诚实边界**：
- degenerate 的界都继承自目标轨道；都是下界，不是真实秩。
- 见证来自证书，内核只核对闭项矩阵等式。不改进全空间的内核下界。

**新坑（这一块）**：
- 又一次差点重做：d = 3 的 degenerate 41 条里轨道 19、22 就是 M46 做过的那两片——生成器第一版把 `B₁₉`、`B₂₂` 又定义了一遍（能编译，查重门禁会拒）。
  **「某类条目共 N 条」的 N 里要先减掉已在别的模块里的**；这次是看生成输出的头几行才发现的。
- `sumFin-swap-lin` 的两个维数是「外层求和的指标集 × 内层的」：`Σ_k c k ⊗ Σ_l …`（k : Fin e, l : Fin d）要写 `sumFin-swap-lin e d`，我写反了一次。
- `par` 的两个参数类型不同（基矩阵 × 系数向量），`par A c`（A : Fin e → Fin d → Trit）不合法，线性替换要自己写成函数。

**它不改进什么**：全空间的内核下界数字（仍是 11）；相对库外没有超过任何已知的界。
**下一步**：d = 3 只剩 21 条回溯重条目（约 22 MB，等用户定）；F-T8c（d ≥ 6 的 102 条）要先解决按片存储的体量（orth 的按块共享）。

## 三十八、矩阵乘法指数线 M49 增补 / M55 重生成——正交性按块共用：重条目样本的第二读数（立项书 F-T8b 附记，2026-11-29 登记）

**起因**：§三十六 的读数——重条目的字节里 orth 子句占 55%（轨道 35：16,124 行、1.8 MB）。同一块的叶子共用基 A，正交性只依赖候选编号，不必逐片叶子写。

**结果**（两个模块都是 0 postulate / 0 REWRITE 规则 / 0 洞，自身无警告；本地提交未推送）：
- M49 `TensorRankBacktrackGF3.agda` 增补（496 → 509 行）：★ `leaf′`——正交性按候选编号查的叶子接口：格子仍由位置表 pos 给出，
  正交性写成 Σ_k A c k ⊗ ω (Mi q) k ≡ T₀，`pick` 把 Mi q 与第 pos q 格的候选对上。它就是 `leaf`（可靠性不变）。
- M55 `TensorRankLeaves3TreeGF3.agda` 重生成（16,620 → 16,420 行，1.34 → 1.31 MB）：生成器对每个块比较两种写法的字节数，
  取小的。15 条轻条目的 195 个块里 11 个块改用共用表（`Sel`、`o`、叶子构造器 `lf`），其余仍逐片写。

**规模读数**（轨道 35：2,663 片叶子、3,789 个内部节点；同一台 16 GB 的机器；文件不进仓库）：

| 写法 | 源码 | 编译 | 峰值内存 |
|---|---|---|---|
| 逐片写 orth（§三十六） | 34,814 行，3.34 MB | 84 秒 | 4.59 GB |
| 按块共用表（本节） | 27,386 行，2.30 MB | 76.6 秒 | 6.29 GB |

- 源码少 31%，编译时间只少 9%，**峰值内存反而多 37%**（叶子构造器 `lf` 的隐式参数 {j p b m} 留给每片叶子去解）。
  所以这一步省的是仓库体积，不是编译资源；在 16 GB 的机器上余量更小了。
- 外推 [未验证·路线推测：按叶子数线性外推，核对动作 = 把其余 21 条逐条生成、逐条编译计时]：其余 21 条回溯条目约 17,700 片叶子，
  约 15 MB 源码、合计约 8.5 分钟编译、单个模块峰值 ≤ 约 6.3 GB。**是否进仓库仍等用户定。**
- 再往下压的余地不大：每片叶子至少要给位置表与「格 → 编号」（约 300 字节），17,700 片就是约 5 MB。

**核对**：
- 两个模块各自 exit=0、自身无警告；查重 0。
- 检查件 `engineering/kernel_checks/CheckTensorRankTransport.agda`（411 行，exit=0）加了 `leaf′` 的签名；`CheckTensorRankLeaves3Rest.agda` 仍 exit=0。
- oracle 子的读数不变（数据没有变，只是写法变了）；测试 `test_agda_leaves3tree_file_and_signatures` 改成两种写法都数：
  逐片写的 `leaf` + 用共用表的 `lf` = 380 片；每个用表的块 `Sel` 的条数 = 表长 s、`o` 的条数 = 2s；每条里 `orth` + `s` 的条数 = 叶子数。全量测试：250 项，271.352 秒，OK (skipped=7，同 §三十六 的环境跳过)。

**诚实边界**：
- 不改进任何数字；d = 3 仍是 63 / 84。这一步只是让重条目的源码小三分之一，代价是编译时内存更大。

**新坑（这一块）**：
- `leaf` 的路径长度是 `suc j`（叶子比它的父节点深一格）：给 `leaf′` 写签名时 `{p : BPath N j}` 配 `pos : Fin m → Fin (suc j)` 对不上。
- 生成器里「第 q 个格上的候选」是 `path[pos[q]]`，我写成了 `path[q]`（格的证书位置才是路径下标）。
- 量规模要等编译跑完再读日志；这次重条目的第一次编译失败只是因为生成时还没把 `_+_` 加进 import（文件比生成器早一步）。

**它不改进什么**：全空间的内核下界数字（仍是 11）。
**下一步**：21 条回溯重条目是否进仓库（约 15 MB / 约 6.3 GB 峰值）等用户定；F-T8c（d ≥ 6 的 102 条，96,892 片叶子）按这个读数约 84 MB 源码 [未验证·路线推测]，逐片表示仍然太重。


## 三十九、矩阵乘法指数线 M55 重条目分册——d = 3 的 18 条回溯重条目进内核：证书里 d = 3 的 84 条全部是内核定理（立项书 F-T8b 收口，2026-11-29 登记）

**起因**：用户看过 §三十八 的读数后说「可以花费这个时间」。

**先更正一件事**。§三十六–§三十八 里「d = 3 的 84 条里 63 条是内核定理，其余 21 条回溯重条目（叶子数 133–2663）」这句话的后半句是错的。
用程序按叶子数重新数 d = 3 的 38 条 backtracking：叶子数 ≤ 61 的有 20 条，去掉 M46 的 2 条是 18 条，而 M55 第一版只放了 15 条——
**轨道 31 / 64 / 67（各 13 片叶子）被漏掉了**，原因是候选清单是凭印象列的，没有让程序数。所以那「21 条」= 3 条被漏的轻条目 + 18 条真正的重条目。
63 / 84 这个数本身没有错（测试逐条数的），错的是分类。M55 已补齐为 18 条（19,129 行，1.54 MB，按轨道号升序重新生成），
清单现在写死在生成器里，测试核对 38 条里每一条恰在 M46 / 轻条目 / 重条目之一。

**结果**（都是 0 postulate / 0 REWRITE 规则 / 0 洞，自身无警告；本地提交未推送）：
- M55 `TensorRankLeaves3TreeGF3.agda`：18 条轻条目（轨道 23 / 24 / 25 / 27 / 29 / 30 / 31 / 33 / 37 / 38 / 51 / 64 / 67 / 71 / 73 / 79 / 100 / 101），
  比上一版多了 ★★ `V₃₁-bound`（至少 11 项）、★★ `V₆₄-bound`、★★ `V₆₇-bound`（至少 12 项）。
- 重条目分册 18 条（叶子数 133–2663），每条给出 ★★ `V<轨道>-bound`：
  - 叶子数 ≤ 1000 的 13 条单独一个模块 `TensorRankLeaves3Heavy<轨道>GF3.agda`（轨道 32 / 40 / 41 / 43 / 44 / 49 / 50 / 55 / 58 / 60 / 69 / 70 / 88，
    界 11 / 11 / 11 / 11 / 11 / 11 / 11 / 12 / 12 / 12 / 11 / 12 / 13），写法与轻条目相同；
  - 叶子数更多的 5 条（轨道 35 / 36 / 39 / 45 / 65，界都是 12）拆成三类模块：`…Heavy<轨道>DataGF3`（基、候选、覆盖表、平面块；约 950 行）、
    `…Heavy<轨道>Part<k>GF3`（k = 0, 1, 2；每个不超过 1000 片叶子，**这片子树的叶子的定义也在这里**）、主模块（把各部分接回去）。
  - 合计 38 个模块、187,320 行、14.8 MB。
- **汇总**：证书里 d = 3 的 84 条——flatten 4（M57）、forced 1（M43）、degenerate 41（M46 2 + M56 39）、
  backtracking 38（M46 2 + M55 18 + 重条目分册 18）——**全部是内核定理**，数值与证书的 `rank_lower_bound` 逐条相同（`test_d3_coverage`）。
  不改进全空间的内核下界（仍是 11，M37）。

**为什么拆模块**（读数都是这台 16 GB 的 Mac 上量的）：
- 不拆的代价（轨道 35，2,663 片叶子）：不写接口时峰值 6.29 GB（§三十六）；只编译数据部分（不写接口）2.28 GB；树的大项占其余约 4 GB。
- 全库门禁默认 **8 路并行、每进程堆 6G**，脚本注释里记着「61G 机器 12 并发会打穿内存」的事故。18 条重条目在目录里是挨着的，
  不拆的话 8 个同时跑要 50 GB 上下，单个模块也贴着 6G 的堆上限。
- 三种切法：

| 切法 | 最大的单个模块 | 18 条的模块数 |
|---|---|---|
| 不拆 | 6.29 GB（不写接口） | 18 |
| 数据（含全部叶子的定义）+ 树模块 + 主模块 | 数据 3.48 GB；每个树模块还要为读那个 17k 行的接口多花 1.2 GB | 约 60 |
| **树模块各带自己那片叶子的定义；叶子数 ≤ 1000 的不拆** | 4.0–4.5 GB | **38** |

- 最终构建（顺序编译、写接口文件）：38 个模块合计 513 秒；单模块最大 4.03 GB（另一次完整构建是 4.47 GB，都是轨道 39 的 Part2）；
  13 个单模块里最大 3.19–3.88 GB（轨道 55，847 片叶子）；共享数据 1.3 GB；主模块约 1.5 GB。M55 自身 35 秒、峰值 4.59 GB。
- 门禁机器上的估计 [未验证·路线推测：门禁实现不在本机，没法测]：8 路并行时这 38 个模块合计约 36 GB，在 61–64 GB 的机器的余量之内。

**核对**：
- 41 个模块（M55、38 个分册模块、M56、M57）各自 exit=0、自身无警告；39 个（M55 + 38 个分册模块）查重 0。
- 检查件 `engineering/kernel_checks/CheckTensorRankLeaves3Heavy.agda`（273 行，exit=0，7 秒，峰值 2.8 GB）：18 条界的签名重述；
  Laderman 的 23 项限制到这 18 个子空间上 11 / 12 / 13 ≤ 23；每个子空间「少一项 ⟹ ⊥」。
  另两个检查件（`CheckTensorRankTransport`、`CheckTensorRankLeaves3Rest`）对着重新生成的 M55 仍然 exit=0。
  三个检查件合起来把 d = 3 里经 M55 / M56 / M57 / 分册进内核的 79 条都并排了（另 5 条在 M43 / M46 的检查件里）。
- oracle `engineering/oracle_matrix_subspace_gf3.py` 子（轻条目 18 条：叶子 419、节点 349、平面块 234，失配 (0, 0, 0)；
  第一版公式被否的块 137、点 5566）与子续（重条目 18 条：叶子 17,623、节点 20,837、直线 3,262、平面 14,361、平面块 234，
  有转置 10、落到轨道 5 的 3；每块的 `eqA` / `eqB` / 修正公式的逐点等式失配合计 (0, 0, 0)；第一版公式被否的块 188、点 6434），ALL_PASS。
- 生成器进了仓库：`engineering/gen_tensor_rank_leaves/`（`gen_m53` / `gen_m55` + `m55_emit` / `gen_m56` / `gen_m57` / `build_heavy.sh` / `lin3.py` / README）。
  以前的生成器都留在 /tmp 下；这次是 15 MB 的生成件，不进仓库就没法复现。
- 测试 `test_oracle_matrix_subspace_gf3.py` 加到 38 项：`test_d3_heavy_trees`（18 条的数值；分册的结构——单模块里 13 个块的 `eqA` / `eqB` 与每片叶子的定义都在，
  拆开的条目里共享数据只有基、候选、块，每个树模块 ≤ 1000 片叶子，叶子的分配合计恰是全部叶子，主模块不重复定义任何数据）；
  `test_d3_coverage` 改成 84 条全部在；`test_generated_files_reproducible`（用仓库里的生成器重新生成 M53 / M55 / M56 / M57，与仓库里的文件逐字节比较；
  重条目分册要两分钟，设 `GEN_HEAVY=1` 才一并比较）。全量测试：252 项，310.824 秒，OK (skipped=7，同 §三十六 的环境跳过)。

**诚实边界**：
- **15 MB 生成数据进了仓库**（M55 1.5 + 分册 14.8 + M56 / M57 0.3）。全库门禁因此多约 8.5 分钟的单核时间（并行时墙钟时间少一些），
  这 38 个模块的峰值是 4–4.5 GB。这是用户的决定（「可以花费这个时间」），读数都在上面。
- 还没有在门禁机器上跑过全库门禁（门禁实现不在本机）；只在本机顺序编译核对过。
- 界都是下界，不是真实秩；见证来自证书，内核只核对闭项矩阵等式；不改进全空间的内核下界。

**新坑（这一块）**：
- **分类清单不能凭印象列**：漏了 3 条轻条目，三节之后才发现。「某一类共 N 条」要程序数，清单写死，测试核对每一条的去向。
- **接口文件要算进内存预算**：不写接口的读数（6.29 GB）比门禁的实际情况乐观；写接口后同样的模块要多三四成。
- **树模块的叶子定义要跟着子树走**：放在共享数据里，每个树模块都要为读那个大接口多花 1.2 GB，而且共享数据自己就成了最大的模块。
- Agda：`BT` 的深度指标就是路径长度（叶子是 `suc j` 对应长度 j + 1，节点也是），我按「长度 − 1」写了一次；
  类型里的 `suc zero` 要括号；拆出去的子树写成 `BT 13 L 3 ω (Pos 3) (Out 3) T (suc …) 路径 (suc …)`（路径与界都是闭项）后，
  父节点的 `upto` 里经 `emb` 得到的类型与它定义相等，不用再转。
- Agda 按文件内容判断接口还有没有效：内容不变就不重编（日志里没有「Checking」）。量规模时要看它是不是真的重编了，
  「未重编」的 4 秒不是编译时间。
- 生成器：OPTIONS 的结尾写成了 `--}`（应为 `#-}`），Agda 把整个文件当代码解析，报错位置却在第一条注释里；
  `nat` 写成 `suc suc … zero` 没有嵌套括号；改了生成器之后要先重新生成再编译。

**它不改进什么**：全空间的内核下界数字（仍是 11）；相对库外没有超过任何已知的界。
**下一步**：F-T8c（d ≥ 6 的 102 条，96,892 片叶子）——按这次「每个模块 ≤ 1000 片叶子、峰值 4 GB」的读数外推约 100 个树模块、
源码约 84 MB [未验证·路线推测]，要先问用户要不要；F-T8d（d = 4、5 的 271 条重条目，1,870 万片叶子）按片存数据仍然不可行。


## 四十、F-T8c 的盘点——d ≥ 6 的 102 条全部踩在 d = 4、5 上，现在一条也闭合不了（2026-11-29 登记）

**起因**：用户对我在 §三十九 末尾报的「F-T8c（d ≥ 6 的 102 条，96,892 片叶子）约 80 MB 源码、100 个树模块、47 分钟编译」说「做」。

**先更正**。那句估算只数了数据量，没有查这些条目的叶子指向哪里。立项书「F-T8 执行计划」里的可行性判断
「**轻条目（d ≤ 3 与 d ≥ 6，约 11.5 万片叶子）逐片进内核是可行的**」对 d ≥ 6 是错的：可行性不只取决于体量，
还取决于目标的界在不在内核里。所以这一步**没有生成任何模块**——生成了也闭不了。

**盘点（程序读数；`engineering/oracle_matrix_subspace_gf3.py` 寅，测试 `test_d6_inventory_blocked` 钉住）**：
- 候选数 = (3^d − 1) / 2：d = 6 是 364，d = 7 是 1,093，d = 8 是 3,280，d = 9 是 9,841（d = 3 时是 13）。
- backtracking 条目（24 条）：

| d | 条目 | 回溯叶子 | 块（条目 × 子空间） | 目标维度 ≥ 4 的块 | 被挡的条目 |
|---|---|---|---|---|---|
| 6 | 10 | 66,281 | 3,720 | 3,648 | 10 |
| 7 | 10 | 10,930 | 10,930 | 10,930 | 10 |
| 8 | 3 | 9,840 | 9,840 | 9,840 | 3 |
| 9 | 1 | 9,841 | 9,841 | 9,841 | 1 |

  d = 6 的块指向 d = 5 的 backtracking（界 13 / 14）与 degenerate（界 12 / 13）轨道，还有 8 个指向 d = 4 的 degenerate 轨道；
  指向已在内核的 d = 2 轨道的只有 72 个块（都在轨道 644 里，同一条另有 368 个块指向 d = 4、5）。
  d = 7 / 8 / 9 的树基本都是深度 1（每个候选一片叶子），目标分别是 d = 6 / 7 / 8 的条目。
- degenerate 条目（78 条）：d = 6 的 74 条全部指向 d = 5 的 backtracking 轨道（界 14）；d = 7 的 4 条指向 d = 6（界 15）。
- **合计 102 条，102 条被挡。** 目标的维度严格小于本条的维度（依赖无环）：
  d = 9 ← d = 8 ← d = 7 ← d = 6 ← **d = 5 ← d = 4** ← d = 3（已在内核）。

**核对**：oracle 的「寅」段（`d6_inventory`，在 main 里，ALL_PASS）与 `dependency_closure` / `closure_summary`（不在 main 里，
约 35 秒，由测试跑）；测试加到 40 项（`test_d6_inventory_blocked`、`test_d6_dependency_closure` 把上面的数字逐个钉住，
并核对闭包是闭的：需要的 d = 4、5 条目的每个目标也在集合里、或者维度 ≤ 3）。全量测试：254 项，323.118 秒，OK (skipped=7，同 §三十六 的环境跳过)。
（第一次全量测试失败了一项：我往 oracle 的 main 里加断言时括号写错了，而且加完只直接调了函数、没有跑 main。）

**解除阻塞要多少**（`dependency_closure`；重放 141 棵回溯树、636 万片叶子约 35 秒）：
- 传递地需要 d = 5 的 77 条（backtracking 45 + degenerate 32）与 d = 4 的 223 条（backtracking 96 + degenerate 127），共 300 条。
- 这些 backtracking 条目一共 **6,363,200 片叶子**、12,250 个不同叶子子空间、1,503,192 个内部节点。
- **只闭合 d = 9 的那一条（全空间，界 17）就需要其中 294 条、6,362,548 片叶子**——差 652 片叶子就是全部，因为 d = 9 那条踩着整座塔。
- 叶子数分布（141 条 backtracking）：≥ 10 万的 13 条（最大的是轨道 417，724,556 片），1 万–10 万的 22 条，1 千–1 万的 27 条，< 1 千的 79 条。
- 不同叶子子空间数（141 条 backtracking，逐条精确数，不是抽样）：每条 40–478 个，中位 49（最多的是轨道 417，478 个）。
  立项书里「每条 8–46 个」是对前 3 万片叶子的抽样读数，偏低。也就是说每条的见证表只有几十到几百行，大头只是树本身。
- 按 §三十九 的读数线性外推 [未验证·路线推测]：源码约 5.3 GB，编译约 51 小时（单核）。
  对一个 git 仓库和全库门禁来说这都不现实。**按片存数据的做法到 d = 3 为止。**

**现在的边界**：内核里有 d ≤ 3 的全部条目（84 条，另 d = 0–2 的几条）；d = 4–9 的 652 条都依赖 d = 4、5。
「全空间 ≥ 17」在内核里的缺口不是一层，而是这 300 条。

**可走的路（都还没有动手，等用户定）**：
- **A. 就停在这里**。内核覆盖 d ≤ 3；d = 4 起留作工程证书。不花更多的机器时间和仓库体积。
- **B. 换表示法（唯一的候选，立项书①）**。结构上的观察：这 141 棵树有 636 万片叶子，却只有 12,250 个不同的叶子子空间，
  平均每个子空间约 520 片叶子；树在路径层面高度冗余，在子空间层面很小。现在的做法把树当成一个 636 万个节点的项存进源码；
  另一种做法是**不存树**，在内核里写一个只检查一次的通用构造函数，让内核自己（从少量数据）恢复出树。
  我的初步想法 [未验证·路线推测]：构造函数按燃料递归，在每个节点用可判定的线性代数（RREF、规范形、查表）判断是不是叶子、
  产出 `leaf′` 要的各个证明，类型是 `BT N L d ω Y Z T zero ε N`；类型检查器只需检查这个函数一次，不必求值整棵树。
  风险也是真的：它要求每片叶子的证据都能从数据里**算**出来（见证按子空间存一张小表）， totality 的缺口（查不到、判为否的情况）
  要么靠数据兜住、要么靠求值搜索；这是新的设计，可能做不成。我对它想了更深一层 [未验证·路线推测]：
  构造函数必须是全函数，深度预算用完的地方必须能产出叶子，否则只能返回 `Maybe`；而证明它在根处是 `just` 不能靠求值
  （那等于让内核跑一遍 636 万个节点的搜索），只能靠数据——于是又回到每片叶子一条数据，只是每条可以很短。
  所以这条路的关键问题是「每片叶子的数据最短能到多少、内核核对它要多久」，不是「函数能不能写出来」。
  核对动作 = 先在 d = 3 的一条重条目（比如轨道 35，2,663 片叶子）上量：去掉每片叶子的项、只留最短的数据，内核检查一次要多久。
- **C. 条件定理**：把 d ≥ 6 的 102 条做成「以 d ≤ 5 的界为前提」的条件定理。没有推荐价值：约 100 MB（d ≥ 7 的每片叶子都是
  自己的子空间，各要一套搬运数据），换来的只是把缺口写成一张表，而那张表就是上面这 300 条。

**新坑（这一块）**：
- **「可行」要先查依赖再谈体量**。立项书的可行性判断和我的估算犯的是同一个错：只数了叶子。
- 盘点脚本的第一版每片叶子都做一次见证规范化（约 6,400 片/秒，636 万片要十几分钟，而且在一棵树上看起来像卡死）；
  改成「每片叶子只算 V 的坐标里的小 RREF，每个不同子空间只规范化一次」后 37 秒。重条目的盘点要先想清楚每片叶子非算不可的是什么。
- 盘点脚本里把 `sorted(tg9.values())`（每个目标挂多少片叶子）读成了目标轨道号；两分钟后同一处又写了列表对元组的比较。

**它不改进什么**：什么都没有进内核；全空间的内核下界仍是 11。


## 四十一、过程代码与内核检查件入库——`/tmp` 与 `~/work/checks` 搬进仓库（2026-11-29 登记）

**起因**：用户「这个 m2 的资源有限，/tmp 关联代码也移动到项目里面保存」，之后在 Linux 上继续开发。
交接单是 `docs/矩阵乘法指数线-进度交接-2026-11-29.md`；本节只记搬运本身。

**搬了什么（程序读数）**：

- `engineering/kernel_checks/`：**35 个内核检查件**（M16–M57）。原 `~/work/checks`（M22–M57，27 个）与 `/tmp/m16exp`、`/tmp/m17chk`、`/tmp/m21chk`
  （M16–M21，8 个）。新增 `run_checks.sh`（顺序编译并汇总：退出码 0 且自身警告 / 错误 0 才算过，全部通过才打印 `ALL_PASS`）
  与 `README.md`（文件 ↔ PROVEN 的对照表，从原 `README.txt` 逐行读出，没有手打）。
- `archive/scratch-2026-11/`：**过程代码归档 906 个文件，4.5 MB**，按原 `/tmp` 目录名镜像（`hk2` `m16exp` `m17chk` `m17trirv` `m21chk` `m22chk`
  `r23fetch` `rh-audit` `wang-shim` `wang-f3-fast` `wang-det` `oai-math-audit`）。逐文件校验哈希；清单 `_move/MANIFEST.tsv`
  （3,368 行：每个候选文件的处置与原因），搬运与路径改写的脚本在 `_move/`。**归档当历史记录看**，脚本里写死的绝对路径没有改。
- `engineering/dupscan.py`（原 `/tmp/hk2/dupscan.py`，写新件前的手工重名扫描）；`engineering/hooks/pre-commit`（本地自检钩子的安装源——钩子目录不进版本库）。
- **没有搬**（都还在原处，或可再生）：测钩子用的一次性仓库克隆（111 MB）、下载的文献、外部仓库的克隆、bazel 缓存、编译出的二进制、
  过期的生成物草稿（d = 3 的 38 条挤在一个模块里的第一版，65 MB）、提交说明文件、5.4 GB 的运行目录（证书在 `engineering/wang_f3ext/certs/`
  与 Release `wang-f3-certs-20261128`）。对照表在归档的 README 里。

**顺带改掉的、会让别的机器上出错或静默不同的地方**：

- `engineering/gen_tensor_rank_leaves/gen_m55.py` 有一行 `sys.path.insert(0, '/tmp/hk2/probe-rank3/m45')`——它实际导入的 `lin3.py` 与仓库里那份逐字节相同，
  改成从本目录导入（与 `gen_m53.py` 同一写法）。改写路径引用时才撞见。
- `oracle_matrix12_lower.py` 在模块层往 `/tmp/oai-math-audit/` 写发射件，`oracle_rank3_witness_gf3.py` 的两个 `emit_*` 缺省写 `/tmp/r23fetch/`：
  目录不存在就崩。现在先建目录；输出与归档里的副本逐字节相同（`mulEii_emitted.txt`、`emitted_laderman.agda`、`trirv_data.c`）。
- 三个检查件带着库后来变动留下的陈旧引用：`CheckM16B`（`TensorRankFlattenGF3` 不再导出 `RankLE₃`，从 `using` 里删掉）、
  `CheckM16D` 与 `CheckTensorRankLower11`（`≤-step` 自 stdlib 2.0 起弃用，换成 `m≤n⇒m≤1+n`，类型相同）。其余 32 个检查件逐字节未动。
- 路径引用全部改写并逐个核对存在：本文件里检查件 34 处、过程代码 5 处；立项书 2 处；两个测试的说明文字 19 处；`wang_f3ext/README.md` 3 处。
  「检查件在仓库外」的说法改成「库外（不在 `src` 里）」。§三十三 引用的 `CheckTensorRankTree.agda` 在 M47 / M48 退役时已删
  （由 `CheckTensorRankBacktrack.agda` 取代），那里加了注——这条是核对时才发现原本就是悬空引用。

**核对**：

- 35 个检查件从新位置整体重跑：**全部通过，合计 95 秒**（库接口现成）。另用一个故意写错的检查件确认 `run_checks.sh` 会报失败、不打印 `ALL_PASS`。
- 查表二进制：`bash engineering/wang_f3ext/build.sh 3 lookup …` 从仓库里的 `standalone/orbit_lookup.cc` 重建，与此前测试用的二进制
  （由会话级的前身源码编出）对拍——自检（输出末行 `SELFTEST 736 3680 0`）与 36 条查询的输出**逐字节相同**。
- 全量单元测试 **254 项 OK**（跳过 2 项，388 秒；设了 `ORBIT_LOOKUP`，所以容量探针的五项也跑了）。修 M19 之后重跑一遍：254 项 OK，386 秒。
- 新增自足的链门禁 `engineering/check_matrix_rank_chain.sh`（全库门禁需要 math-proof preset，不在仓库里；矩阵线此前没有自己的链脚本）：
  **87 个模块全部通过**（删掉各自的接口重编，顺序，一轮合计 774 秒）——86 个自身警告 0，M41 只有 60 条弃用别名警告。
  这轮读数是「修 M19 之前的一整轮 + 修后 M19 / M20 / M21 三个模块重编」合起来的：整轮里 M19 被拦（下条），其余 84 个的源码与依赖此后没动。
- **链门禁抓到 M19 的一处**（`TensorRankSparseGF3.agda:72`，警告 `PatternShadowsConstructor`）：`suppInd T₂ = suc zero` 里的 `T₂` 没有导入
  （import 只带了 `Trit; T₀; T₁`），Agda 把它当成**新模式变量**——这一句实际是兜底子句，不是匹配构造子。
  **函数值不变**（`T₀` 记 0、其余记 1，兜底恰好盖住真正的 `T₂`），所以没有已证的结论受影响；`TensorRankSparseLawsGF3` 里按构造子逐个给的
  `suppInd≡indB` 三条 `refl` 也照旧成立。修法：把 `T₂` 加进导入列表。M19 与它的两个下游模块（M20、M21）重编通过，自身警告 0；
  检查件 `CheckM19` / `CheckM20` / `CheckM21` 重编通过；全量单元测试重跑 254 项 OK。
  **教训**：顶层 `T₀` / `T₁` / `T₂` 开头大写，没导入时 Agda 不会报「不在作用域」，而是悄悄把它当成变量模式——只给一条警告。
  按「退出码 0」判过的模块，可能一直带着这种警告。
- 链门禁读出一条以前没记的：**M41 `TensorRankForced3GF3` 有 60 条自身警告，全是 stdlib 的弃用提示**（`≤-step`）。
  换成 `m≤n⇒m≤1+n` 即可消除，但 15 个下游模块要重编，留给机器宽裕的时候做；链门禁对「弃用别名」一类放行并照常打印条数，其它自身警告算不通过。

**新坑（这一块）**：

- `.gitignore` 里有 `probes/`：任何层级叫这个名字的目录都会被静默忽略。归档目录名要避开它；搬完用 `git status --short --ignored` 确认没有被吞掉的文件。
- bash 3.2（macOS 自带）会把紧跟在变量名后面的多字节字符读进变量名：`"失败 $fail（…"` 报 `fail…: unbound variable`。这种位置一律写 `${fail}`。
- 给警告分类的正则第一版用了非捕获组又去取 `m.group(1)`——只要有自身警告就崩。用构造的日志做判别力自检抓到的
  （空 / 只弃用 / 弃用加其它 / 别的模块的警告）。改了判据的脚本要用构造的输入验一遍，不能只看它在好模块上通过。
- 仓库里的 in-repo 脚本可能悄悄依赖仓库外的路径（`gen_m55.py` 那行）。盘点要两种扫法并用：路径字面量（`/tmp/`、`~/`）与「import 的模块在仓库里能不能找到」。

**它不改进什么**：什么都没有进内核；全空间的内核下界仍是 11。

## 四十二、F-T8d 路 B「不存树」——轨道 35 的校准件在内核里编过，闭叶规则推广到 d = 4、5 的分类审计（2026-12-17 登记）

**起因**：§四十 B 定的核对动作——「先在 d = 3 的一条重条目（比如轨道 35，2,663 片叶子）上量：去掉每片叶子的项、只留最短的数据，内核检查一次要多久」。
2026-12-15 的第一版原型（`CheckOrbit35NoTree.agda`）在 2 GB 堆上爆堆，没有出读数。本节登记 2026-12-17 的结果与更正。
全部文件在 `engineering/kernel_checks/probe-no-tree-orbit35/`（提交 `e35f57a4`、`d2d4534e`，已随 Logic 线的 8 个提交一起按用户指示推送，`origin/master` = `a08e8b79`）；**没有动 `src` 里的任何模块**。

**进了内核的一条定理（库外检查件）**：

- `CheckOrbit35NoTree2.agda`：★ `V₃₅-bound-no-tree2 : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₅) r → 12 ≤ r`——
  与 §三十九 的 `V₃₅-bound`（`TensorRankLeaves3Heavy35GF3.agda:79`）逐字同型，只换树名。树 `tree₃₅-no-tree2 : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13`
  不存显式树，由一个按燃料递归的通用构造器在内核里求值得到；数据只有 **19 条记录**（13 个平面型复用 `TensorRankLeaves3Heavy35DataGF3`，
  6 个直线型在 `Orbit35NoTreeLineData.agda`，12,871 字节）。闭叶规则：路径里落在某个型的 Sel 里的位置数 m 满足 m + hb ≥ L 就闭叶，否则展开全部不增下标的孩子。
- 读数：rc=0，**26.2 秒 / 峰值常驻 1.05 GiB**（本机 16 GB，swap 约 5.9 GB），自身警告 0；0 postulate / 0 洞 / 0 REWRITE 规则。
  源码两件 27,562 字节，对照 §三十九 的存树五件 2,288,900 字节（那次读数是 84 秒 / 峰值 4.6 GB）。
- 负控制 4/4 被拒，预测由 Python 先写死（`neg_predict.py` 先复现无篡改的读数，再定每种篡改的后果）：界 12 → 13 报 `[UnequalTerms]` 在证明行；
  去掉 6 个直线型、跳过 0 号平面型、根的 13 个孩子全给 `nothing`，三份都报
  `[ShouldBeEmpty]`「`rootBuild ≡ nothing` should be empty, but the following constructor patterns are valid: `refl`, `primHComp`」，位置在 `rootHasTree ()`——
  荒谬子句的接受取决于搜索真的完备，这是直接证据，不是计时旁证。

**成本拆分（程序读数，截段探针 `probe_cost_split.py`）**：全部定义的类型检查 4.2 秒；搜索的头求值约 7.3 秒（3,789 个节点，≈ 1.9 毫秒/节点）；
荒谬子句 `rootHasTree ()` 的空性检查约 16 秒——后者是写法开销（内核要逐个驳倒 `refl` 与 `primHComp`），改写成先用 `cong headTag` 化到 `1 ≡ 0` 只要 13.4 秒
（探针 D；作为工程优化暂不采用）。

**更正——12-15 版死在哪里**（`probe_v1_bisect.py`，11 份探针逐层截断）：死在根部一处 `rootBuild with rootKids`（对闭项 `Maybe (kids 12 rootP)` 做 `with`），
**发生在类型检查阶段**；搜索求值与荒谬子句都没走到。同一位置换成显式辅助函数 3.9 秒通过；只改这一处四行，12-15 版全文 25.1 秒编过，与零-with 版相同。
递归脊柱上的 `with`、按名重算的 `picksFromSlot`，对检查（4.3 秒）与求头（10.7 秒，零-with 版 11.6 秒）都无碍。
12-15 当时的笔记「`rootHasTree` 迫使内核归约递归搜索」与 12-17 上午的说法「病根在递归脊柱上的 with」都是推的，都被截段推翻；机理没有查。

**闭叶规则推广到 d = 4、5（分类审计，纯 Python；内核侧仍只有轨道 35 验过）**：
`audit_types_d4.py` 把规则推广到任意 d：**型** = 证书叶子拾起的**候选方向**在 V 里张成的子空间 U（存它的 RREF 行空间）+ 界 hb；
叶子的泛函 A 是 U 的零化子的一组基（d − rk 条），Sel = 落在 U 里的候选（都与 A 正交）；闭叶条件 m + hb ≥ L 里的 m 是路径上候选落在 U 里的格数。
（首稿这里写成「拾起的泛函张成的行空间」，不对——泛函张成的是零化子，不是 U。）
证书树是全展开的，模拟树 = 证书树在命中处的截断，所以只要每片证书叶被认出，模拟树必然闭合；要量的是节点数与一个成本指数（型扫描次数 × 深度）。
自检：推广后的代码在轨道 35 上复现 19 个型 / 3,789 节点 / 2,663 叶 / 深度 11。

| | d = 4 | d = 5 |
|---|---|---|
| 回溯条目 | 106 | 165 |
| 界 L / 每条候选数 | 10–13 / 40 | 13–14 / 121 |
| 证书叶 / 内部节点 | 5,327,247 / 1,887,800 | 13,380,569 / 1,781,813 |
| 界不足的证书叶 | 0 | 0 |
| 模拟树对证书树 | 逐条相同，106 / 106 | 逐条相同，165 / 165 |
| 型：合计（每条 最少 / 中位 / 最多） | 5,802（40 / 41 / 209） | 27,251（121 / 137 / 478） |
| 最深 | 12 | 13 |
| 型的目标所在 | 全在 d ≤ 3 | 7,286 个在 d ≤ 3；19,965 个在 d = 4（8,553 backtracking + 11,412 degenerate） |
| 成本指数 → 按轨道 35 线性折算 | 33.8 亿 → 15.3 小时 | 59.7 亿 → 27.0 小时 |

叶子数与立项书 F-T8 盘点表逐位相同。**d = 4 的目标全在 d ≤ 3**（84 条都已是内核定理，§三十六–§三十九），所以 d = 4 不依赖 d = 5；d = 5 踩在 d = 4 上。

**闭合到底需要多少**（`audit_closure.py`，算法取自 `archive/scratch-2026-11/hk2/probe-rank3/ft8/inv_d6_closure2.py`；
与本节之前的 §四十 逐项相同：141 棵树、6,363,200 片叶子、12,250 个不同叶子子空间、轨道 417 的 478 个型、37 秒）：

| | 只闭合 d ≥ 9（得到 17 的那一条） | 全部 d ≥ 6 |
|---|---|---|
| 需要的回溯树 | 139（d = 5 的 43 + d = 4 的 96） | 141（45 + 96） |
| 型 | 12,002 | 12,250 |
| 内部节点 | 1,503,112 | 1,503,192 |
| 成本指数 → 线性折算 | 31.9 亿 → 14.45 小时 | 同左 |

最重的 10 条占约 12.0 小时（d = 5：417 2.74、413 1.26、447 1.08、425 0.78、411 0.69、434 0.54；d = 4：140 2.29、133 0.98、164 0.90、139 0.72），
其余 129 棵合计约 2.5 小时。d = 4 最重的两条 169、170（各约 5 小时）不在任何闭包里。

**判断与边界** [未验证·路线推测]：表示法与完备性在全部 271 棵树上量过了；**内核成本是从 d = 3 的一个点外推的**——d = 4、5 的 Sel 表最长 13 / 40 个候选、
路径深 12 / 13，每单位成本有未测的倍数，14.45 小时应按 15–70 小时单进程看。对照按片存树（§四十：约 5.3 GB 源码、约 51 小时编译）：数据小三个数量级，
时间按上界也不更差。

**一条读错过的事实**：证书叶子**重复拾起同一个候选是常态**——轨道 35 的 2,663 片叶子全部是「mask 位置数 > 拾起候选的秩」（(2,1) 420 片、(3,1) 1,684 片、
(3,2) 559 片），d = 4 是 2,392,839 / 5,327,247，d = 5 是 2,248,646 / 13,380,569。界数的是位置不是秩：`leaf` 只要求位置互不相同、与 A 正交、`L ≤ m + hb`，
每个 mask 位置匹配分解里一个不同的项。

**新坑（这一块）**：

- **归因先截段、成对量，再升格**：「哪一段贵 / 哪一行死」一律截文件、接一段探针、有 / 无那一处成对跑。这次两次归因都是凭类比推的，都被推翻；
  「总墙钟减闭包基线」不等于搜索求值（首稿把 25.2 − 3.1 秒整个读成求值，错了约三倍）。
  负控制的计时对不上（访问 1,151 个节点的不完备搜索只比基线多 0.5 秒）是第一条线索。
- 零-with 写法的三条规则：辅助函数必须在调用方之前（否则 `[NotInScope]`）；提取辅助函数会造出真互递归，把决策值当显式参数传、在子句头分支即可消解；
  决策影响类型索引（`Fin m`）时索引必须由递归自己产出（`picksOf` 返回 Σ，计数是第一分量），否则卡在中性项上。
- 顶层对闭项 `Maybe (kids n P)` 做 `with` 会在类型检查阶段爆堆（2 GB 堆、累计分配 64.95 GB）；显式辅助函数 3.9 秒。
- Unicode 形近字：手敲的 import 行把 `toℕ`（U+2115）敲成 `to℀`（U+2100），只报 `NotInScope: did you mean Data.Fin.toℕ?`。
  修法：从已知正确的行取字符移植，再扫 Letterlike 区块。
- 负控制的驱动两次自己写错，都被「跑前写死」的判据拦住：`neg/` 子目录没给自己的 `-i`（四份 0.1 秒 `ModuleNameDoesntMatchFileName`）；
  error 正则漏了 `re.M`（error×0）。都不是读数。
- 文档里的数先量后写：实验 README 首稿凭印象写了日志份数（28，实为 27）与审计耗时（6 / 25 分钟，实为 2.2 / 5.0 分钟），都是回头数才发现。

**它不改进什么**：全空间的内核下界仍是 11；d = 4、5 一条也没有进内核；检查件在库外，`src` 没有新增模块。

**下一步（用户 2026-12-17 批准，未做）**：内核校准——先轨道 151（d = 4，L = 12，636 个内部节点 / 1,577 片叶子 / 47 个型 / 最深 9），再轨道 286
（d = 4，L = 13，14,880 / 26,595 / 64 / 最深 12，线性折算约 113 秒）；要先出计划（d 通用的条目数据生成器、按 N、L、d 参数化的构造器、期望读数、负控制清单），
参数化构造器必须先在 d = 3 上回归。10 条重条目的处理等校准实测再定——「每节点成本线性」这个前提要么被实测确认、要么被证伪。

## 四十四、方法论依赖链——Frobenius 迭代 → 迹递推 → 判别式匹配 → witness → 边界：五个新模块进内核，核心桥在 import 图上实测连通（2026-12-20 登记）

**起因**：用户指令「建立数学证明任务链、依赖图，把方法论依赖链落成 Agda 定理——不是改注释、不是补文档，是建模块、写定理、跑负控制」。
这条链原先只以叙事形式存在于 `RH/WeilRigidity.agda` 与 `BSD/BSD_L3.agda` 的头注里；本节登记把每一步做成内核定理的五个新模块。
**没有动任何既有模块**（`WeilRigidity.agda` / `NoNormT0Even.agda` / `BSD_L3.agda` / `Witness.agda` / `Eisenstein.agda` / `GF27.agda` / `GF9.agda` 只引用）。

**盘点对指令假设的修正（7 条，动手之前核的）**：

| # | 指令里的假设 | 盘点结果 |
|---|---|---|
| 1 | 域元素的 σⁿ 与本征值层对接 | 不做：规范 `docs/数学大厦底层更新-离散连续界面规范-v7.0.md` §2.3 禁止把 ω 等同 GF(9) 的 α；`WeilRigidity` 头注 2026-11-24 勘误已撤回「同构」。M1 作独立分支，两层互不 import（下文 R8 / R12 实测） |
| 2 | `t-rec` 的形状 | 参数序 (q, t₁, n)，下标 0 是 t₁：`t-rec q t₁ n = tₙ₊₁` |
| 3 | 牛顿恒等式直接接 `t-rec` | M2 在 L2，不能 import L4 的 `BSD_L3`；「`t-rec` = 幂和」放在 M4 |
| 4 | `--safe` | 只有 M2 可达；其余四个被 `--rewriting` 旗标传染（GF27 / GF9 / Eisenstein / BSD_L3 / WeilRigidity） |
| 5 | 命名 | 库内已有 `frobPow`、`alphaPow`、`disc`，改用 `frobIter`、`powᵉ`、`discrm` |
| 6 | 通用 GaloisField 接口 | 库内没有；M1 按 GF(27) 与 GF(9) 各写一份 |
| 7 | `no-norm-t0-even` 覆盖全部偶扩张 | 指数从 2m + 2 起，不覆盖 n = 0；M5 单独证 n = 0 一档 |

依赖（建成后）：M2 与 M3 → M4（核心桥）；M3 → M5（边界）；M1 独立分支。

**进内核的定理**（行数 / 签名数 / 时间都是写完后量的实测值——「先量后写」这次没做到，见本节纪律台账）：

| | 模块（`src/Sovereign/` 下） | 行 | 顶层签名 | 冷编译 | exit / 自身警告 | postulate / REWRITE / 洞 |
|---|---|---|---|---|---|---|
| M1 | `Algebra/FieldTower/FrobeniusIter.agda` | 261 | 22 | 1.4 秒 | 0 / 0 | 0 / 0 / 0 |
| M2 | `Algebra/RingTheory/NewtonIdentity.agda`（`--safe`） | 215 | 5（另 13 条在参数化模块 `Newton` 内） | 1.9 秒 | 0 / 0 | 0 / 0 / 0 |
| M3 | `Algebra/RingTheory/DiscriminantMatch.agda` | 337 | 31 | 3.7 秒 | 0 / 0 | 0 / 0 / 0 |
| M4 | `Application/Problems/RH/WitnessViaFrobenius.agda` | 468 | 62 | 1.8 秒 | 0 / 0 | 0 / 0 / 0 |
| M5 | `Application/Problems/RH/BoundaryFrobenius.agda` | 203 | 11 | 约 2 秒 | 0 / 0 | 0 / 0 / 0 |

冷编译 = 只把该模块自己的接口挪开再编，依赖用新鲜接口（M5 清掉两条未用 import 之后没有重测，墙钟 2 秒）。

- **M1 `Sovereign.Algebra.FieldTower.FrobeniusIter`**（域元素层 σⁿ，σ = x ↦ x³）：
  `frobIter-char : ∀ n x → frobIter n x ≡ pow27 x (3 ^ n)`（:75）；`frobIter-add` / `frobIter-mul`（:111 / :122，σⁿ 保加乘）；
  `frobIter-period : ∀ n x → frobIter (suc (suc (suc n))) x ≡ frobIter n x`（:146；`n + 3` 写法是 `frobIter-period-add` :150）；
  确阶两半 `frobIter-order-1` / `frobIter-order-2 : frobIter 2 G27.alpha ≢ G27.alpha`（:156 / :159）；
  GF(9) 一套同形：`frobIter9-char`（:189）、`frobIter9-period`（:251）、`frobIter9-order-1`（:260）。
  单步件全部引用库内既有定理（`GF27.frobenius-is-cube` / `frobenius³-id` / `frobenius-add` / `frobenius-mul`、`GF9.frobenius-is-cube` / `galoisConjugate²` / `galoisConjugate-add` / `galoisConjugate-mul`）。
- **M2 `Sovereign.Algebra.RingTheory.NewtonIdentity`**（抽象交换环；证明是手写的环律链，没用求解器；依赖里没有任何 Sovereign 模块，见 R13）：
  `module Newton (R : CommutativeRing 0ℓ 0ℓ)` 内 `newton-step : ∀ α β n → traceSum α β (n +ℕ 2) ≈ (α + β) * traceSum α β (suc n) + (- ((α * β) * traceSum α β n))`（:124）、
  `traceRec-sound : ∀ α β n → traceRec α β n ≈ traceSum α β (suc n)`（:163）；ℤ 实例 `newton-rec`（:207）、`traceRecℤ-sound`（:211）。
- **M3 `Sovereign.Algebra.RingTheory.DiscriminantMatch`**（代数层，∀ t s q，不接具体曲线）：
  `t-s-same-parity : ∀ (t s q : ℕ) → t * t + 3 * (s * s) ≡ 4 * q → Even (t + s)`（:141）；
  `disc-match→` / `disc-match←`（:177 / :190，t² + 3s² = 4q ⟺ Δ = t² − 4q = −3s²）；
  `four-norm : ∀ x → (ℤm.+ 4) ℤm.* normᵉ x ≡ traceᵉ x ℤm.* traceᵉ x ℤm.+ (ℤm.+ 3) ℤm.* (imᵉ x ℤm.* imᵉ x)`（:258）；
  `discrm-to-Zomega`（:305）、`disc-to-Zomega`（:321：解 → Z[ω] 元素 `eis h s`，h = (t + s)/2）；
  `disc-not-match-q9`（:240，q = 9 的边界实例）。
- **M4 `Sovereign.Application.Problems.RH.WitnessViaFrobenius`**（核心桥；π = √−3 = 1 + 2ω，直接取 `WeilRigidity.alpha-E1`）：
  `pow-even` / `pow-odd`（:142 / :162，π 的偶 / 奇次幂的闭形）；`norm-alphaPow : ∀ n → normᵉ (powᵉ n frobα) ≡ ℤm.+ (pow3 n)`（:185）；
  `witnessFromAlpha : ∀ n α → normᵉ α ≡ ℤm.+ (pow3 n) → ∃₂ λ t s → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 n)`（:194）；
  `t-rec-as-trace : ∀ α β n → t-rec (α ℤm.* β) (α ℤm.+ β) n ≡ powℤ (suc n) α ℤm.+ powℤ (suc n) β`（:211，`BSD_L3.t-rec` = 本征值幂和）；
  `trace-pow`（:274）、`t-rec-frobα : ∀ n → t-rec (ℤm.+ 3) (ℤm.+ 0) n ≡ traceᵉ (powᵉ (suc n) frobα)`（:283）；
  `witness-is-Frobenius-power : ∀ n → wt n ≡ ℤm.∣ traceᵉ (powᵉ n frobα) ∣ × ws n ≡ ℤm.∣ imᵉ (powᵉ n frobα) ∣`（:358）；
  `witnessFromAlpha-matches-t-rec : ∀ n → wt (suc n) ≡ ℤm.∣ t-rec (ℤm.+ 3) (ℤm.+ 0) n ∣`（:369）；
  `witness-sat-via-Frobenius : ∀ n → Sat n`（:374，`Witness.Sat` 的第二条证明路线，经 Z[ω] 的范数）；
  `weil-norm-from-alpha`（:441）与四条闭实例（`WeilRigidity.weil-norm-E1 / E2 / E6 / E2-9` 的同一陈述）。
- **M5 `Sovereign.Application.Problems.RH.BoundaryFrobenius`**（边界；`NoNormT0Even` 只引用不改）：
  `toN-mul : ∀ x y → toN (x ℤm.* y) ≡ toN x N.*ℤ toN y`（:65，`Data.Integer.ℤ` 与 `NoNormT0Even` 自带 ℤ 之间的桥——库内原先没有，这里是新证的：六个符号组合，用到 `pos-*` / `neg-distribˡ-*` / `neg-distribʳ-*` / `neg-involutive`）；
  `no-t0even-ℤ : ∀ m s → (ℤm.+ 3) ℤm.* (s ℤm.* s) ≢ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 (suc (suc (dub m))))`（:104，`no-norm-t0-even` 换到标准库 ℤ）；
  `disc-not-match-t0`（:125，Δ = −4·3^(2m+2) 匹配不上任何 −3s²；m = 0 一档 `disc-not-match-q9-via-NoNorm` :140 与 M3 的 `disc-not-match-q9` 同型、两条独立证明）；
  `no-trace-zero-Zomega : ∀ m → ¬ ∃ λ π → (E.normᵉ π ≡ ℤm.+ (pow3 (suc (suc (dub m))))) × (D.traceᵉ π ≡ ℤm.0ℤ)`（:166）；
  n = 0 一档 `no-t0-n0-ℤ`（:176）、`no-trace-zero-n0`（:199）。

**核心桥在 import 图上连通（实测，不是读 import 行）**：`engineering/kernel_checks/probe-method-chain/measure_closure.py` 在 `agda --dependency-graph` 给出的模块依赖图上量传递闭包，
判据 R1–R14 事先写在脚本头注里，14 / 14 成立（本机 Agda 2.9.0-nightly，每个模块约 2 秒）：

| 模块 | 图上节点 / 边 | 闭包里的 Sovereign 模块（含自己） |
|---|---|---|
| M4 WitnessViaFrobenius | 210 / 380 | DiscriminantMatch、NewtonIdentity、BSD_L3、RH.NoNormT0Even、RH.WeilRigidity、RH.Witness、WitnessViaFrobenius、Foundation.Eisenstein |
| M5 BoundaryFrobenius | 206 / 370 | DiscriminantMatch、BoundaryFrobenius、RH.NoNormT0Even、Foundation.Eisenstein |
| M1 FrobeniusIter | 189 / 339 | FrobeniusIter、GF27、GF9、Base.Trit |
| M3 DiscriminantMatch | 204 / 366 | DiscriminantMatch、Foundation.Eisenstein |
| M2 NewtonIdentity | 182 / 326 | NewtonIdentity（依赖里没有 Sovereign 模块） |

R8 / R12：M4 的闭包不含 FrobeniusIter / GF27 / GF9，M1 的闭包不含 WitnessViaFrobenius / Eisenstein / WeilRigidity / BSD_L3。
图是模块级的：「闭包里有 `RH.Witness`」只说明 M4 import 了它；用到了哪个定理由检查件 `CheckMethodChain.agda` 的 7 条闭包见证（类型层）给出。

**负控制 15 份**（`probe-method-chain/neg/`，机器生成；跑器判据：rc = 42、恰好一个 error 块、NotInScope = 0、报错落在篡改点那一段、error 名属于「项 / 类型不等」）——15 / 15 被拒，
每份恰好一个 `[UnequalTerms]`、落在被篡改的那一行；每份与检查件里一个能编译的条目只差一个登记过的子项：
M1 `NegFrobIterChar`（指数 9→6）、`NegFrobIterPeriod`（周期 3→2）、`NegFrobIter9Period`（周期 2→1）、`NegFrobIterOrder`（给确阶件喂 refl）；
M2 `NegNewtonRecCoef`（系数 8→7）、`NegTraceRecSound`（下标 n + 1→n）；
M3 `NegParHalf`（(3+1)/2：2→3）、`NegFourNormCoord`（12→7）、`NegDiscToZomegaIm`（虚部 1→2）；
M4 `NegTRecIndex`（π²→π¹）、`NegWitnessPair`（ws 2：0→2）、`NegTraceE1`（tr α₁：0→2）；
M5 `NegTraceZeroN1`（范数 9→3）、`NegDiscExp`（q：81→243）、`NegToNMul`（桥：6→−6）。

**验收件**：`engineering/kernel_checks/CheckMethodChain.agda`（机器生成，569 行：五个模块的 64 条顶层签名逐字重述 + M2 抽象部分在 ℤ 实例上的转写 2 条 + 55 条闭读数 + 7 条闭包见证）；
`probe-method-chain/`（生成器 `gen_method_chain.py`——数值由 Python 镜像算出并全枚举核对它声称的恒等式，库内定义形状一变就中止；跑器 `run_neg_controls.py`；闭包实测 `measure_closure.py`）；
`engineering/tests/test_gen_method_chain.py`（5 个用例）。说明见该目录 `README.md`。

**总读数（2026-12-20，macOS，Agda 2.9.0-nightly）**：RH 链门禁 `check_rh_chain.sh` 整链 exit = 0、零 postulate / hole；
`CheckWitnessAudit` 与 `CheckMethodChain` 均 ALL_PASS；`make -B test` 清单 46 个模块 40 个 exit = 0，6 个失败是既有的 `_PN15` 找不到文件（都不 import 新模块）；
Python `unittest` 282 个 OK（跳过 16 个；本机没有 pytest）；重名扫描 `dupscan.py`：完全相同的签名 0 条，同名不同型 0 条。

**更正（本节自己的三处，都在提交之前改掉）**：
① 闭包实测第一次跑时 R13 / R14 报 FAIL——判据把根模块自己数进了「闭包」；改的是措辞（改数「依赖」），依赖集合没有变。
② dupscan 把顶格的 `open ℕS.+-*-Solver using (_:=_; …)` 当成签名，在 M3 与 M5 之间报出 2 条「完全相同的签名」；把这条 open 拆成两行（续行缩进）即消。
③ 六个与库内别的模块同名不同型的名字在提交前加了模块前缀：M3 `peel` → `dm-peel`；M4 `P` → `wvf-P`、`norm-alpha` → `wvf-norm-alpha`、`parity` → `wvf-parity`、`re` → `wvf-re`、`trace-E1` → `wvf-trace-E1`
（同族的 `Parity` / `trace-alpha` / `norm-E*` / `trace-E*` / `im-E*` / `re-sub` / `re-inj` / `eis-inj-re` / `t-rec-re` / `abs-P` / `abs-2-P` / `P-pow3` 一并加前缀）。改名后五项验收全部重跑，读数不变。
④ 「没做」一条里原写「库内没有 ℚ(i) 的形式对象」——错：`src/Sovereign/Foundation/Gaussian.agda`（ℤ[i]）一直在库里，那是没查就下的否定断言。
   做下一批 P0 的盘点时发现（在提交 `7c872477` 之后）；M5 头注同步更正，平方件见 §四十五。
⑤ **提交树不自洽**（做 P0 的提交收口时发现，导出树实测）：M4 `WitnessViaFrobenius` import 了 `Witness` 的四条闭式引理
   `wt-dub` / `ws-dub` / `wt-suc-dub` / `ws-suc-dub`（同批还有 `sat-even` / `sat-odd` / `swap23`），而这七条是 witness 审计批
   （PROVEN §四十三，尚未提交）对 `Witness.agda` 的新增，没有随 `7c872477` 进库。所以本节开头「没有动任何既有模块」与
   「`Witness` 只引用」对提交树不成立：单独 checkout `7c872477` 时 M4 报 `[NotInScope] wt-dub`（`WitnessViaFrobenius.agda:325`，rc=42）。
   本节全部验收读数是在含该改动的工作区里量的。
   用户裁决（2026-12-20）：另起一个只带 `Witness.agda` 的修补提交，不改写历史、不改 M4——提交内容单独导出实测已自洽，见 §四十五「提交树自洽性」。

**没做 / 边界 / [待后续]**：

- M4 与 M1 之间不做桥（规范禁止；R8 / R12）。
- M4 的幂定理只对 q = 3、π = √−3 这一条；E2 / E6 / E2-9 只有闭实例（`wvf-norm-E*` / `wvf-trace-E*` / `weil-norm-E*-from-alpha`）。「解 ↔ Z[ω] 元素」的各引理已有，没有并成一条系理。
- M5 停在「Z[ω] 里不存在」：「这类曲线的 π 落在 ℚ(i)」没有形式化（ℚ(i) 没有做成域；整数环 ℤ[i] 是库内既有件 `Foundation/Gaussian`——原文写「库内没有 ℚ(i) 的形式对象」，见上面更正 ④）；「−9ᵏ 在 Z[ω] 里不是平方」在本节登记时只在 Python 镜像里核过事实，没有定理（定理见 §四十五）。
- M5 没有直接用 `NoNormT0Even` 的 ℕ 层主定理 `no-sq-4pow3-odd`（走的是 ℤ 层 `no-norm-t0-even`）。
- M1 的确阶只在 `alpha` 上陈述；GF(81) / GF(243) / GF(729) 的 σⁿ 没有做。
- 「∀ 曲线 tₙ 满足范数恒等式」是 Weil 定理本身，库内没有，M3 / M4 不声称。
- M2 只做两根；没有用求解器（标准库 2.4.1 的 `NaturalCoefficients.Default` 走半环，带减号的形式证不了）。

**债务台账（2026-12-20 用户裁决）**：

- 既有问题 4 项，单独立项，不混进本批：`Algebra/` 下有 2 个直属文件（与 AGENTS.md「无直属文件」不符）；`Logic/Group81.agda` 的闭包含 T6 的 2 个 postulate；
  `Algebra/GF9FrobeniusC4.frob9-is-cube` 与 `GF9.frobenius-cube` 重复；`GF27.agda` 约 397 行一条过期注释。
- Linux 侧复核未做：结构 lint（`check_structure_lint.sh`）、重名门禁的权威实现（`gates.mjs`，math-proof preset）本机都没有；本地只跑了兜底的 `dupscan.py`。
- 下一批锁定三项（用户裁决的优先级）：P0 M5 平方件「−9ᵏ 不是 Z[ω] 的平方」；P1 M4 的 E2 / E6 / E2-9 推广；P1 M1 与 `Logic/Group81.frobPow`、`Algebra/GF9FrobeniusC4.alphaPow` 的桥。
  后两项的可行性没有核过 [未验证·路线推测]——核法：先读两处定义的类型与状态层编码，再在 GF(27) / GF(9) 的元素上对 `frobIter` 逐项比对。
- 不排期：M1 通用确阶（每个不在 GF(3) 里的 x 轨道长恰为 3）、GF(81) / GF(243) 的 σⁿ、∀ 曲线 Weil 定理。

**纪律台账**：「先量后写」没有做到——五个模块的行数、签名数、时间都是写完后量的（过程纪律问题，不是结果质量问题；成果不撤）。下一批先量再写。

**台账登记待 Linux 机（本机没有 `proof_dag`），符号 + 命题先行入册防重复**：登记时按上面「进内核的定理」逐行取（模块 / 符号 / 命题）；`docs/ledger/` 的 YAML 自 2026-10-26 起没有随 PROVEN 各节更新，本节沿用这一做法，没有另写 YAML。

## 四十五、平方件——迹 0 ⟹ x² = −N x；−9ᵏ 在 Z[ω] 里不是平方、在 ℤ[i] 里是平方：`BoundarySquare` 进内核（2026-12-20 登记）

**起因**：用户裁决的下一批 P0（§四十四 债务台账）——把「这类曲线的 π 落在 ℚ(i)」能定理化的那部分做掉。
本节只新增一个模块 `src/Sovereign/Application/Problems/RH/BoundarySquare.agda`（下称 M6）；既有模块一律只引用。
唯一的既有文件改动是 M5（`BoundaryFrobenius.agda`）头注里一句错话的更正（见下面「更正」①），不涉及任何定理。

**先量（写在动手之前）与实测对账**——上一节的纪律台账要求「先量后写」，本批照做：

| 项 | 动手前的估量 | 实测 | 对账 |
|---|---|---|---|
| 行数 | 约 190 ± 40 | 290 | 超上限 26%（估低了：ℤ 上的辅助引理和求解器调用的类型标注比预想多） |
| 顶层签名 | 约 20 | 18（其中 ★ 5 条） | 命中 |
| 冷编译 | 2–3 秒 | 2.23 秒（user 1.98 秒，峰值常驻 744 MB） | 命中 |
| 负对照 | 3 份 | 6 份 | 多做 3 份（偶 / 奇 / ℤ[i] / 迹 0 各一条以上） |
| 闭包 | M4 ∪ M5 ∪ Gaussian（+ Eisenstein / M3 / NoNormT0Even） | 14 个 Sovereign 模块 | 多出 `NoNormT0General` / `NormClassify` / `Mod3Core`——写的过程中改为复用库内既有的 `pow3-pos` 带进来的（见「更正」④） |

**进内核的定理**（M6，290 行，`{-# OPTIONS --rewriting --guardedness #-}`；旗标由 Eisenstein / Gaussian 传染，本模块 0 条规则）：

| 名字 | 陈述 | 用到的既有件 |
|---|---|---|
| `bsq-pow3-add` / `bsq-pow3-sq` / `bsq-pow3-suc` | 3^(a+b) = 3ᵃ·3ᵇ；9ᵏ = 3ᵏ·3ᵏ；∀ e, ∃ n, 3ᵉ = n + 1 | `NoNormT0General.pow3-pos`（非零形） |
| `bsq-sum-zero` / `bsq-shift` | x + y = 0 ⟹ x = −y；x − y = z ⟹ x = z + y | stdlib `Data.Integer.Properties` |
| `bsq-pos≢neg` / `bsq-sq-neg` / `bsq-zero-product` | 非负数不是负数；平方不是负数；ℤ 没有零因子 | M3 `pos*pos` / `neg*neg`；stdlib `*-cancelˡ-≡` |
| ★ `char-poly` | ∀ x ∈ Z[ω]，x² + N(x)·x = tr(x)·x | stdlib 环求解器 |
| ★ `trace-zero-square` | tr(x) = 0 ⟹ x² = −N(x) | M3 `sub-zero` |
| `bsq-im-identity` / `bsq-norm-add` | (a + bω)² 的虚部 = b·(2a − b)；N + (a² − b²) = a·(2a − b) | |
| `bsq-square-root-split` | (a + bω)² = −P ⟹ b = 0，或 tr = 0 且 N = P | |
| ★ `no-square-in-Zomega` | ∀ k，Z[ω] 里没有 ρ 使 ρ² = −9ᵏ（k = 0 即 −1） | ★ M5 `no-trace-zero-Zomega` / `no-trace-zero-n0` |
| ★ `square-in-Zomega-odd` | ∀ k，Z[ω] 里有 ρ 使 ρ² = −3·9ᵏ（见证 π^(2k+1)，π = √−3） | ★ M4 `odd-trace-zero` / `norm-alphaPow` |
| ★ `square-in-Gaussian` | ∀ k，ℤ[i] 里有 ζ 使 ζ² = −9ᵏ（见证 3ᵏ·i） | `Foundation/Gaussian`（ℤ[i]） |

**证法**：迹 0 的 x 满足 x² = −N x（`trace-zero-square`，代入 b = 2a 直接算）。主定理 `no-square-in-Zomega`：设 (a + bω)² = −9ᵏ。
虚部为零给出 b·(2a − b) = 0；ℤ 没有零因子，分两种情形——
① b = 0：a² = −9ᵏ，平方不是负数，矛盾；
② 2a − b = 0：迹为零，实部给出 N(a + bω) = 9ᵏ，而 M5 已证 Z[ω] 里没有这样的元素（k ≥ 1 走 `no-trace-zero-Zomega`，k = 0 走 `no-trace-zero-n0`）。
所以偶扩张 2k 处「x² = −9ᵏ」在 Z[ω] 里无解；同一个 −9ᵏ 在 ℤ[i] 里有解 3ᵏ·i（`square-in-Gaussian`）。
奇扩张 2k + 1 处「x² = −3·9ᵏ」在 Z[ω] 里有解 π^(2k+1)（`square-in-Zomega-odd`）——边界只挡偶扩张，这一条说明「不是平方」的陈述是锋利的。
[直觉·未验证] −3·9ᵏ 在 ℤ[i] 里不是平方（按二平方和定理，3 的指数 2k + 1 是奇数；生成器的有界枚举核过 k = 1 的 −27）：
本模块没有这条定理，缺的是「a² + b² = 3^(2k+1) 无解」。

**验收读数**（`engineering/kernel_checks/`）：

- M6：`exit=0`，自身警告 0；postulate 0 / REWRITE 规则 0 / 洞 0；冷编译 2.23 秒。M6 闭包内 14 个 Sovereign 模块全部 postulate 0 / REWRITE 规则 0。
- `CheckMethodChain.agda`（重生成，703 行）：六个模块 82 条顶层签名逐字重述（M6 18 条）+ Newton 抽象部分在 ℤ 上的 2 条转写；闭读数 70 条（M6 新增 15 条）；闭包见证 9 条（新增 `clos-square` / `clos-square-gauss`）；`ALL_PASS`，`exit=0`，自身警告 0。
- 负对照 21 份全部被拒（原 15 份 + M6 的 6 份：`NegSquareSign` / `NegSquareExp` / `NegOddSquare` / `NegOddWitness` / `NegGaussianExp` / `NegTraceZeroSquare`）：
  每份 rc = 42、恰好一个 error 块、名字是 `UnequalTerms`、NotInScope 0、落在篡改点那一行。六份的错陈述都确实为假（理由写在生成器 `NEG_WHY`，镜像断言在 `check_neg_values`）。
- 闭包实测 16 / 16（`measure_closure.py`，判据 R15 / R16 写在跑之前）：M6 的闭包 221 个节点 / 405 条边，含 M4 / M5 / M3 / `Foundation.Gaussian` / `Foundation.Eisenstein` / `RH.NoNormT0Even` / `RH.NoNormT0General`（R15），不含 M1 / GF27 / GF9（R16）。
- 有界枚举（生成器每次都跑）：−9ᵏ（k = 1 … 4）在方框 \|a\|, \|b\| ≤ ⌊√(2·9ᵏ)⌋ 里没有平方根；同一枚举在奇扩张 k = 0 … 3 处恰好找到两个解 ±π^(2k+1)（正控制）。界为什么够：取范数得 a² − ab + b² = P，(a − b)² ≥ 0 给出 a² + b² ≤ 2P。
- 重名扫描 `dupscan.py`：M6 18 条签名，完全相同 0 条，同名不同型 0 条。生成器回归 `unittest` 5 个 OK。`CheckWitnessAudit` 仍 `ALL_PASS`。

**提交树自洽性**（`git checkout-index` 导出提交内容后单独编译，2026-12-20 实测）：

- 只含本次提交（`Witness.agda` 是提交版）：M4 冷编译 rc=42，`[NotInScope] wt-dub`（`WitnessViaFrobenius.agda:325`）。原因见 §四十四 更正 ⑤——
  M4 依赖的闭式引理在未提交的 `Witness.agda` 里。本次提交按用户定的范围边界（witness 审计批不进）没有带上 `Witness.agda`，
  所以 `9a2c9392` 单独 checkout 仍然编不过 M4 / M6 / `CheckMethodChain`；这一状态由其后的修补提交解除（见下一条）。
- 本次提交 + 工作区版 `Witness.agda`（+64 −8）单独导出：M6 冷编译 rc=0（9 秒）；`CheckMethodChain` exit=0、自身警告 0；
  负对照 21 / 21 被拒；生成器核对 CLEAN；生成器回归 5 个 OK；闭包实测 16 / 16。
- **用户裁决（2026-12-20）**：另起一个修补提交，只带 `Witness.agda`（审计批对它的改动 +64 −8：四条闭式引理、`sat-even` / `sat-odd` / `swap23`、
  去掉文件级 `--rewriting`、头注更正——同一文件的改动拆不开，一并进），不改写历史、不改 M4；审计批其余文件仍不进。
  提交前确认：七个新名字在库内别的模块里都没有定义，重名扫描完全相同的签名 0 条；`Witness.agda` 只依赖 stdlib 与 `RH.NoNormT0Even`（后者无未提交改动）。
  修补提交的提交内容单独导出（`git checkout-index`，冷编译）实测：M4 rc=0（6 秒，自身警告 0）、M6 rc=0、`CheckMethodChain` ALL_PASS、
  负对照 21 / 21 被拒、生成器核对 CLEAN、生成器回归 5 个 OK、RH 链门禁 42 个模块全部 exit=0、闭包实测 16 / 16。
  至此 HEAD 自洽（`7c872477` 单独 checkout 仍不自洽，由本修补提交补上）。

**更正（本批抓到的）**：

- ① **上一节与 M5 头注里的错话**：「库内没有 ℚ(i) 的形式对象」——错。`src/Sovereign/Foundation/Gaussian.agda`（ℤ[i]，198 行，0 postulate）一直在库里；那是没查就下的否定断言（做 P0 盘点时发现）。已改：M5 头注两处（并把「那类曲线的本征值落在 ℚ(i)」标成 `[直觉·未验证]`）与本文件 §四十四 的对应句子。正因如此，P0 不必标 `[待后续]`，直接做成了「ℤ[i] 里是平方 / Z[ω] 里不是平方」的一对定理。
- ② 生成器的自检拦下一个下标错：我把偶扩张读数写成 9^(k+1)，而定理的指标是 9ᵏ——负对照登记的子项在条目里找不到，生成中止（`build_negs` 的「出现次数应为 1」）。改的是读数的下标，定理没有动。
- ③ 正控制拦下一个假断言：我在生成器里写「奇扩张处的解恰 6 个（单位群有 6 个元素）」，断言失败——整环里 x² = c 至多两个解，(ω·r)² ≠ r²。改成「恰 2 个 ±π^(2k+1)」。
- ④ 复用而非另写：库内已有 `NoNormT0General.pow3-pos : pow3 k ≡ 0 → ⊥`（非零形）。M6 需要的是存在形 `∃ n, 3ᵉ = n + 1`；量过它的闭包（`NormClassify` / `Mod3Core` / `NoNormT0Even`，0 postulate）之后，改成从它分情况推出（`bsq-pow3-suc`），不自证一份。
- ⑤ 重名：`pow3-pos` / `shift` 与库内别的模块同名不同型（`dupscan.py` 报出）；辅助引理一律加 `bsq-` 前缀，★ 定理不改名。
- ⑥ 一份负对照一度改成「陈述其实为真、只是证明对不上」的形状（`+9 是不是 ℤ[i] 里的平方`），与跑器头注「每份断言一个错误的陈述」不符——已换成陈述为假的 `NegGaussianExp`（−27 在 ℤ[i] 里不是平方）。

**没做 / 边界**：

- ℚ(i) 没有做成域；没有陈述「ℚ(i) ∩ ℤ[ω] = ℤ」，也没有陈述「本征值是 3ᵏ·i」。做到的是整数环层面：−9ᵏ 在 ℤ[i] 里是平方、在 Z[ω] 里不是平方。
- 「曲线的本征值」在库内没有对象。`trace-zero-square` 只对抽象的 x ∈ Z[ω] 陈述；从「t = 0 曲线」到「x² = −N x」那一步是 Weil 定理，库内没有，M6 不声称。
- `char-poly`（★）是独立陈述的恒等式，主定理的证明没有用它（走的是两条坐标恒等式 `bsq-im-identity` / `bsq-norm-add`）。
- `no-square-in-Zomega` 只覆盖 −9ᵏ。「−N 在 Z[ω] 里是不是平方」的一般判据、以及 −3·9ᵏ 在 ℤ[i] 里是不是平方，都没有定理。
- `--safe` 不可达（传染，同 M4 / M5）。

**台账登记待 Linux 机（本机没有 `proof_dag`）**：按上面「进内核的定理」逐行取（模块 / 符号 / 命题）。

**纪律台账**（2026-12-20 用户裁决）：「先量后写」本批做到——上面「先量」那张表是动手前写的；但行数估低了 26%
（估 190 ± 40，实测 290，超上限），记入纪律台账。下一批（P1a / P1b）仍然先量再写、量完报告、批准后再写；
估行数时把辅助引理与求解器调用的类型标注算进去。

**债务台账（2026-12-20 用户裁决）**：

- 接 `Logic/Group81.frobPow` 的桥不做：`Group81` 的闭包 52 个库内模块，带 T6 的 2 个 postulate 与 4 条 REWRITE 规则。
  陈述本身的一次性探针已过内核（`st27-toGF (frobPow k s) ≡ frobIter (toℕ k) (st27-toGF s)`，rc=0，4.5 秒，峰值 930 MB），
  等 T6 工程债清理之后再做；状态层桥只做不 import `Group81` 的干净版。
- `Witness.agda` 里既有的三个同名不同型的名字（`distribʳ` / `sq3` / `wt`）是旧问题，不是修补提交引入的，单独立项。
- Linux 侧复核仍未做：结构 lint（`Logic/` 下新模块的命名与路径没有经过它）、重名门禁真实现、`proof_dag` 登记。

## 四十六、本征值幂的推广——E2 / E6 / E2-9 的 α 在一切 n 上满足迹递推与范数恒等式；见证与范数恒等式对任意 q 成立：`EigenPowerNorm` 进内核（2026-12-20 登记）

**起因**：用户三项决策之二（P1a）。动手前只读盘点到的库内现状：
`WeilRigidity` 里 E2 / E6 只有 n = 1、E2-9 / E6-9 只有 n = 2 的闭实例（`weil-norm-E2` 等，全是 refl）；
M4（`WitnessViaFrobenius`）的幂定理 `trace-pow` / `norm-pow` 对任意 α ∈ Z[ω] 成立，落到具体曲线的只有 n = 1 的实例（`wvf-norm-E2` / `weil-norm-E2-from-alpha` 等），
「一个具体的 α 在一切 n 上」只做了 E1（π = √−3：`pow-even` / `pow-odd` / `norm-alphaPow`）；M4 的 `weil-norm-from-alpha` / `witnessFromAlpha` 要求范数形如 + (pow3 n)。
本节只新增一个模块 `src/Sovereign/Application/Problems/RH/EigenPowerNorm.agda`（下称 M7）；M4 与其余既有模块一律只引用、不修改。
本模块不新增数学：每一条都是 M4 / M3 的既有定理在具体 α 上的实例，或把「q 是 3 的幂」这个限制摘掉。

**先量与实测对账**（「先量后写」：估量是动手前写进方案、经用户批准的那一组）：

| 项 | 动手前的估量 | 实测 | 对账 |
|---|---|---|---|
| 行数 | 165 ± 30 | 168 | 命中（区间中值附近） |
| 顶层签名 | 14–15 | 17（其中 ★ 7 条） | 批准清单里的 14 条全在；多 3 条闭链 `ep-alpha-E6-sq` / `ep-alpha-E6-cube` / `ep-alpha-E2-sq-unit`（写 §4 时发现三个 α 之间的关系可以零成本进内核，各一行 refl）——**超出批准区间 2 条**，记在下面的纪律台账 |
| 负对照 | 4 份 | 5 份 | 多 1 份（闭链一条） |
| 冷编译 | （方案没有估） | 见下面「验收读数」 | — |
| 闭包 | M4 的闭包 + 自己 | 211 个节点 / 381 条边，Sovereign 模块 9 个 = M4 的 8 个 + 自己（R17） | 命中 |

**进内核的定理**（M7，168 行，`{-# OPTIONS --rewriting --guardedness #-}`；旗标由 Eisenstein / BSD_L3 传染，本模块 0 条规则；辅助引理一律带 `ep-` 前缀）：

| 名字 | 陈述 | 用到的既有件 |
|---|---|---|
| ★ `ep-pow9` | ∀ n，9ⁿ = 3²ⁿ（ℤ 上） | `NoNormPrelude.pow3 / dub / dub-suc`；stdlib `ℤp.pos-*`、`ℕp.*-assoc` |
| ★ `ep-t-rec-trace` | ∀ α n，t-rec (N α) (tr α) n = tr(αⁿ⁺¹)——M4 `trace-pow` 拆掉 `wvf-re` 包装 | M4 `trace-pow` / `wvf-re-inj` |
| `ep-t-rec-E2` / `-E6` / `-E2-9` | E2 / E6（q = 3，首项 `t1-E2` / `t1-E6`）与 E2-9（q = 9，首项 `t2-E2`）的 t-rec 实例 | 上条 |
| `ep-norm-pow3` | N α = 3 ⟹ ∀ n，N(αⁿ) = 3ⁿ | M4 `norm-pow` / `wvf-P-pow3` |
| `ep-norm-pow-E2` / `-E6` | ∀ n，N(α₂ⁿ) = 3ⁿ，N(α₆ⁿ) = 3ⁿ | 上条；M4 `wvf-norm-E2` / `wvf-norm-E6` |
| `ep-norm-pow-E2-9` | ∀ n，N((3 + 3ω)ⁿ) = 9ⁿ = 3²ⁿ | M4 `norm-pow` / `wvf-norm-E2-9`；★ `ep-pow9` |
| ★ `ep-weil-norm-gen` | ∀ α q t s：N α = q、tr α = t、im α = s ⟹ t² + 3s² = 4q（q 任意） | M3 `four-norm` |
| ★ `ep-witness-from-norm` | ∀ α q：N α = q ⟹ ∃ t s，t² + 3s² = 4q（见证 = tr α、im α；q 任意） | M3 `four-norm` |
| ★ `ep-weil-norm-E2` / `-E6` | ∀ n t s：tr(αⁿ) = t、im(αⁿ) = s ⟹ t² + 3s² = 4·3ⁿ（α = α₂ / α₆） | 上两条 + `ep-norm-pow-E2` / `-E6` |
| ★ `ep-weil-norm-E2-9` | ∀ n t s：同上，右边是 4·3²ⁿ（α = 3 + 3ω） | 同上 + `ep-norm-pow-E2-9` |
| `ep-alpha-E6-sq` / `-E6-cube` / `ep-alpha-E2-sq-unit` | (2 + ω)² = 3 + 3ω；(2 + ω)³ = 3 + 6ω = 3·π；(−1 + ω)²·ω = 3 + 3ω（三条都是 refl） | `WeilRigidity.alpha-E*` |

**证法**：没有新证明。`ep-t-rec-trace` 是 M4 `trace-pow` 过一遍 `wvf-re-inj`，三条实例代入 `WeilRigidity` 的 α。
范数一条是 M4 `norm-pow`（N(αⁿ) = (N α)ⁿ）接 M4 `wvf-P-pow3`（3ⁿ = pow3 n）；α = 3 + 3ω 的范数是 9，右边多一步 `ep-pow9`。
`ep-pow9` 对 n 归纳，归纳步是 9·3²ⁿ = 3·(3·3²ⁿ)。范数恒等式与见证都是 M3 `four-norm`（tr² + 3·im² = 4·N）把 t、s 换成 tr α、im α：
M4 的同名定理要求 N α = + (pow3 n)，这里只要求 N α = q。闭链三条是坐标乘法的 refl。

**验收读数**（`engineering/kernel_checks/`）：

- M7：`exit=0`，自身警告 0；postulate 0 / REWRITE 规则 0 / 洞 0；冷编译 2.68 秒（user 1.87 秒，峰值常驻 507 MB；头注更正之前量的，更正只动注释）。
  M7 闭包内 9 个 Sovereign 模块（M2 / M3 / `BSD_L3` / M4 / `Witness` / `WeilRigidity` / `RH.NoNormT0Even` / `Foundation.Eisenstein` + 自己）全部 postulate 0 / REWRITE 规则 0。
- `CheckMethodChain.agda`（重生成，829 行）：七个模块 99 条顶层签名逐字重述（M7 17 条）+ Newton 抽象部分在 ℤ 上的 2 条转写；闭读数 86 条（M7 新增 16 条：9² = 81、
  E2 / E6 / E2-9 的 t-rec 在下标 0 / 1 / 3 处的闭值、αⁿ 的范数、n = 2 的 E2 与 n = 1 的 E2-9 的范数恒等式与见证、两条闭链）；
  闭包见证 10 条（新增 `clos-eigen` = `EP.ep-weil-norm-E2-9`）；`ALL_PASS`，`exit=0`，自身警告 0。
- 负对照 26 份全部被拒（原 21 份 + M7 的 5 份：`NegTRecE2Trace` / `NegPow9Exp` / `NegNormE29Exp` / `NegWitnessE29Norm` / `NegAlphaE6Cube`）：
  每份 rc = 42、恰好一个 error 块、名字是 `UnequalTerms`、NotInScope 0、落在篡改点那一行。五份的错陈述都确实为假（理由写在生成器 `NEG_WHY`，镜像断言在 `check_neg_values`）。
- 闭包实测 17 / 17（`measure_closure.py`，判据 R17 写在跑之前）：M7 的闭包 211 个节点 / 381 条边，Sovereign 模块恰好是 M4 的闭包加自己；M7 不含域元素层（继承 R8）。
- 全套回归（工作区）：`unittest` 282 个 OK（跳过 16）；RH 链门禁 42 个模块全部 exit=0；`CheckWitnessAudit` / `CheckMethodChain` 均 `ALL_PASS`。
- 重名扫描：完全相同的签名 0 条。

**提交树自洽性**（`git checkout-index` 导出暂存内容后单独编译，2026-12-20 实测；导出树里没有 witness 审计批的任何文件）：

- M7 冷编译 rc=0：闭包全冷（导出树里没有本库接口）5.8 秒；只编 M7 自己 1.78 秒（user 1.51 秒，峰值常驻 503 MB）；自身警告 0。
- 同一闭包里的 M4 / M6：rc=0。`CheckMethodChain` exit=0、自身警告 0、`ALL_PASS`；负对照 26 / 26 被拒（每份 rc = 42、error 块 1 个、NotInScope 0、
  首个 `UnequalTerms` 在第 37 行 = 篡改点）；生成器核对 CLEAN（条目 86、负对照 26）；生成器回归 5 个 OK；闭包实测 17 / 17；
  RH 链门禁全部 exit=0、零 postulate / hole；导出树里的全套 `unittest` 259 个 OK（跳过 16；比工作区少的 23 个属于审计批的三个未提交测试文件）。
- `CheckWitnessAudit.agda` 属于 witness 审计批、未提交，不在导出树里——那一份检查件只有上面「工作区」一行里的读数。

**更正（本批抓到的）**：

- ① **头注写多了**：M7 头注初稿写「M4 的幂定理……落地到曲线的实例只做了 E1」。提交前逐条核对 M4 的签名，发现不对——M4 里有 E2 / E6 / E2-9 的 n = 1 实例
  （`wvf-norm-E2` / `wvf-trace-E2` / `wvf-im-E2` 与 `weil-norm-E2-from-alpha` 等）；M4 里「一个具体的 α 在一切 n 上」只做了 E1 才是准确的。已改成准确的说法（只动注释，重编 rc=0）。
  这正是 AGENTS.md「散文断言规则」要防的那类错：断言比代码说得多。
- ② 生成器一条读数把 `t ℤm.* t` 敲成了 `t ℤm.* t ℤm.* t`（`chk-ep-witness-E2-9`）：编译检查件之前对着模块签名核读数时发现并改掉，没有进过内核。

**没做 / 边界**：

- αⁿ 的闭式没有做（E1 有 `M4.pow-even` / `pow-odd`；E2 / E6 / E2-9 没有对应的）。「tₙ / sₙ 满足 Hasse 界」也没有做。
- 「曲线的 Frobenius 本征值」在库内没有对象；「这三条曲线的本征值就是 WeilRigidity 里的这些 α」是 `[直觉·未验证]`——M7 只对这些 α 陈述，不声称任何曲线的结论。
- E6-9 没有单独条目：`WeilRigidity` 里 `alpha-E6-9` 与 `alpha-E2-9` 是同一个元素 eis (+ 3) (+ 3)，`ep-alpha-E6-sq` 给出它就是 α₆²。E1-9（实分裂，α = −3）没有做。
- 域元素层（M1 / GF27 / GF9）与本征值层之间仍然没有桥——P1b 只做状态层 / GF(9) 层的桥，不接 M4。
- `--safe` 不可达（传染，同 M4 / M5 / M6）。

**台账登记待 Linux 机（本机没有 `proof_dag`）**：按上面「进内核的定理」逐行取（模块 / 符号 / 命题）。

**纪律台账**（2026-12-20）：「先量后写」本批做到——行数、负对照份数、闭包三项与动手前的估量对上；签名数超出批准的 14–15 条 2 条
（清单外加了 3 条闭链 refl）。这 3 条是写的过程中自己加的，没有先报；留还是删由用户定（删掉不影响其余 14 条，
生成器里的两条读数 `chk-ep-E6-cube` / `chk-ep-E2-sq-unit`、闭包见证不受影响，负对照要少 1 份 `NegAlphaE6Cube`）。

**债务台账**：§四十五 的三条（接 `Group81.frobPow` 的桥不做；`Witness.agda` 既有的三个同名不同型名字；Linux 侧复核）仍然有效，本批没有新增。

**裁决后的修正（2026-12-20，用户裁决：清单外的 3 条闭链删）**：

- 删掉 `ep-alpha-E6-sq` / `ep-alpha-E6-cube` / `ep-alpha-E2-sq-unit` 与 §5：它们不在批准清单（14–15 条签名）里，是我写的过程中自己加的。
  用户的话：「不删会让『签名超出批准区间』成为常态借口」。M7 回到批准清单的 14 条签名（★ 7 条不变），153 行。
- 随之删掉：检查件里的两条读数 `chk-ep-E6-cube` / `chk-ep-E2-sq-unit` 与负对照 `NegAlphaE6Cube`；生成器的 `MODULES` / `GUARDS` / 读数 /
  `NEGATIVES` / `NEG_WHY` / `check_neg_values` 与生成器回归的计数同步。头注里原来靠 `ep-alpha-E6-sq` 撑着的那句，改成只陈述定义事实
  （`alpha-E6-9` 与 `alpha-E2-9` 的定义相同，都是 `eis (+ 3) (+ 3)`）；「三个 α 之间的关系」改列为没有定理。
- 顺手更正头注一处错话：原写「辅助引理一律带 ep- 前缀，★ 定理不带前缀」——★ 定理其实都带前缀（`ep-pow9` 等），那一句是从 M6 的头注照抄没改。
- 现在读数：M7 `exit=0`、自身警告 0、postulate / REWRITE / 洞 0，只编自己 1.70 秒 / 509 MB；`CheckMethodChain.agda`（926 行）九个模块 106 条签名逐字重述
  （M7 14 条）+ 2 条转写、闭读数 97 条、闭包见证 12 条、`ALL_PASS`；负对照 30 份全部被拒；闭包实测 20 / 20（M7 的闭包不变：9 个库内模块 = M4 的闭包 + 自己）；
  重名扫描完全相同的签名 0 条。
- 全套回归（工作区）：`unittest` 282 个 OK（跳过 16）；RH 链门禁 42 个模块全部 exit=0；`CheckWitnessAudit` / `CheckMethodChain` 均 `ALL_PASS`。
- 提交内容单独导出后的读数（`git checkout-index`，冷编译；导出树里没有 witness 审计批的任何文件）：M7 闭包全冷 8.2 秒 / 1.14 GB（9 个库内模块全部现编），
  只编自己 2.45 秒 / 503 MB，自身警告 0；同一闭包里的 M4 / M6 rc=0；`CheckMethodChain` exit=0、自身警告 0、`ALL_PASS`；负对照 30 / 30 被拒；
  生成器核对 CLEAN（条目 97、负对照 30）；生成器回归 5 个 OK；闭包实测 20 / 20；RH 链门禁全部 exit=0；导出树里的全套 `unittest` 259 个 OK（跳过 16）。
- 这次导出树里的检查件与负对照是先把两座桥编热（接口写盘）之后才跑的——冷树下的读数与对照实验见 §四十七「补报」。

## 四十七、M1 的两座桥——GF(9)：σⁿ 落到 C₄ 上，偶数次恒等、奇数次取逆；状态层：`frob27-iter` 经 `st27-toGF` 就是 `frobIter`，周期 3：`FrobIterC4` / `FrobIterBridge27` 进内核（2026-12-20 登记）

**起因**：用户三项决策之三（P1b）。M1（`FrobeniusIter`）此前是孤岛：域元素层的迭代 σⁿ 与库里既有的两件「单步」件互不 import——
`Algebra/GF9FrobeniusC4`（C₄ 的幂表 `alphaPow`、取逆 `inv4`、σ 在 C₄ 上逐元素等于取逆 `frob9-c4-action`、`x·σ(x) = 1` `frob9-c4-inverse`）
与 `Logic/Transition27`（状态层的单步 `frob27`，以及 `frob27³`）。本节新增两个模块，既有模块一律只引用、不修改：
- M8 `src/Sovereign/Algebra/FieldTower/FrobIterC4.agda`（GF(9) 桥，与 M1 同目录）；
- M9 `src/Sovereign/Logic/FrobIterBridge27.agda`（状态层的干净桥；**不 import `Group81`**）。

**不做**（用户裁决）：接 `Logic/Group81.frobPow` 的桥——债务见 §四十五。

**先量与实测对账**（估量是动手前用 /tmp 探针实测后报给用户的，写进仓库之前报）：

| 项 | 动手前的估量 | 实测 | 对账 |
|---|---|---|---|
| 行数 | 约 120（两个模块各约 60，其中头注 30 / 35） | 174（92 + 82；头注 33 / 36，其余 58 / 45） | **超 45%**——头注估对了，代码部分估低了近一倍：探针草稿就在手边，报估量时却没有先量它的行数（草稿去掉头注是 47 + 35 行）。记入下面的纪律台账 |
| 顶层签名 | 6 + 4 = 10 | 10（其中 ★ 4 条：`c4-even` / `c4-odd` / `frob27-iter-toGF` / `frob27-iter-period`） | 命中 |
| 负对照 | 3 + 2 = 5 | 5 | 命中 |
| 冷编译 | 探针 2.0 秒 / 509 MB；2.7 秒 / 741 MB（复用 `TransInv27` 之后） | 见下面「验收读数」 | — |
| 闭包 | GF(9) 桥 = M1 ∪ `GF9FrobeniusC4`；状态层桥不含 `Group81` / T6 | 6 个 / 23 个 Sovereign 模块，全部 0 postulate / 0 条 REWRITE 规则；不含 `Group81`（R18 / R19） | 命中。状态层桥比我最初草稿的 11 个模块多：改成复用 `TransInv27.st27-toGF-inj` 带进来的（见「更正」①） |

**进内核的定理**（M8 92 行 / M9 82 行；都是 `--rewriting` 旗标由依赖传染、自身 0 条规则；名字一律带前缀，★ 也带）：

| 模块 | 名字 | 陈述 | 用到的既有件 |
|---|---|---|---|
| M8 | `c4-alphaPow-pow` | ∀ k ∈ Fin 4，`alphaPow k` 就是 α 的自然数幂 `gf9-pow α k` | `GF9.gf9-pow` / `*gf9-assoc` / `*gf9-identityʳ` |
| M8 | ★ `c4-even` | ∀ m k，σ^(2m) 在 C₄ 上是恒等：`frobIter9 (m + m) (alphaPow k) ≡ alphaPow k` | M1 `frobIter9-period` |
| M8 | ★ `c4-odd` | ∀ m k，σ^(2m+1) 在 C₄ 上是取逆：`frobIter9 (suc (m + m)) (alphaPow k) ≡ alphaPow (inv4 k)` | ★ `c4-even` + `GF9FrobeniusC4.frob9-c4-action` |
| M8 | `c4-sigma` | n = 1 时与 `frob9-c4-action` 逐字一致（桥的两头说的是同一件事） | `frob9-c4-action` |
| M8 | `c4-odd-inverse` / `c4-even-square` | x ∈ C₄：x·σ^(2m+1)(x) = 1；x·σ^(2m)(x) = x·x | ★ `c4-odd` / `c4-even` + `frob9-c4-inverse` |
| M9 | `frob27-iter` | 状态层的 n 次 Frobenius（迭代 `Transition27.frob27`） | `Transition27.frob27` |
| M9 | ★ `frob27-iter-toGF` | ∀ n s，`st27-toGF (frob27-iter n s) ≡ frobIter n (st27-toGF s)` | `Transition27.frob27-toGF`；M1 `frobIter` |
| M9 | `frob27-iter-add` | `frob27-iter (m + n) s ≡ frob27-iter m (frob27-iter n s)`（状态层自己归纳，不经桥） | |
| M9 | ★ `frob27-iter-period` | `frob27-iter (n + 3) s ≡ frob27-iter n s`——经桥继承 M1 的周期 3 | ★ `frob27-iter-toGF` + M1 `frobIter-period-add` + `TransInv27.st27-toGF-inj` |

**证法**：M8 的 `c4-even` 对 m 归纳，每一步用 M1 的周期 2；`c4-odd` 是 `c4-even` 外面套一层 σ 再接既有的 `frob9-c4-action`。
M9 的桥对 n 归纳：`frob27-iter (suc n) s = frob27 (frob27-iter n s)`，用既有的 `frob27-toGF` 把 `frob27` 换成域元素层的 `frobenius`。
周期推论把两边的 `st27-toGF` 用桥换掉，剩下 M1 的 `frobIter-period-add`，再用既有的单射 `st27-toGF-inj` 去掉 `st27-toGF`。
两座桥都不新增数学：每一条都是既有单步件的结论按 n 迭代，或把 M1 的定理搬到另一层。
探针记录（不入库）：`frob27-iter-period` 不走桥也有一行证明——`trans (frob27-iter-add n 3 s) (cong (frob27-iter n) (frob27³ s))`，
2026-12-20 在一次性探针里过内核 rc=0。模块里保留走桥的证明，那一行没有进库。

**验收读数**（`engineering/kernel_checks/`）：

- M8 / M9：都是 `exit=0`，自身警告 0；postulate 0 / REWRITE 规则 0 / 洞 0。
- `CheckMethodChain.agda`（重生成，941 行）：九个模块 109 条顶层签名逐字重述（M8 6 条、M9 4 条）+ Newton 抽象部分在 ℤ 上的 2 条转写；
  闭读数 99 条（新增 13 条：C₄ 的幂表、σ² 与 σ³ 在 α 上的闭值、`frobIter9 1` 与 `frob9-c4-action` 的一致、代数形式两条；
  状态层迭代在 `gfTo-st27 G27.alpha` 上的桥、闭值、周期、复合、一步）；闭包见证 12 条（新增 `clos-c4` = `C4B.c4-odd`、`clos-state` = `FB.frob27-iter-toGF`）；
  `ALL_PASS`，`exit=0`，自身警告 0。
- 负对照 31 份全部被拒（原 26 份 + 5 份：`NegC4Even` / `NegC4Odd` / `NegC4OddInverse` / `NegS27Bridge` / `NegS27Period`）：
  每份 rc = 42、恰好一个 error 块、名字是 `UnequalTerms`、NotInScope 0、落在篡改点那一行（读数模块头多了 6 行 import，篡改点从第 37 行移到第 43 行）。
  五份的错陈述都确实为假（理由写在生成器 `NEG_WHY`，镜像断言在 `check_neg_values`）。
- 闭包实测 20 / 20（`measure_closure.py`，判据 R18–R20 写在跑之前）：M8 的闭包 191 个节点 / 342 条边、6 个 Sovereign 模块；
  M9 的闭包 265 个节点 / 494 条边、23 个 Sovereign 模块；两者的 Sovereign 模块全部 0 postulate / 0 条 REWRITE 规则（R18 / R19，读源文件核）；
  M9 的闭包不含 `Logic.Group81`；两座桥都不接本征值层，且是单向的——M1 / M4 / M7 的闭包不含 M8 / M9（R20）。
- 重名扫描：M8 / M9 共 10 条签名，与库内 1188 个 `.agda` 文件完全相同的 0 条。
- 生成器：镜像新增 C₄ 幂表 / `inv4` / 状态层 Frobenius，全枚举核对（C₄ 的四个元素 × n ≤ 7 的奇偶作用；全部 27 个状态 × n ≤ 5 的桥与周期）；
  生成器回归 `unittest` 5 个 OK。
- 全套回归（工作区）：`unittest` 282 个 OK（跳过 16；第一次跑有 1 个失败，见「更正」⑦，恢复可执行位后重跑）；RH 链门禁 42 个模块全部 exit=0；
  `CheckWitnessAudit` / `CheckMethodChain` 均 `ALL_PASS`。

**提交树自洽性**（`git checkout-index` 导出暂存内容后单独编译，2026-12-20 实测；导出树里没有 witness 审计批的任何文件）：

- 冷编译 rc=0、自身警告 0。M8：闭包全冷 3.3 秒 / 632 MB（6 个库内模块全部现编），只编自己 1.65 秒 / 493 MB。
  M9：闭包全冷 48.1 秒 / 1.58 GB（19 个库内模块现编，另 4 个已随 M8 编过；重头是 `TransInv27` 带进来的模块，见「更正」①），只编自己 2.65 秒 / 686 MB。
- 被桥接的 M1 / `Transition27` / `State27` 与本征值层的 M7：rc=0。`CheckMethodChain` exit=0、自身警告 0、`ALL_PASS`；负对照 31 / 31 被拒；
  生成器核对 CLEAN（条目 99、负对照 31）；生成器回归 5 个 OK；闭包实测 20 / 20；RH 链门禁全部 exit=0、零 postulate / hole；
  导出树里的全套 `unittest` 259 个 OK（跳过 16；比工作区少的 23 个属于审计批的三个未提交测试文件）。
- `CheckWitnessAudit.agda` 属于 witness 审计批、未提交，不在导出树里——那一份检查件只有上面「工作区」一行里的读数。

**更正（本批抓到的）**：

- ① **草稿里重复实现了库内已有的引理**：探针草稿自己写了一条 `st27-toGF` 单射（三行）。写进仓库之前按「写新件前三步前置」全库检索，
  发现 `Logic/TransInv27.agda` 已有 `st27-toGF-inj`——删掉草稿那条，改成复用。代价是状态层桥的闭包从 11 个模块变成 23 个
  （仍 0 postulate / 0 条规则，不含 `Group81`），闭包全冷编译 48 秒、峰值 1.6 GB——多出来的是 `TransInv27` 经 `Logic.Rel27Count` 带进的
  `LinearAlgebra.TensorRank*` / `Matrix2` / `StrassenGF3` / `Synthesis.NumberTheory.HammingMetric` 等 12 个模块。
  按「库内已有的件先复用、不另写一份」的规矩选了复用；如果更想要小闭包，改回模块内三行自证即可（那一版探针过过内核，闭包 11 个模块；
  它的闭包全冷编译时间没有量），留用户定。
- ② **草稿头注里一句错话没有写进去**：准备写「状态层没有加法与乘法」，核对后发现不对——加法在 `TransInv27`（`add27`），
  `frob27` 对加法的线性在 `FrobInv27`（`frob27-add`）。改写成「这些件本模块都没有搬成按自然数迭代的版本」。
- ③ 生成器读数里把状态 `S27.gfTo-st27 G27.alpha` 当实参用、没加括号，检查件编译报 `UnequalTypes`（被拆成两个实参）；给字面量整体加括号后 `ALL_PASS`。
  坑清单里早有这一条（实参位置上的函数应用加括号）。
- ④ GF(9) 桥的探针第一版有两处编不过：`Fin` 的 `zero` / `suc` 没有 import（`ConstructorPatternInWrongDatatype`）；`c4-odd-inverse` 少接一步
  `sym (frob9-c4-action k)`（`UnequalTerms`）。都在探针阶段改掉，没有进仓库。
- ⑤ 生成器在 `--write-neg` 那一次会先报一个随即被写掉的 `NEG_SET_MISMATCH`（集合比对写在了写文件之前）——把比对挪到写之后。
- ⑥ 生成器头注里「五个模块」的说法从 M6 起就没更新过——改成「九个模块」。
- ⑦ **补丁脚本丢了可执行位**：打补丁的脚本用「写临时文件再改名」的方式保存，`measure_closure.py` 从 755 变成 644。
  生成器回归测试 `test_5`（跑器与闭包脚本必须可执行）在全套 `unittest` 里把它拦下；`chmod 755` 恢复后 5 个 OK，与 HEAD 相比没有权限位变化。

**没做 / 边界**：

- 接 `Group81.frobPow` 的桥不做（用户裁决，债务见 §四十五）；`frob27-iter` 与 `frobPow` 的一致性没有定理。
- 状态层的加法与 `frob27` 对它的线性（`TransInv27.add27`、`FrobInv27.frob27-add`）没有「按自然数迭代」的版本；M1 的保加法 / 保乘法
  （`frobIter-add` / `frobIter-mul`）因此没有状态层的对应件。
- M8 只对 C₄ 的四个元素陈述；GF(9) 一般元素上 σⁿ 的性质都在 M1，M8 不重复。
- M1 自己的头注仍写「与 `Logic.Group81.frobPow`、`Algebra.GF9FrobeniusC4.alphaPow` 之间本模块不提供桥」——仍然准确（桥在 M8 / M9，M1 不 import 它们）；
  为了不重编 M1 的全部依赖者，没有去改 M1 的头注指向新桥。
- M1 与 M4 之间仍然没有桥（规范 v7.0 §2.3 禁止；R8 / R12 / R20 实测）。
- `Logic/FrobIterBridge27.agda` 的命名与路径没有过结构 lint（本机没有 math-proof preset）。
- `--safe` 不可达（传染）。

**台账登记待 Linux 机（本机没有 `proof_dag`）**：按上面「进内核的定理」逐行取（模块 / 符号 / 命题）。

**纪律台账**（2026-12-20）：「先量后写」本批做到了流程（探针 → 报估量 → 入库），但行数估低 45%：报估量时没有量手边草稿的行数，
头注与代码各估各的、代码那一半凭印象。以后报行数估量前先量草稿（`wc -l`），估量里写明草稿行数加预计的头注行数。

**债务台账**：§四十五 的三条仍然有效，本批没有新增。

**用户裁决（2026-12-20，两项待定事项）**：

- P1a 清单外的 3 条闭链：**删**。已在 §四十六「裁决后的修正」里执行。
- 状态层桥的单射：**保持复用** `Logic.TransInv27.st27-toGF-inj`（现状）。闭包 23 个库内模块、闭包全冷 48 秒 / 峰值 1.6 GB 作为已知事实记账，不是缺陷；
  将来编译时间成为门禁阻塞时再评估。

**验收口径（用户 2026-12-20 立死；后续任何「证明了 X」的宣称都按此验收）**：

1. 「证明了 X」必须能回答：X 的 Agda 签名在哪个模块、哪一行；`exit=0`；负控制是否转红；闭包实测是否含被桥接的对象——缺一不算。
2. 只存在于 PROVEN / 注释 / README 里的断言 = 未完成（`disc-match` 在 M3 之前就是这样）。
3. 导出树验证是硬要求：「工作区里能编」不等于「提交树能编」（`7c872477` 的 HEAD 不自洽是教训）。
4. 闭包实测是硬要求：「桥」必须有 import 图上可达的证据，不能只是叙事上说连起来了。

同日用户还定了：这条线**不推送**（等 Linux 侧结构 lint 与重名门禁真实现复核）、**不启动新的数学模块**（下一批等明确需求，
例如 T6 工程债清理之后再做接 `Group81` 的桥）。

**已知事实（不是债务；用户 2026-12-20 裁决保持）**：`Logic/FrobIterBridge27` 复用 `Logic/TransInv27.st27-toGF-inj`——闭包 23 个库内模块，
闭包全冷编译 48.1 秒、峰值常驻 1.58 GB（本节「提交树自洽性」的读数；重头是 `TransInv27` 经 `Logic.Rel27Count` 带进的模块）。
将来编译时间成为门禁阻塞时再评估。

**补报（2026-12-20；做「裁决后的修正」的导出树验证时才发现——报上面 48 秒时漏了这一层）：冷树下负对照跑不动，是 P1b 引入的**：

- 跑器 `run_neg_controls.py` 与 `run_checks.sh` 都带 `--no-write-interfaces`。在没有本库接口的冷树上，这个旗标让 Agda 没有接口可读回，
  同一个模块每经一条 import 路径就重编一遍；`TransInv27` → `Logic.Rel27Count` 这一支的 import 图菱形很多，于是组合爆炸。
- 实测（全新冷树，跑器同款参数）：第一份负对照 `NegC4Even` 把库内模块编了 119 遍（`Mod3Core` 9 遍，`Matrix2` / `StrassenGF3` 各 12 遍……），
  212 秒时中止、常驻内存 6.09 GB（堆上限 6 GB），没有跑完；`CheckMethodChain` 在冷树上是 226 秒（工作区里 3 秒）。
- 对照实验（同一类冷树）：同一份负对照、只是允许写接口——每个模块编一遍，48.9 秒 / 1.67 GB，正常被拒；
  只去掉读数模块头里 `import … FrobIterBridge27` 一行——4.9 秒 / 753 MB；两座桥的 import 都去掉（相当于 P1b 之前的形状）——3.9 秒 / 476 MB。
- 接口新鲜时（先直接编译过这些模块）没有这个问题：检查件 3–4 秒，每份负对照约 3 秒。此前每次导出树验证都先把桥编过，所以没暴露。
- 缓解办法没有做（跑器的行为不改，等用户定）：① 跑器 / `run_checks.sh` 先把接口编热，或去掉 `--no-write-interfaces`；
  ② 两座桥的 import 只进 5 份桥的负对照的头，不进其余 25 份；③ 状态层桥改成模块内自证单射（闭包 11 个模块，就没有 `Rel27Count` 那一支）。
  上面「将来编译时间成为门禁阻塞时再评估」的前提，在冷树下已经成立。
