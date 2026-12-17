# probe-tryte729 — 6-trit Tryte 的 4+2 拆分、三叉前缀树与 21-trit 字的字段边界（2026-12-17）

**范围**：本库 6-trit Tryte（3⁶ = 729）的**编码与寻址结构**——729 = 81 × 9 的 4+2 拆分、进位链、3 → 9 → 27 → 81 的三叉前缀树、
与 `State27`（前三层）和 `Fin 81`（叶子）的桥；以及 21-trit 字按 6 + 6 + 6 + 3 切成字段。只做编码结构，不带任何语义。
Trit 取 `Base.Trit`，标准三进制 {0,1,2}。没有宣称任何数学增量。

## 先说清楚的四件事（边界）

1. **与 TriRV 的关系是事实陈述，不是前提**。TriRV（`/Users/zesheng/ai-lab/trirv`，HEAD `b6c0e62`）的字是 45 trit = 9 个 5-trit tryte，
   指令 20 trit，决策记录不采用 21-trit 字与 6-trit tryte（`cc/cc_backend.py` 的 `WORD_TRYTES = 9`、`cc/musl.c`、README、
   `docs/DECISIONS.md`、`isa/isa.py`）。所以这里的 6-trit 单元与 21 = 6 + 6 + 6 + 3 的字段边界**不是 TriRV 的 ABI**。
   用户 2026-12-17 裁定：它怎么定义字不改变这里的定理。`TryteIsaField` 是本库自己的编码结构，不声称是任何机器的字长或 ABI；
   工单里「RV-T 21-trit word」的说法不作为前提。
2. **`Trie n` 每个深度只有满树这一种取值**（`TernaryTrie4.trie-unique`：`trie-node` 要求三棵子树同深，构造出来的只能是满树）。
   所以路径查找不会失败，前缀的唯一 / 分离是**对路径的编码证的**（`path-code-injective`、`prefix-separate`），不是对 Trie 值证的；
   Trie 值上也做不出负控制（没有两个不同的闭项）。
3. **枚举表与归纳证明的关系**：`Tryte729Table` 的 `split-trite`（4+2）与 `pair27-trite`（3+3）是对 729 个 Tryte 逐个归约的枚举证明；
   `TernaryTrie4` 的 `lin-split` 与 `code-split-*` 是同两条规律对任意长度归纳的证明，但说法取在 `p ++ r` 的拼接形状上——**不替代**枚举表。
   `TryteIsaFieldTable` 的 `inc27-toℕ` 是 27 个控制数字串的全枚举；21-trit 字没有整字枚举表（3²¹ ≈ 1.05×10¹⁰），
   字级结论都是对任意字证的（`fields-join21`、`word-split-join`、`fields-inc₁` …）。
4. **整字的 `Fin (3^21)`：类型可用，取值不可用**（探针实测，见下面「探针」一节）。`TryteIsaField` §6 照给了整字的 `Fin (3^21)` 编码
   与往返（只证不取值）；字的编码平时用四个字段编码的四元组，因为每个字段的编码都能在内核里直接取值。

## 模块与实测（2026-12-17，macOS 16 GB，Agda 2.9.0-nightly，`--no-write-interfaces`，`+RTS -M6g`）

编译读数的内存按 GB = 10⁹ 字节计。测的时候机器 swap 占用约 8 GB（常驻的其他进程占了大部分内存），这些时间是「有内存压力时的读数」，不是这台机器的最佳值。

| 件 | 内容 | 实测 |
|---|---|---|
| `src/Sovereign/Logic/Tryte729Split.agda` | 355 行，64 条顶层签名。`State9` / `State81`、`lin9` / `lin81`、`vec→fin` / `fin→vec`（任意长度 Trit 串 ↔ `Fin (3^n)`，往返）、`split729` / `join729`（`Fin 729 ↔ State81 × State9`，往返）、`Tryte₆` 的 4+2 切分、进位链 `incT` / `ripple` / `inc9` / `inc81` / `inc-split` / `inc729` / `incTryte`；与 `T6Vec` 的接口 `vec→T6` / `T6→vec`（往返）、`trite→T6-pair`（与 `BridgeT6State27` 的拆分一致） | `rc=0`，1.92 s，峰值 0.64 GB，自身警告 0 |
| `src/Sovereign/Logic/Tryte729Table.agda` | 3068 行，7 条签名，机器生成。6 个穷尽枚举块（`split-trite` 729、`inc9-toℕ` 9、`inc81-toℕ` 81、`inc729-toℕ` 729、`incTryte-inc729` 729、`pair27-trite` 729）+ 推论 `inc729-toℕᶠ`（对每个 `Fin 729`） | `rc=0`，27.75 s，峰值 1.84 GB，自身警告 0 |
| `src/Sovereign/Logic/TernaryTrie4.agda` | 342 行，53 条签名（含 2 个构造子）。`Trie`（`trie-leaf` / `trie-node`）、`fullTrie`、`trie-step` / `trie-walk`、`trie-walk-full`、`trie-unique`；`code₁..₄`（各层 ↔ `Fin 3 / 9 / 27 / 81`）；`lin-split`、`code-compose-ℕ`、`≡-combine`、`code-split-1+1 / 2+1 / 3+1 / 1+3 / 3+3 / 4+2`；`lin-bound`、`prefix-lower` / `prefix-upper` / `prefix-cover`、`prefix-separate`；`toState27` / `toPath3`、`code₃-st27`、`level₄`、`st81-code-trie`、`bracketings-agree` | `rc=0`，2.23 s，峰值 0.67 GB，自身警告 0 |
| `src/Sovereign/Logic/TryteIsaField.agda` | 295 行，48 条签名。字 ↔ 四个字段（`fields` / `join21`，往返）、字 ↔ 字段编码（`FieldCodes`，双射）、字 ↔ 三个「首 × 赞」+ 控制（`WordSplit`，往返）、单个字段加 1（`inc₁` / `inc₂` / `inc₃` / `incCtrl`；`fields-inc₁` … 字段互不干扰）、`lin21-split` / `lin21-fields`（整字位置读数 = 各字段读数按宽度合成）、§6 整字的 `Fin (3^21)` 编码（`word→fin` / `fin→word` 往返、`toℕ-word→fin`） | `rc=0`，2.42 s，峰值 0.74 GB，自身警告 0 |
| `src/Sovereign/Logic/TryteIsaFieldTable.agda` | 142 行，23 条签名，机器生成。`inc27-toℕ`（27 个控制数字串全枚举）+ 推论 `inc27-toℕᶠ`、`inc27-vec`；`field-codeᵢ-incⱼ` 16 条（哪个字段加了 1，只有哪个字段的编码变）；`inc₁-toℕ` … `incCtrl-toℕ` 4 条 | `rc=0`，28.47 s，峰值 1.88 GB，自身警告 0 |
| `engineering/kernel_checks/CheckTryte729Split.agda` | 495 行，机器生成：71 条引用（类型逐字取自模块源文件）+ 79 个内核归约实例 | `rc=0`，28.21 s，峰值 1.90 GB，自身警告 0；门禁 28 s |
| `engineering/kernel_checks/CheckTernaryTrie4.agda` | 301 行，机器生成：53 条引用 + 31 个实例 | `rc=0`，2.32 s，峰值 0.73 GB，自身警告 0；门禁 3 s |
| `engineering/kernel_checks/CheckTryteIsaField.agda` | 361 行，机器生成：76 条引用（53 + 23）+ 29 个实例（字段码 100、242、728、控制 19 的一个字；没有整字取值的实例） | `rc=0`，56.38 s，峰值 3.31 GB，自身警告 0；门禁 56 s |
| `neg/`（22 份）+ `neg_control.sh` | 10 份 `NegTryte729*` + 6 份 `NegTrie4*` + 6 份 `NegField*`，全部 `[UnequalTerms]`×1、`NotInScope`=0、报错位置在 `= refl` 行 | 整批 51 s，`NEG_CONTROLS_ALL_REJECTED` |
| `gen_tryte729.py` | Python 镜像对账（往返 1,093 个 Trit 串；E2–E6；1,913 次断言组）+ 生成表 / 检查件 / 负控制 | 0.0 s |
| `gen_trie4.py` | Python 镜像对账（长度 ≤ 6 的全部路径上 C1–C10）+ 生成检查件 / 负控制 | 0.6 s，682,986 次断言 |
| `gen_trytefield.py` | Python 镜像对账（3,749 个结构化样本字上 F1–F5；`inc27` 在全部 `Fin 27` 上）+ 生成表 / 检查件 / 负控制 | 0.2 s |
| `feas_probe.py` | 探针（见下）。仓库里这份只做过一次冒烟（C 系列 `rc=0`，15.7 s——当时 swap 已满） | — |

五个模块都是 0 postulate / 0 洞 / 0 REWRITE 规则 / 0 with（静态审计，三个检查件与 22 份控制件同样全 0）。
门禁：`run_checks.sh CheckTryte729Split CheckTernaryTrie4 CheckTryteIsaField` → `ALL_PASS`（3 / 3，自身警告/错误都是 0）。最终文件上那一遍是 14:03:05–14:04:32（87 秒），当时 swap 占用约 9.9 GB；13:58 那一遍（模块头最后几行重排之前）也是 `ALL_PASS`。

单模块时间都含导入闭包，没有单独拆出来计时（`Tryte729Split` 整模块 1.92 s，可当作闭包耗时的上界）。
`CheckTryteIsaField` 的 3.31 GB 是两个穷尽枚举表（`Tryte729Table`、`TryteIsaFieldTable`）加 `TernaryTrie4` 一起在内存里的读数。

## 探针：`Fin (3^k)` 在内核里能走多远（`feas_probe.py`）

模块头原先想写「ℕ 是一进制，所以 `Fin (3^21)` 做不了」。先量后写，量出来的结论比原来的说法窄，而且方向不同：

| 件 | k | 结果 | 墙钟 | 峰值常驻（GiB） |
|---|---|---|---|---|
| A：`f : Fin (3^k) → Fin <数字>`（类型转换检查） | 12 / 14 / 15 / 16 / 17 / 19 / 21 | 全部 `rc=0` | 1.6–1.7 s | 0.47 |
| C：`f : Fin (3^k) → Fin (3^k)`（只是提到） | 21 | `rc=0` | 1.6 s | 0.47 |
| D：`toℕ (vf k <全 2>) ≡ 3^k − 1`（探针里按 `combine` 写的编码） | 10 / 13 / 16 | ok / ok / **heap overflow** | 1.7 / 4.3 / 77 s | 0.51 / 1.20 / — |
| E：`toℕ (vec→fin k <全 2>) ≡ 3^k − 1`（库里的 `vec→fin`） | 12 / 13 / 14 | 全部 ok | 3.0 / 4.5 / 10.4 s | 0.82 / 1.31 / 3.34 |

这组读数是 13:31–13:36 量的，当时 swap 占用约 8 GB（同一份 C 件在 13:59 swap 用到 10 GB 时是 15.7 秒 / 1.79 GiB——内存吃紧时读数差一个量级，
所以哪一次量的要写明）。

读法：**类型不是瓶颈**——`Fin (3^21)` 以及它和数字 10460353203 之间的转换检查 1.6 秒就过；**取值是瓶颈**——每多一位大约 ×3，
14 位就要 3.34 GiB / 10 秒，21 位是 14 位的 2187 倍。所以 `TryteIsaField` 把字的编码做成四个字段编码的四元组
（`Fin 729` 与 `Fin 27` 都能直接取值），整字的位置读数只在 `lin21-fields` 里作符号陈述。这些读数只对这台机器、这次测量负责。

探针自己出过三次错（都当场被识别、没有当成读数）：件放在 `/tmp` 下没加 `-i`（`ModuleNameDoesntMatchFileName`）、
漏 import `suc` 与 `_≡_`、E 系列的 OPTIONS 与库不一致（`InfectiveImport`）。驱动脚本把「其他错误」和 ok / 溢出 / 超时分开打印。

## 说了什么（只列 ★★）

- `Tryte729Split`：`split-join729` / `join-split729`（`Fin 729 ≅ State81 × State9`）、`vec→fin` / `fin→vec` 往返、`toℕ-vec→fin`（编码 = 位置读数）。
- `Tryte729Table`：`split-trite`（4+2 拆分就是按数字读）、`inc729-toℕ` / `inc729-toℕᶠ`（进位链与「加 1 模 729」一致）、`incTryte-inc729`（数字串上的行波进位编码后就是拆分上的增量）、`pair27-trite`（前后 3 位各按 `State27` 编码再 `combine`，就是整个 6 位的编码）。
- `TernaryTrie4`：`lin-split`（任意切点 `k + n`：码(前缀 ++ 后缀) = 码(前缀)·3ⁿ + 码(后缀)）；`code-split-*`（闭深度上的 Fin 版）；
  `prefix-lower` / `prefix-upper` / `prefix-cover`（前缀 p 下面的叶子**恰是** `[码(p)·3^m, (码(p)+1)·3^m)` 这一段）；
  `prefix-separate`（公共叶子的两条路径前缀相同）；`code₃-st27`（前三层的路径码 = `State27` 的编码，只差末尾多乘的一个 `fzero`）；
  `level₄`（前三层的 `State27` 编码 × 3 + 家 = 叶子的 `Fin 81`）；`st81-code-trie` 与 `bracketings-agree`（「(前三层, 家)」与 `State81` 的「(方, (州, 部, 家))」两种括号读法是同一个 `Fin 81`）。
- `TryteIsaField`：`fields-join21` / `join21-fields`（字 ↔ 四个字段）；`code→word-word→code` / `word→code-code→word`（字 ↔ 字段编码）；
  `word-split-join` / `word-join-split`（字 ↔ 三个「首 × 赞」+ 控制）；`lin21-split` / `lin21-fields`（整字位置读数 = 各字段读数按字段宽度合成）。
- `TryteIsaFieldTable`：`inc27-toℕ` / `inc27-toℕᶠ`（控制字段的进位链与「加 1 模 27」一致）；`field-codeᵢ-incⱼ`（只有加了 1 的那个字段的编码变，变的正是它自己的增量）；`inc₁-toℕ` … `incCtrl-toℕ`（各字段的增量与算术增量一致）。

## 文件

| 文件 | 作用 |
|---|---|
| `gen_tryte729.py` | `--write` 生成 `Tryte729Table.agda`；`--write-check` 生成 `CheckTryte729Split.agda`；`--write-neg` 生成 10 份负控制。控制件的错误陈述先在镜像里核对「≠ 真值」 |
| `gen_trie4.py` | `--write-check` 生成 `CheckTernaryTrie4.agda`；`--write-neg` 生成 6 份负控制。引用段从模块源文件机械抽取（含续行与 `data` 块里的构造子） |
| `gen_trytefield.py` | `--write-table` 生成 `TryteIsaFieldTable.agda`；`--write-check` 生成 `CheckTryteIsaField.agda`；`--write-neg` 生成 6 份负控制。镜像函数直接执行 `gen_tryte729.py` 的定义段。生成检查件时做两道静态检查：签名提取（名字与类型在第一个「 : 」处分开，不收 where 块里的局部签名）、作用域检查（每个自由名字都在 import 清单或不带 using 打开的模块的顶层签名里） |
| `feas_probe.py` | 探针 A / C / D / E（见上）；探针件写到临时目录，一次只跑一个 Agda 进程 |
| `neg_control.sh` | 22 份负控制逐份单跑；判据四样：`rc=42`、`[UnequalTerms]` 恰好 1 个、`NotInScope` 0 个、报错位置在 `wrong-*` / `no-*` 的 `= refl` 行 |

复现（仓库根目录）：

```bash
python3 -I engineering/kernel_checks/probe-tryte729/gen_tryte729.py            # 只对账
python3 -I engineering/kernel_checks/probe-tryte729/gen_tryte729.py --write src/Sovereign/Logic/Tryte729Table.agda \
    --write-check engineering/kernel_checks/CheckTryte729Split.agda --write-neg engineering/kernel_checks/probe-tryte729/neg
python3 -I engineering/kernel_checks/probe-tryte729/gen_trie4.py \
    --write-check engineering/kernel_checks/CheckTernaryTrie4.agda --write-neg engineering/kernel_checks/probe-tryte729/neg
python3 -I engineering/kernel_checks/probe-tryte729/gen_trytefield.py \
    --write-table src/Sovereign/Logic/TryteIsaFieldTable.agda \
    --write-check engineering/kernel_checks/CheckTryteIsaField.agda --write-neg engineering/kernel_checks/probe-tryte729/neg
bash engineering/kernel_checks/probe-tryte729/neg_control.sh          # 缺省用 ~/.local/bin/agda（22 份，须看到 NEG_CONTROLS_ALL_REJECTED）
AGDA=~/.local/bin/agda bash engineering/kernel_checks/run_checks.sh CheckTryte729Split CheckTernaryTrie4 CheckTryteIsaField
python3 -I engineering/kernel_checks/probe-tryte729/feas_probe.py      # 探针（A 6 件、C 1 件、D 3 件、E 3 件；D 的第 3 件预期堆溢出；内存吃紧时读数会差一个量级）
```

## 负控制各是哪一种错

`NegTryte729WrongSplit`（242 的首被改一位）、`NegTryte729WrongBoundary`（把首按 3 位读）、`NegTryte729WrongCarry`（赞满 9 不向首进位）、
`NegTryte729NoWrap`（全 2 加 1 不回绕）、`NegTryte729WrongPair27`（前后两半接反）、`NegTryte729WrongIncTryte`（数字串上进错位）、
`NegTryte729NoCarryOut`（高 4 trit 的进位输出丢了）、`NegTryte729WrongDecode`（解码回来末位不对）、
`NegTryte729CarryWeight9` / `NegTryte729CarryWeight81`（进位输出的权重写错：3 而不是 9、9 而不是 81）；
`NegTrie4WrongCode3`（两条不同的第 3 层路径被说成同码）、`NegTrie4WrongBlock`（前缀下面一块的大小写成 3³ 而不是 3²）、
`NegTrie4WrongLevel4`（第 4 层展开时家的数字被换）、`NegTrie4WrongState81`（`State81` 的编码被写成另一个叶子的）、
`NegTrie4PrefixShared`（两个不同的前缀被说成有公共叶子）、`NegTrie4Split4+2`（4+2 分解律里低 2 位被换）；
`NegFieldWrongBoundary`（第 2 个字段的边界左移一位）、`NegFieldWrongCode`（字段码 100 写成 101）、`NegFieldCtrlNotLast`（控制字段说成头 3 位而不是末 3 位）、
`NegFieldIncSpills`（给第 1 个字段加 1，说第 2 个字段也变了）、`NegFieldCtrlIncNoWrap`（控制字段 (2,2,2) 加 1 说成 27）、
`NegFieldWordSplitTampered`（第 2 个字段的「赞」(2,2) 写成 (2,1)）。

## 教训（都是这一轮实测踩到的）

- **stdlib 的名字要以源码为准**：幂的分解律是 `^-distribˡ-+-* : ∀ m n o → m ^ (n + o) ≡ m ^ n * m ^ o`（`^-distribʳ-*` 是「积的幂」）；
  `*-monoˡ-≤ : RightMonotonic … = ∀ y → Monotonic₁ (_∙ y)` 是**第一个**操作数变化（固定因子在右边），`*-monoʳ-≤ : LeftMonotonic` 固定因子在左边；
  `cong₃` 不导出；`toℕ-combine i j` 的读数是「第二个分量的个数 × 第一个 + 第二个」。
- **`×` 与 `_,_` 是右结合**（`infixr 4`）：`(a , b , c , d)` 是 `a , (b , (c , d))`。这一轮我把它们当成左结合写了 8 处 `cong₂` 嵌套、一个类型和一个模式，
  内核报 `UnequalTerms`（第一分量 `Σ (Fin 3) (λ x → State27)` 对 `Fin 3`）才发现。嵌套 `cong₂` 写成
  `cong₂ (λ t q → t , q) e₁ (cong₂ (λ t q → t , q) e₂ (…))`。
- **对「数满 21 层才归约」的读法做不了局部模式匹配**：`tryte₂ (t₁ ++ t₂ ++ t₃ ++ c) ≡ t₂` 想靠只对 `t₂` 做模式匹配来 refl，中间是变量时卡住；
  走已经证的 `fields-join21`（一个子句、21 个变量模式，覆盖全部）再 `cong proj` 取分量。
- **where 里的名字别撞构造子**：`T₁ T₂ T₃` 是 `Base.Trit` 的构造子，where 里再定义同名的局部量是 `ClashingDefinition`；子句里模式变量 `c`（Trit）与末尾实参 `c`（`Ctrl₃`）撞名是 `UnequalTypes`。
- **签名里的绑定要给类型**：`∀ t₁ t₂ t₃ c →` 不给长度的话，覆盖检查解不出各段的长度（`SplitError.UnificationStuck`）；写 `∀ (t₁ t₂ t₃ : Tryte₆) (c : Ctrl₃) →`。
- **`_++_` 第三次敲成 `_++`**（坑 #16 记过两次）：import 行加名字的时候最容易顺手改坏；模块、模板、检查件头、生成器头里各犯过一次。
- **作用域错误在导入了 3 GB 的闭包之后才报**，每错一次白等 55 秒。给生成器加了静态作用域检查（见文件表）；「探针的 rc=42」也要看报错行，
  不是读数——第一版探针驱动漏了 `-i`，16 件全在 0.1 秒里 `rc=42`，看日志才发现一件都没跑起来。
- **签名提取：名字与类型在第一个「 : 」处分开**。贪心匹配会把 `∀ (t : Tryte₆) → …` 里的绑定冒号当成签名冒号（生成出 `chk-: : …` 和 `chk-∀`）；
  贪婪的正则还会收进 where 块里的局部签名。两种都被括号检查器 / 与模块签名数对账拦住。
- **镜像断言自己也会错**：我把「字段回绕时整字读数的差」写成 `3^宽 − 模`，真是 `−(模−1)·3^宽`；对账当场拦住。对账拦住的错有两种：定义镜像错，和断言的期望错——都要回去读定义，不要只改断言让它过。
- **`inc27 (vec→fin 3 (fin→vec 3 k)) ≡ inc27 k` 不是定义等价**（`fin→vec 3 k` 对变量 k 卡住），只能走 `vec→fin-fin→vec` ；推论的写法照 729 版逐字镜像。
- **先量后写救了一次**：模块头那句「ℕ 一进制所以不做 `Fin (3^21)`」原本已写成占位，探针一量，「类型做不了」是假的，「取值做不了」才是真的。
- **单位与机器状态要写明**：探针脚本按 2³⁰ 字节算却标成 GB，编译读数按 10⁹ 字节——两处对不上时先查单位（已统一：探针 GiB、编译 GB）；同一个件在 swap 8 GB 时 1.6 秒、swap 10 GB 时 15.7 秒。
- **stdin 里的补丁脚本别写带转义引号的多行字符串**：一次 heredoc 里以 `\"` 结尾的字符串直接语法错误，整段脚本没执行；复杂的替换写成文件再跑。
- **stdin 里的补丁脚本别用行号定位**：给模块加了一行 import 之后，行号整体偏一行，断言先拦住才没有改错行；改成按内容锚定（旧串必须恰好出现一次）。
- 之前记过的仍然成立：签名里的隐式参数 `{m n}` 在子句体里不能直接引用；`fzero` 的隐式下标在命题里要有东西去定它；实参别留给元变量反解；
  ℕ 求解器常数写 `con`；向量字面量作实参要加括号；`UnequalTerms` 报在 `= refl` 那一行；文件名里的 `+` 是正则元字符。
- 后台与内存：swap 吃紧时单份负控制从十几秒拖到十来分钟（进程仍在算，不是死掉）；一次只跑一个 Agda 进程；
  `ModuleNameDoesntMatchFileName` 的原因是不在 include 路径下（探针要加 `-i`）。

## 没做的、欠的

- `TaiXuanSlot`（可选）：没有写。
- 整字的 `Fin (3^21)` 编码与字段编码之间的 `combine` 结合律（`vec→fin 21 (t₁ ++ rest) ≡ combine (vec→fin 6 t₁) (vec→fin 15 rest)` 对变量成立）：没有证；
  闭深度上的 Fin 级分解律在 `TernaryTrie4.code-split-*` 里，同样没有对变量的版本。
- 21-trit 字的 Python 对账是结构化样本（3,749 个），不是全枚举（3²¹ ≈ 1.05×10¹⁰ 做不了）。
- Linux 侧：`PROVEN.md` 登记、`check_structure_lint.sh`、真正的 `check_duplicate.sh`（本机的重复检查只有 `engineering/dupscan.py`：
  五个模块「完全相同的签名数」都是 0）。
- `probe-27-bridge` 那 61 份负控制的复跑：13:13 因 swap 吃紧在 58/61 处停掉，剩下 3 份（`NegBijZeroImage` / `NegBijSumConst` / `NegBijCountTamper`）单独补跑，结果见提交说明。
