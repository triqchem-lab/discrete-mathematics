# probe-method-chain — 方法论依赖链九个模块的检查件（2026-12-20）

链：Frobenius 迭代 → 迹递推 → 判别式匹配 → witness → 边界 → 边界的几何含义 → 本征值幂的推广；另有两座接 M1 的桥。九个模块都是 2026-12-20 新建的：

| | 模块 | 层 | 做什么 |
|---|---|---|---|
| M1 | `Algebra/FieldTower/FrobeniusIter` | L2 | 域元素层 σⁿ：GF(27) 周期 3、GF(9) 周期 2，σⁿ(x) = x^(3ⁿ)，确阶 |
| M2 | `Algebra/RingTheory/NewtonIdentity` | L2 | 抽象交换环上的两根牛顿恒等式（参数化模块 `Newton`）+ ℤ 实例 |
| M3 | `Algebra/RingTheory/DiscriminantMatch` | L2 | t² + 3s² = 4q ⟺ Δ = −3s² ⟺ Z[ω] 里的元素 |
| M4 | `Application/Problems/RH/WitnessViaFrobenius` | L4 | 核心桥：`t-rec` = tr(πⁿ⁺¹)、见证 = \|tr πⁿ\| / \|im πⁿ\|、`Sat` 的第二条证明 |
| M5 | `Application/Problems/RH/BoundaryFrobenius` | L4 | 边界：t = 0、偶扩张处 Z[ω] 里没有范数 3^(2m+2)、迹 0 的元素 |
| M6 | `Application/Problems/RH/BoundarySquare` | L4 | 边界的几何含义：−9ᵏ 在 Z[ω] 里不是平方、在 ℤ[i] 里是平方；−3·9ᵏ 在 Z[ω] 里是平方 |
| M7 | `Application/Problems/RH/EigenPowerNorm` | L4 | M4 的幂定理落到 E2 / E6 / E2-9 上：一切 n 的迹递推与范数恒等式；见证与范数恒等式对任意 q 成立 |
| M8 | `Algebra/FieldTower/FrobIterC4` | L2 | GF(9) 桥：M1 的 `frobIter9` 落到 C₄ = ⟨α⟩ 上，偶数次迭代是恒等、奇数次迭代是取逆 |
| M9 | `Logic/FrobIterBridge27` | Logic | 状态层的干净桥：`frob27-iter` 经 `st27-toGF` 就是 `frobIter`，周期 3；不 import `Group81` |

M1 与 M4 互不 import：域元素层与本征值层之间库内没有桥（`measure_closure.py` 的 R8 / R12 实测）。
M6 复用 M3 / M4 / M5 与 `Foundation/Gaussian`（ℤ[i]）、`NoNormT0General.pow3-pos`（3ᵏ ≠ 0）；它自己的闭包不含域元素层（R15 / R16）。
M7 只 import M4 闭包里已有的模块：它的闭包恰是 M4 的闭包加自己（R17）。
M8 / M9 是接 M1 的两座桥，互不相干（GF(9) 一侧、状态层一侧），都不接本征值层（R20）；M9 不 import `Group81`；两座桥的闭包都是 0 postulate / 0 条 REWRITE 规则（R18 / R19）。

## 文件

- `gen_method_chain.py` — 生成器。`--write-check` 写 `../CheckMethodChain.agda`，`--write-neg` 写 `neg/Neg*.agda`；
  都不给时只核对盘上文件与重新生成的逐字相同（`GEN_METHOD_CHAIN_CLEAN`）。
- `run_neg_controls.py` — 负对照驱动。判据写在它的头注里（rc = 42、恰好一个 error 块、NotInScope = 0、
  报错落在篡改点那一段、error 名属于「项 / 类型不等」）。30 份，全部应转红。
- `measure_closure.py` — 闭包实测。`agda --dependency-graph` 给出的模块依赖图上量九个模块的传递闭包，
  20 条判据写在它的头注里（R1–R20）。
- `neg/` — 30 份负对照（机器生成，勿手改）。

## 三件事

1. **类型重述**（`Sig-*` 九个嵌套模块 + `NewtonAtZ`）：每个模块的顶层签名逐字取自库内源文件，右值是库内的证明。
   M2 的抽象部分在参数化模块里，类型里的运算符是环包的字段，不能逐字重述，改在 ℤ 实例上转写——
   转写与源文件的一致性由人核对。
2. **闭读数**（`Readings`，97 条）：数由生成器的 Python 镜像算出。镜像逐字照库内定义抄
   （`Eisenstein.agda` 的乘法 / 共轭 / 范数、`Gaussian.agda` 的乘法、`BSD_L3.t-rec`、`Witness.wt / ws`、
   `NoNormPrelude.pow3 / dub`、GF(27) / GF(9) 的 σ 与乘法），并全枚举核对它声称的恒等式（σ(x) = x³、σⁿ = x^(3ⁿ)、t-rec = tr(πⁿ⁺¹) 等）。
   M6 的一组读数带**有界枚举**：「−9ᵏ 在 Z[ω] 里不是平方」在 \|a\|, \|b\| ≤ ⌊√(2P)⌋ 的方框里枚举（界为什么够写在
   `e_square_root_bound`：取范数得 a² − ab + b² = P，再由 (a − b)² ≥ 0 得 a² + b² ≤ 2P）；
   同一个枚举在奇扩张处必须**恰好找到两个解** ±π^(2k+1)（正控制：上面「找不着」不是因为枚举本身坏了）。
   M7 的 14 条读数用同一组镜像（Z[ω] 的乘法 / 迹 / 范数、`BSD_L3.t-rec`）落在 E2 / E6 / E2-9 的 α 上，数由镜像里的幂算出。
   M8 / M9 的 13 条读数：σⁿ 在 C₄ 的 α 上的闭值（幂表 `alphaPow` 与 `inv4` 照 `GF9FrobeniusC4` 抄）、状态层迭代在 `gfTo-st27 G27.alpha` 上的桥与周期（State27 的 Fin ↔ Trit 换编码在镜像里是恒等）。
3. **闭包见证**（`Closure`）：核心桥定理的类型里，被桥接的对象逐个出现（类型层）；模块级的定量实测见 `measure_closure.py`。

## 纪律

数值不手打：检查件里的每个数字要么由生成器算出，要么逐字取自库内源文件——取来后必与 Python 算出的值对账，
对不上就中止（`check_mirror`）。负对照的错值也由生成器算出并断言 ≠ 真值；每份负对照与 `Readings` 里一个能编译的
条目只差一个登记过的子项（`NEGATIVES`）。

## 跑法（在仓库根）

> 先把这九个模块直接编译一遍，让接口新鲜，再跑下面的命令。冷树下不要直接跑负对照：跑器带的 `--no-write-interfaces` 会让
> 同一模块按 import 路径被反复重编——2026-12-20 实测第一份 `NegC4Even` 把库内模块编了 119 遍、212 秒没跑完、常驻 6.09 GB
> （堆上限 6 GB）；接口新鲜时每份约 3 秒。读数与对照实验见 PROVEN §四十七「补报」。

```
python3 -I engineering/kernel_checks/probe-method-chain/gen_method_chain.py          # 只核对
python3 -I engineering/kernel_checks/probe-method-chain/run_neg_controls.py          # 30 份负对照
python3 -I engineering/kernel_checks/probe-method-chain/measure_closure.py           # 闭包实测
bash engineering/kernel_checks/run_checks.sh CheckMethodChain                        # 检查件本体
python3 -W ignore -m unittest engineering/tests/test_gen_method_chain.py             # 生成器回归
```

## 这是索引 / 回归件，不是验证工具

类型重述只说明库里有这个类型的项（那本来就是内核的结论）；读数只说明闭项归约出的数与镜像一致。
判据的权威顺序：类型检查器 > `proof_dag` 台账 > 本检查件。

库内被引用的定义形状变了（`GUARDS` 清单）：生成器会以「镜像失配」中止——先改镜像，再 `--write-check --write-neg`。
生成器不会删盘上多出来的旧负对照文件：`NEGATIVES` 减项后要手动删 `neg/` 里对应的文件（否则报 `NEG_SET_MISMATCH`）。
