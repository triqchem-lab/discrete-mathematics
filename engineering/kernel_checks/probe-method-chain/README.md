# probe-method-chain — 方法论依赖链五个模块的检查件（2026-12-20）

链：Frobenius 迭代 → 迹递推 → 判别式匹配 → witness → 边界。五个模块都是 2026-12-20 新建的：

| | 模块 | 层 | 做什么 |
|---|---|---|---|
| M1 | `Algebra/FieldTower/FrobeniusIter` | L2 | 域元素层 σⁿ：GF(27) 周期 3、GF(9) 周期 2，σⁿ(x) = x^(3ⁿ)，确阶 |
| M2 | `Algebra/RingTheory/NewtonIdentity` | L2 | 抽象交换环上的两根牛顿恒等式（参数化模块 `Newton`）+ ℤ 实例 |
| M3 | `Algebra/RingTheory/DiscriminantMatch` | L2 | t² + 3s² = 4q ⟺ Δ = −3s² ⟺ Z[ω] 里的元素 |
| M4 | `Application/Problems/RH/WitnessViaFrobenius` | L4 | 核心桥：`t-rec` = tr(πⁿ⁺¹)、见证 = \|tr πⁿ\| / \|im πⁿ\|、`Sat` 的第二条证明 |
| M5 | `Application/Problems/RH/BoundaryFrobenius` | L4 | 边界：t = 0、偶扩张处 Z[ω] 里没有范数 3^(2m+2)、迹 0 的元素 |

M1 与 M4 互不 import：域元素层与本征值层之间库内没有桥（`measure_closure.py` 的 R8 / R12 实测）。

## 文件

- `gen_method_chain.py` — 生成器。`--write-check` 写 `../CheckMethodChain.agda`，`--write-neg` 写 `neg/Neg*.agda`；
  都不给时只核对盘上文件与重新生成的逐字相同（`GEN_METHOD_CHAIN_CLEAN`）。
- `run_neg_controls.py` — 负对照驱动。判据写在它的头注里（rc = 42、恰好一个 error 块、NotInScope = 0、
  报错落在篡改点那一段、error 名属于「项 / 类型不等」）。15 份，全部应转红。
- `measure_closure.py` — 闭包实测。`agda --dependency-graph` 给出的模块依赖图上量五个模块的传递闭包，
  14 条判据写在它的头注里（R1–R14）。
- `neg/` — 15 份负对照（机器生成，勿手改）。

## 三件事

1. **类型重述**（`Sig-*` 五个嵌套模块 + `NewtonAtZ`）：每个模块的顶层签名逐字取自库内源文件，右值是库内的证明。
   M2 的抽象部分在参数化模块里，类型里的运算符是环包的字段，不能逐字重述，改在 ℤ 实例上转写——
   转写与源文件的一致性由人核对。
2. **闭读数**（`Readings`，55 条）：数由生成器的 Python 镜像算出。镜像逐字照库内定义抄
   （`Eisenstein.agda` 的乘法 / 共轭 / 范数、`BSD_L3.t-rec`、`Witness.wt / ws`、`NoNormPrelude.pow3 / dub`、
   GF(27) / GF(9) 的 σ 与乘法），并全枚举核对它声称的恒等式（σ(x) = x³、σⁿ = x^(3ⁿ)、t-rec = tr(πⁿ⁺¹) 等）。
3. **闭包见证**（`Closure`）：核心桥定理的类型里，被桥接的对象逐个出现（类型层）；模块级的定量实测见 `measure_closure.py`。

## 纪律

数值不手打：检查件里的每个数字要么由生成器算出，要么逐字取自库内源文件——取来后必与 Python 算出的值对账，
对不上就中止（`check_mirror`）。负对照的错值也由生成器算出并断言 ≠ 真值；每份负对照与 `Readings` 里一个能编译的
条目只差一个登记过的子项（`NEGATIVES`）。

## 跑法（在仓库根）

```
python3 -I engineering/kernel_checks/probe-method-chain/gen_method_chain.py          # 只核对
python3 -I engineering/kernel_checks/probe-method-chain/run_neg_controls.py          # 15 份负对照
python3 -I engineering/kernel_checks/probe-method-chain/measure_closure.py           # 闭包实测
bash engineering/kernel_checks/run_checks.sh CheckMethodChain                        # 检查件本体
python3 -W ignore -m unittest engineering/tests/test_gen_method_chain.py             # 生成器回归
```

## 这是索引 / 回归件，不是验证工具

类型重述只说明库里有这个类型的项（那本来就是内核的结论）；读数只说明闭项归约出的数与镜像一致。
判据的权威顺序：类型检查器 > `proof_dag` 台账 > 本检查件。

库内被引用的定义形状变了（`GUARDS` 清单）：生成器会以「镜像失配」中止——先改镜像，再 `--write-check --write-neg`。
