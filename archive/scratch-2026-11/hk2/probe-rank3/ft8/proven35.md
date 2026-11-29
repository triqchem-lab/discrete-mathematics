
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
- 检查件 `~/work/checks/CheckTensorRankPlaneFlat.agda`（__CHK__ 行，exit=0）：十条界的签名与 `SubMatrix.bound` 逐字重述；
  轨道 1 的基矩阵读出是 E₂₂、秩读出 1 与 3；轨道 4 的行、列、右逆与一条证书等式的读数；Laderman 的 23 项限制到这十个子空间上
  3 / 6 / 9 与 6 / 6 / 9 / 9 / 9 / 9 / 9 ≤ 23；每个子空间「少一项 ⟹ ⊥」；⑤ 把 1 ≤ d ≤ 2 的 17 条的界并排。
- oracle `engineering/oracle_matrix_subspace_gf3.py` 癸（ALL_PASS）：十条的基矩阵秩、三个循环展平秩；七个平面的行、列、右逆（G·C = I）。
  **负对照**：界 6 的平面若行改取字典序前 6 行，子矩阵的秩掉到 3；七个平面若列改取字典序前 b 列（全在 x = 0 里），子矩阵全部降秩（2 / 7 与 7 / 7）。
- 测试 `test_oracle_matrix_subspace_gf3.py` 加到 28 项（M52、M53 的签名与表逐字核对；`test_flat_entries`）。全量测试：__FULL_TESTS__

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
