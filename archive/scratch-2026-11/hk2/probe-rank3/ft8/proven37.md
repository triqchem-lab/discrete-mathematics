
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
- 检查件 `~/work/checks/CheckTensorRankLeaves3Rest.agda`（528 行，exit=0）：43 条界的签名重述；第一条的 `eqB`、`restrict-basis`、
  `SubMatrix.bound` 在 e = 3 上的签名；Laderman 的 23 项限制到这 43 个子空间上 11 / 12 与 9 ≤ 23；每个子空间「少一项 ⟹ ⊥」。
  两个检查件合起来：M55 的 15 条 + 这 43 条 = d = 3 里 58 条经本两步进内核的条目。
- oracle `engineering/oracle_matrix_subspace_gf3.py` 丑（ALL_PASS）：39 条 degenerate 逐条——加的约束独立（7 条约束秩 7）、搬来的基张成 H、
  `eqA` / `eqB` 失配 0；目标 (轨道, 界) 计数 {13: 6, 16: 13, 17: 20}。4 条 flatten：循环展平秩、行、列、G·C = I。
- 测试加到 36 项（M56 / M57 的签名与表逐字核对，行、列、右逆与 oracle 的贪心选法逐字相同；`test_d3_degenerate_and_flat`：列取字典序前 9 列时降秩；`test_d3_coverage`）。全量测试：见下。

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
