# gen_tensor_rank_leaves —— 生成 Agda 件的脚本（矩阵乘法指数线，证书 d = 3 的条目）

这里的脚本从工程证书（`engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt` 与 `.btp`）算出数据，
生成 `src/Sovereign/Algebra/LinearAlgebra/` 下几个**生成的** Agda 件。生成的件都是 0 postulate / 0 REWRITE 规则 / 0 洞，
里面每一条闭项等式（坐标、矩阵等式、正交性、右逆）都由 Agda 内核归约核对——脚本只负责把数据摆成 Agda 的形状，不证明任何东西。
零第三方依赖（只用 Python 标准库与 `engineering/wang_cert_check*.py`）。

| 脚本 | 生成的 Agda 件 | 内容 |
|---|---|---|
| `gen_m53.py` | `TensorRankPlaneFlatGF3.agda`（M53） | d = 1 的 3 条直线与 d = 2 的 7 个展平平面（`SubMatrix`） |
| `gen_m55.py` + `m55_emit.py` | `TensorRankLeaves3TreeGF3.agda`（M55） | d = 3 的 18 条回溯轻条目（叶子数 ≤ 61，不在 M46） |
| 同上 | `TensorRankLeaves3Heavy<轨道>GF3.agda` 及其 `Data` / `Part<k>` 模块 | d = 3 的 18 条回溯重条目 |
| `gen_m56.py` | `TensorRankLeaves3DegenerateGF3.agda`（M56） | d = 3 的 39 条 degenerate 条目 |
| `gen_m57.py` | `TensorRankLeaves3FlatGF3.agda`（M57） | d = 3 的 4 条 flatten 条目 |
| `build_heavy.sh` | 批量生成 + 顺序编译 18 条重条目 | 见脚本头部 |
| `lin3.py` | —— | GF(3) 的小线代（RREF、零空间、秩、3×3 逆） |

用法（在仓库根目录；输出路径指向要写的 `.agda` 文件）：

```
python3 -I engineering/gen_tensor_rank_leaves/gen_m53.py . src/Sovereign/Algebra/LinearAlgebra/TensorRankPlaneFlatGF3.agda
python3 -I engineering/gen_tensor_rank_leaves/gen_m55.py . src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3TreeGF3.agda \
    TensorRankLeaves3TreeGF3 23 24 25 27 29 30 31 33 37 38 51 64 67 71 73 79 100 101
python3 -I engineering/gen_tensor_rank_leaves/gen_m55.py . src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3Heavy35GF3.agda \
    TensorRankLeaves3Heavy35GF3 35            # 叶子数 > 1000 的条目会同时生成 …Heavy35DataGF3 / …Heavy35Part<k>GF3
python3 -I engineering/gen_tensor_rank_leaves/gen_m56.py . src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3DegenerateGF3.agda TensorRankLeaves3DegenerateGF3
python3 -I engineering/gen_tensor_rank_leaves/gen_m57.py . src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3FlatGF3.agda
engineering/gen_tensor_rank_leaves/build_heavy.sh          # 18 条重条目: 生成 + 顺序编译, 每个模块报时间与峰值内存
```

## 重条目为什么拆模块

编译一个模块的峰值内存随它的叶子数增长（不拆的话最重的一条 2,663 片叶子要 6 GB 以上）。全库门禁默认 8 路并行，
所以每个模块的峰值必须压下来：

- 叶子数 ≤ 1000 的 13 条：单独一个模块，写法与轻条目相同。
- 叶子数更多的 5 条（轨道 35 / 36 / 39 / 45 / 65）：`…Heavy<轨道>DataGF3`（基、候选、覆盖表、平面块；约 950 行）
  + `…Heavy<轨道>Part<k>GF3`（每个不超过 1000 片叶子；**这片子树的叶子的定义也在这里**，不放在共享数据里——
  否则每个树模块都要为一个大接口多花 1 GB 以上）+ `…Heavy<轨道>GF3`（把各部分接回去，给出 `V<轨道>-bound`）。

实测（2026-11-29，16 GB 的 Mac，顺序编译，写接口文件）：38 个模块全部 exit=0；单模块峰值最大 4.47 GB；合计约 8 分钟。
读数与做法见 `PROVEN.md` §三十六、§三十八、§三十九。

## 与测试的关系

`engineering/tests/test_oracle_matrix_subspace_gf3.py` 的 `test_generated_files_reproducible` 会用这里的脚本重新生成
M53 / M55 / M56 / M57，并与仓库里的文件逐字节比较（重条目分册要两分钟，设置环境变量 `GEN_HEAVY=1` 才一并比较）。
数据一侧的核对（见证搬运的矩阵等式、逐点等式、负对照）在 `engineering/oracle_matrix_subspace_gf3.py` 的「子」「丑」两段。
