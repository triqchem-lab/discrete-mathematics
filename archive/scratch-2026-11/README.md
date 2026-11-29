# archive/scratch-2026-11/ — 过程代码归档（2026-11-25 — 11-29，macOS）

**本目录不是 Agda 库的一部分**（同上级 `archive/README.md`）：这里的 `.agda` 文件不会被编译、也不进门禁。

这里是在 macOS 上做「矩阵乘法指数 / 秩下界线」「RH 全称化线」「Wang 框架 F₃ 扩展」时的会话级代码、草稿与日志，
原先散在 `/tmp` 下。2026-11-29 开发转到 Linux，按**原目录名**镜像搬进仓库，免得随 `/tmp` 清理丢失。
搬进来的共 906 个文本文件、4.5 MB（逐文件校验过哈希），逐个文件的处置在 `_move/MANIFEST.tsv`，搬运与路径改写的脚本在 `_move/`。

## 怎么对待它

- **当历史记录看，不当工具用。** 脚本里写死的绝对路径（`/tmp/hk2/…`、`~/work/checks/…`、`/Users/zesheng/…`）是当时的，没有改。
- 需要在新机器上重跑的东西都在仓库的正式位置（下表最后一列）。其中内核检查件统一在 `engineering/kernel_checks/`
  （运行方法见那里的 README）。
- 提交说明文件（`commit-msg*.txt` / `commit-*.txt`）没有搬——内容都在 `git log` 里。

## 目录对照

| 目录 | 文件 | KB | 内容 | 现行位置 |
|---|---|---|---|---|
| `hk2/` | 31 | 340 | 立项 C 早期（M22–M24，Hopcroft–Kerr 2×2）的探针与补丁片段：`proto.py`（证明链的数值原型）、`idem_oracle.py`（互补幂等恒等式的 oracle 原型）、`orbits.json`、`paren*.py`（括号自检）、`M24.final.agda`（M24 定稿草稿）、各检查件的编译日志、`ag.sh` / `ag_full.sh` / `chk_full.sh` | 正式 oracle：`engineering/oracle_tensor_rank_gf3.py` 等 |
| `hk2/chk/` | 53 | 110 | M22–M27 时期的 Agda 探针（`PP_*.agda`、`Probe*.agda`，含放在同名库路径下的 `Sovereign/Algebra/LinearAlgebra/Probe*.agda`）与日志 | — |
| `hk2/final/` | 1 | 8 | `CheckHK2.agda` 的定稿草稿 | `engineering/kernel_checks/CheckHK2.agda` |
| `hk2/plain/` | 1 | 0 | `P0.agda` 探针 | — |
| `hk2/probe/` | 49 | 178 | M25–M28 容量探针时期：`probe2–11.py`、`build_probe.sh`、`check_external.py`、`proven23.md`（PROVEN §二十三 的底稿）、`ladpieces.agda.txt` | `engineering/wang_capacity_probe.py`、`engineering/wang_f3ext/standalone/orbit_lookup.cc` |
| `hk2/probe-rank3/` | 602 | 3064 | M29–M57 的主体过程代码：按里程碑的子目录（`m43` `m44` `m45` `m47` `ebound` `wr` `ft8` …）、一次性补丁脚本（`m36_fix_*.py`、`patch_*.py`、`sync_docs_*.py`、`sync_mem_*.py`）、库文件的阶段备份（`*_backup.agda`）、早期生成器（`gen_m37.py`、`gen_m38_*.py`）、PROVEN 各节的底稿（`provenNN.md`）、编译与测试日志、F-T8c 盘点脚本的第一版（`ft8/inv_d6*.py`） | 生成器正式版 `engineering/gen_tensor_rank_leaves/`；盘点逻辑 `engineering/oracle_matrix_subspace_gf3.py` 寅 |
| `hk2/verify-stage0/` | 3 | 5 | 证书 v1 的框架 verifier 与独立核对的日志（`.btp` / `.pb.txt` 副本的内容已在仓库, 没有重复搬） | 重跑见 `engineering/wang_f3ext/verify.sh` |
| `m16exp/` | 2 | 2 | M16 的探针 `ExpLt.agda`、`ExpSwap.agda`（`CheckM16B/C/D.agda` 已移到检查件目录） | `engineering/kernel_checks/` 下的 `CheckM16B.agda`、`CheckM16C.agda`、`CheckM16D.agda` |
| `m17chk/` | 9 | 72 | M17–M20 检查件的运行记录与三进制 VM 的输出 `out*.txt` | `engineering/kernel_checks/` 下的 `CheckM17.agda` 到 `CheckM20.agda` |
| `m17trirv/` | 9 | 12 | M17 Laderman-23 的三进制 VM 基准件：C 源 `head.c` `tail.c` `ok.c` `neg.c` `probe.c` `pk.c`、汇编出的 `*.trv`、`expect.txt` | 库内对应件 `engineering/trirv/laderman23_gf3.c`（粘贴后的版本） |
| `m21chk/` | 1 | 5 | `CheckM21` 的编译日志 | `engineering/kernel_checks/CheckM21.agda` |
| `m22chk/` | 1 | 5 | `CheckM22` 的编译日志（检查件与 `~/work/checks` 里那份逐字节相同, 只留一份） | `engineering/kernel_checks/CheckM22.agda` |
| `oai-math-audit/` | 3 | 45 | OpenAI 仓库只读审计里自己写的三个文件：`closure.py`（经代理补取文件）、`probe.lean`、`mulEii_emitted.txt`（这是 `engineering/oracle_matrix12_lower.py` 的发射块，与它现在的输出逐字节相同）。下载来的 Lean 树没有搬 | `docs/techniques/OpenAI-omega-9-4-*.md` |
| `r23fetch/` | 16 | 178 | M17 的数据与核对：`laderman_r23_Q.json`、`perminov_cn122_r23_Q.json`、`verify.py`、`check_cert.py`，以及发射件 `emitted_laderman.agda` / `trirv_data.c`（2026-11-29 核对：与 `engineering/oracle_rank3_witness_gf3.py` 现在的输出逐字节相同） | `engineering/oracle_rank3_witness_gf3.py` |
| `rh-audit/` | 96 | 303 | RH 全称化线（M0–M14）的草稿与探针：`mini/Mini*.agda`、`nc/`（负对照探针）、`ListBounds.backup.agda`、日志；另有 OpenAI 论文的阅读笔记 `oai-reading-notes.md` 与 `oai-fetch/` | 正式件在 `src/Sovereign/` 与 `docs/Riemann/` |
| `wang-det/` | 2 | 1 | `run.sh`、`tmpbuild_pristine.sh`（二进制对拍脚本） | — |
| `wang-f3-fast/` | 13 | 30 | 快路径与 Get 内核调试时的对拍 / 微基准源码（`bench_get.cc`、`dbg_*.cc`、`dup_check*.cc`、`fan_debug.cc`、`hitpos_debug.cc`、`conv_debug.cc`）与 `build_check.sh` | `engineering/wang_f3ext/standalone/` |
| `wang-shim/` | 14 | 161 | Wang 框架的调试源码与脚本：`dbg/*.cc`、`orbit5_main.cc`、`f3_problem_check.cc`、`fq_matrix_test_main.cc`、`rank_lower_bound_*_dbg.h`、流水线脚本、bazel 中央仓库的辅助脚本、`f2cert.pb.txt`（F₂ 证书文本）、`srcs.txt` | `engineering/wang_f3ext/` |

`_move/`（8 个文件）：`move.py`（搬运规则与清单生成）、`rewrite_refs.py` / `check_refs.py`（改写并核对 PROVEN、立项书、测试里的路径）、
`gen_arch_readme.py` / `gen_kc_readme.py`（生成两份 README）、`inventory.py`（盘点）、`MANIFEST.tsv`（逐文件清单）。

## 没有搬的东西（都还在原处，或可再生）

| 位置 | 大小 | 为什么不搬 |
|---|---|---|
| `/tmp/hk2/hooktest/` | 112 MB | 用来测 pre-commit 钩子的一次性仓库克隆（`origin` 指向本仓库），不是过程代码 |
| `/tmp/hk2/probe-rank3/ft8/all38.agda` | 68 MB | 过期的生成物草稿：d = 3 的 38 条回溯条目挤在一个模块里的第一版。仓库里是拆分后的版本，`engineering/gen_tensor_rank_leaves/` 可再生 |
| `/tmp/hk2/probe-rank3/ft8/heavy/`、`/tmp/hk2/probe-rank3/ft8/heavy/Data35.agda` | 20 MB | 同类：重条目拆分前的草稿与弃用的「数据模块」方案 |
| `/tmp/hk2/lit/`、`/tmp/lit-check/` | 4 MB | 下载的文献（PDF / arXiv XML / 网页），不是本项目代码 |
| `/tmp/wang-tensor-rank/` | 35 MB | Wang 框架的上游副本（`wcgbg/tensor-rank-lower-bound @ 9db3d21` + `f3_extension.patch`）；按 `engineering/wang_f3ext/README.md` 重新克隆即可 |
| `/tmp/wang-run/`、`/tmp/wang-run-222/`、`/tmp/wang-f3/`、`/tmp/wang-f3-222/`、`/tmp/wang-f3-rebuild/`、`/tmp/wang-release-check/`、`/tmp/wang-clone-check/` | 6.4 GB | 运行目录与二进制。证书 v1 在 `engineering/wang_f3ext/certs/`；v2 / v3 的 `.btp` 与运行日志在 GitHub Release `wang-f3-certs-20261128` |
| `/tmp/oai-math-audit/` | 93 MB | 下载来的 OpenAI Lean 仓库树（自己写的三个文件已搬，见上表） |
| `/tmp/bcr-full/`、`/tmp/bcr-mirror/`、`/tmp/bcr-mirror-full/`、`/tmp/bcr-distdir/`、`/tmp/distdir/`、`/tmp/wang-shim/f2cert.btp` | 1.1 GB | bazel 中央仓库镜像与分发缓存（bazel 路线在这台机器上放弃）；F₂ 证书的二进制 |
| `/tmp/gate/` | 29 KB | `dsh-gate` 登录代理的部署脚本——另一套系统（DSH 服务端），不属于本仓库 |
| `~/work/wang-f3-certs/`、`~/work/wang-f3-release/` | 251 MB | 证书 v2 / v3 的工作副本与 Release 暂存目录，已在 Release 里 |

各处编译出的二进制（`orbit_lookup*`、`lower_f3*`、`dbg*` 等）、`.agdai`、`__pycache__` 也没有搬——源码与构建脚本都在仓库。
