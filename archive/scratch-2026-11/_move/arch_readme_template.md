# archive/scratch-2026-11/ — 过程代码归档（2026-11-25 — 11-29，macOS）

**本目录不是 Agda 库的一部分**（同上级 `archive/README.md`）：这里的 `.agda` 文件不会被编译、也不进门禁。

这里是在 macOS 上做「矩阵乘法指数 / 秩下界线」「RH 全称化线」「Wang 框架 F₃ 扩展」时的会话级代码、草稿与日志，
原先散在 `/tmp` 下。2026-11-29 开发转到 Linux，按**原目录名**镜像搬进仓库，免得随 `/tmp` 清理丢失。
搬进来的共 %(n)d 个文本文件、%(b).1f MB（逐文件校验过哈希），逐个文件的处置在 `_move/MANIFEST.tsv`，搬运与路径改写的脚本在 `_move/`。

## 怎么对待它

- **当历史记录看，不当工具用。** 脚本里写死的绝对路径（`/tmp/hk2/…`、`~/work/checks/…`、`/Users/zesheng/…`）是当时的，没有改。
- 需要在新机器上重跑的东西都在仓库的正式位置（下表最后一列）。其中内核检查件统一在 `engineering/kernel_checks/`
  （运行方法见那里的 README）。
- 提交说明文件（`commit-msg*.txt` / `commit-*.txt`）没有搬——内容都在 `git log` 里。

## 目录对照

| 目录 | 文件 | KB | 内容 | 现行位置 |
|---|---|---|---|---|
%(rows)s

`_move/`（%(mv)d 个文件）：`move.py`（搬运规则与清单生成）、`rewrite_refs.py` / `check_refs.py`（改写并核对 PROVEN、立项书、测试里的路径）、
`gen_arch_readme.py` / `gen_kc_readme.py`（生成两份 README）、`inventory.py`（盘点）、`MANIFEST.tsv`（逐文件清单）。

## 没有搬的东西（都还在原处，或可再生）

| 位置 | 大小 | 为什么不搬 |
|---|---|---|
%(nm)s

各处编译出的二进制（`orbit_lookup*`、`lower_f3*`、`dbg*` 等）、`.agdai`、`__pycache__` 也没有搬——源码与构建脚本都在仓库。
