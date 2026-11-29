#!/usr/bin/env python3
"""生成 engineering/kernel_checks/README.md（2026-11-29 入库时用一次）。
文件 ↔ PROVEN 的对照表从原 ~/work/checks/README.txt 逐行读出（不手打）, 实测数字从 run_checks.sh 的日志读出。"""
import os
import re
import sys

REPO, OLD_README, RUN_LOG = sys.argv[1], sys.argv[2], sys.argv[3]
rows = []
for line in open(OLD_README, encoding='utf-8'):
    m = re.match(r'^\s*\S+agda\s+--no-write-interfaces\s+-i src\s+-i \S+\s+(\S+\.agda)\s+#\s*(.*)$', line.rstrip('\n'))
    if m:
        name = os.path.basename(m.group(1))[:-5]
        comment = m.group(2)
        sec = re.match(r'(PROVEN §[^ (（]+)', comment)
        rows.append((name, sec.group(1) if sec else '?', comment[len(sec.group(0)):].strip() if sec else comment))
extra = [
    ('CheckM16B', 'PROVEN §十五', 'M16: `rank-lower`、`check-lower-strassen` 的签名重述（`2 * 2 ≤ 7`）'),
    ('CheckM16C', 'PROVEN §十五', 'M16: `rank-mul`、`rank-pow`、`rank-strassen-pow`、`rank-strassen²`、`strassen-certificate`、`rank-one` 的导出类型逐字复核; 展平下界作用在张量幂上（闭实例 `16 ≤ 49`）'),
    ('CheckM16D', 'PROVEN §十五', 'M16: `strassen-saving`、`saving-above`、`exactness₃`、`boundary-strassen` 的签名重述与三个闭实例（`Saving₃ 17 6`、`Saving₃ 3 1`、`Saving₃ 23 8`）'),
    ('CheckM17', 'PROVEN §十六', 'M17: 8 个主签名逐字核对（Laderman 23 项秩分解）'),
    ('CheckM18', 'PROVEN §十七', 'M18: 电路模型与双线性归约陈述层的主签名核对'),
    ('CheckM19', 'PROVEN §十八', 'M19: 稀疏加权层的主签名核对'),
    ('CheckM20', 'PROVEN §十九', 'M20: 限制界词汇与零秩抽取的主签名核对'),
    ('CheckM21', 'PROVEN §二十', 'M21: 稀疏定律的有限口径——主签名逐字重述'),
]
have = {r[0] for r in rows}
for e in extra:
    assert e[0] not in have, e[0]
    rows.append(e)
files = sorted(f[:-5] for f in os.listdir(os.path.join(REPO, 'engineering/kernel_checks')) if f.startswith('Check') and f.endswith('.agda'))
assert sorted(r[0] for r in rows) == files, (sorted(r[0] for r in rows), files)

run = []
for line in open(RUN_LOG, encoding='utf-8'):
    m = re.match(r'^(Check\w+)\s+exit=(\d+)\s+自身警告/错误=(\d+)\s+(\d+)s', line)
    if m:
        run.append((m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4))))
assert [r[0] for r in run] == files, (len(run), len(files))
assert all(r[1] == 0 and r[2] == 0 for r in run)
total = sum(r[3] for r in run)
slow = ', '.join('%s %ds' % (r[0], r[3]) for r in sorted(run, key=lambda r: -r[3])[:3])

by_sec = {}
for name, sec, what in rows:
    by_sec.setdefault(sec, []).append((name, what))


def sec_key(sec):
    m = re.match(r'PROVEN §([一二三四五六七八九十]+)', sec)
    d = {'一': 1, '二': 2, '三': 3, '四': 4, '五': 5, '六': 6, '七': 7, '八': 8, '九': 9}
    v, cur = 0, 0
    for ch in m.group(1):
        if ch == '十':
            cur = (cur or 1) * 10
            v += cur; cur = 0
        else:
            cur = d[ch]
    return v + cur


table = ['| 检查件 | PROVEN | 内容（取自原 README.txt 的批注） |', '|---|---|---|']
for sec in sorted(by_sec, key=sec_key):
    for name, what in sorted(by_sec[sec]):
        table.append('| `%s.agda` | %s | %s |' % (name, sec.replace('PROVEN ', ''), what))

doc = '''# engineering/kernel_checks/ — 内核检查件（M16–M57）

**是什么**：矩阵乘法指数 / 秩下界线各里程碑的独立检查件，一个文件对应 `PROVEN.md` 的一节。典型的检查件做三件事：

1. 把库内定理的主签名**逐字重述**——检查件里的类型与库内类型一字不差，编译才通过；
2. 在库内真实的数据上让**内核归约**出读数（例如 Laderman 的 23 项分解限制到某个子空间上得到 `9 ≤ 23`）；
3. **负对照**：把界减去一项，必须被内核拒绝（写成 `… → ⊥` 的函数）。

**不是什么**：不属于库（不在 `src/` 里），不进 `sovereign.agda-lib`，不被全库门禁扫描；检查件通过**不增加**任何库内定理。
它们的作用是防止「散文比代码说得多」（AGENTS.md「散文断言规则」）：PROVEN 里写的读数，必须有一个能编译的文件把它钉在内核上。

## 运行

```
cd <仓库根>
AGDA=agda bash engineering/kernel_checks/run_checks.sh              # 全部
AGDA=agda bash engineering/kernel_checks/run_checks.sh CheckM22     # 只跑指定的（不带 .agda）
```

- 前提：Agda 2.9.0-nightly + standard-library 2.4 + cubical（与 `sovereign.agda-lib` 一致），且库内被 import 的模块接口已经编译（`_build/`）。
  新机器上先跑全库门禁 `engineering/check_all_modules_parallel.sh`（或至少编译 `src/Sovereign/Algebra/LinearAlgebra/` 下被 import 的模块），
  否则检查件会连带编译库模块——那才是重活（见 PROVEN §三十九 的读数: 单模块峰值 4 GB 以上）。
- 判据：退出码 0 **且**检查件自身的警告 / 错误行数为 0；全部通过才打印 `ALL_PASS`。日志在 `${TMPDIR:-/tmp}/sovereign-kernel-checks/`。
- 一次只编一个，不要并行。
- 手工运行单个（与 `run_checks.sh` 等价）：

```
agda --no-write-interfaces -i src -i engineering/kernel_checks engineering/kernel_checks/CheckM22.agda
```

  include 路径给错了会报 `ModuleNameDoesntMatchFileName`；检查件首行的 OPTIONS 必须带 `--cubical`（仓库外 / 库外的文件 import 本库模块会报 `InfectiveImport`）。

## 实测（2026-11-29，macOS，Agda 2.9.0-nightly，库接口现成，顺序编译）

%(n)d 个检查件全部通过（退出码 0、自身警告 / 错误 0），合计 %(total)d 秒；最慢的三个：%(slow)s。
第一次在新机器上跑不含库的编译时间。

## 文件 ↔ PROVEN

%(table)s

## 子目录与其它文件

- `run_checks.sh`：上面那个汇总脚本。
- `probe-capacity/`（PROVEN §二十三 / §二十四）与 `probe-ft7/`（立项书 F-T7 的前置分析）：会话级的探索脚本与日志，
  原样保存，不保证可重跑；说明见各自的 `NOTES.txt` / 脚本头注释。
- `proto-idem_oracle.py`：互补幂等恒等式的 oracle 原型（M23 / M24 之前的数值实现）。

## 2026-11-29 入库时的改动

- 位置：原 `~/work/checks/`（M22–M57，27 个）与 `/tmp/m16exp`、`/tmp/m17chk`、`/tmp/m21chk`（M16–M21，8 个）；说明原来是 `README.txt`，改写成本文件。
- 三个文件改了陈旧引用（库后来变了，警告在 `run_checks.sh` 的判据下算不通过），其余逐字节未动：
  - `CheckM16B.agda`：`TensorRankFlattenGF3` 不再导出 `RankLE₃`（由 `TensorRankGF3` 导出），从 `using` 里删掉；
  - `CheckM16D.agda`、`CheckTensorRankLower11.agda`：`≤-step` 自 stdlib 2.0 起弃用，换成 `m≤n⇒m≤1+n`（类型相同）。
- `CheckTensorRankTree.agda`（PROVEN §三十三 引用）在 M47 / M48 退役时已删，由 `CheckTensorRankBacktrack.agda` 取代；
  当时的日志在 `archive/scratch-2026-11/hk2/probe-rank3/m47/CheckTensorRankTree.log`。

## 相关

- `engineering/dupscan.py`：写新 Agda 件之前的手工重名扫描（本机没有 `proof_dag` 时替代 AGENTS.md 硬性前置 ②）。
  用法（在仓库根）：`python3 engineering/dupscan.py <文件.agda> [<文件.agda> …]`；输出 `完全相同的签名数: 0` 才算过。
- `engineering/hooks/pre-commit`：本地自检钩子的安装源（拦「只剩删除」与「边截边读」两类事故）。
  安装：`cp engineering/hooks/pre-commit .git/hooks/pre-commit && chmod +x .git/hooks/pre-commit`。
- `archive/scratch-2026-11/`：过程代码归档（搬运清单在它的 `_move/MANIFEST.tsv`）。
''' % {'n': len(run), 'total': total, 'slow': slow, 'table': '\n'.join(table)}
out = os.path.join(REPO, 'engineering/kernel_checks/README.md')
old = open(out, encoding='utf-8').read() if os.path.exists(out) else None
open(out, 'w', encoding='utf-8').write(doc)
t = open(out, encoding='utf-8').read()
assert t == doc and t.count('\n| `Check') == len(files)
print('README.md: %d 字符, 对照表 %d 行（替换了旧文件: %s）' % (len(t), len(files), old is not None))
