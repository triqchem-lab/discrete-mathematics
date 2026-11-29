#!/usr/bin/env python3
"""生成 archive/scratch-2026-11/README.md（2026-11-29 入库时用一次）。文件数与大小现算, 说明手写。"""
import os
import sys

ARCH = os.path.join(sys.argv[1], 'archive/scratch-2026-11')
DESC = {
    'hk2': ('立项 C 早期（M22–M24，Hopcroft–Kerr 2×2）的探针与补丁片段：`proto.py`（证明链的数值原型）、`idem_oracle.py`（互补幂等恒等式的 oracle 原型）、'
            '`orbits.json`、`paren*.py`（括号自检）、`M24.final.agda`（M24 定稿草稿）、各检查件的编译日志、`ag.sh` / `ag_full.sh` / `chk_full.sh`',
            '正式 oracle：`engineering/oracle_tensor_rank_gf3.py` 等'),
    'hk2/chk': ('M22–M27 时期的 Agda 探针（`PP_*.agda`、`Probe*.agda`，含放在同名库路径下的 `Sovereign/Algebra/LinearAlgebra/Probe*.agda`）与日志', '—'),
    'hk2/final': ('`CheckHK2.agda` 的定稿草稿', '`engineering/kernel_checks/CheckHK2.agda`'),
    'hk2/plain': ('`P0.agda` 探针', '—'),
    'hk2/probe': ('M25–M28 容量探针时期：`probe2–11.py`、`build_probe.sh`、`check_external.py`、`proven23.md`（PROVEN §二十三 的底稿）、`ladpieces.agda.txt`',
                  '`engineering/wang_capacity_probe.py`、`engineering/wang_f3ext/standalone/orbit_lookup.cc`'),
    'hk2/probe-rank3': ('M29–M57 的主体过程代码：按里程碑的子目录（`m43` `m44` `m45` `m47` `ebound` `wr` `ft8` …）、一次性补丁脚本（`m36_fix_*.py`、`patch_*.py`、'
                        '`sync_docs_*.py`、`sync_mem_*.py`）、库文件的阶段备份（`*_backup.agda`）、早期生成器（`gen_m37.py`、`gen_m38_*.py`）、'
                        'PROVEN 各节的底稿（`provenNN.md`）、编译与测试日志、F-T8c 盘点脚本的第一版（`ft8/inv_d6*.py`）',
                        '生成器正式版 `engineering/gen_tensor_rank_leaves/`；盘点逻辑 `engineering/oracle_matrix_subspace_gf3.py` 寅'),
    'hk2/verify-stage0': ('证书 v1 的框架 verifier 与独立核对的日志（`.btp` / `.pb.txt` 副本的内容已在仓库, 没有重复搬）', '重跑见 `engineering/wang_f3ext/verify.sh`'),
    'm16exp': ('M16 的探针 `ExpLt.agda`、`ExpSwap.agda`（`CheckM16B/C/D.agda` 已移到检查件目录）', '`engineering/kernel_checks/` 下的 `CheckM16B.agda`、`CheckM16C.agda`、`CheckM16D.agda`'),
    'm17chk': ('M17–M20 检查件的运行记录与三进制 VM 的输出 `out*.txt`', '`engineering/kernel_checks/` 下的 `CheckM17.agda` 到 `CheckM20.agda`'),
    'm17trirv': ('M17 Laderman-23 的三进制 VM 基准件：C 源 `head.c` `tail.c` `ok.c` `neg.c` `probe.c` `pk.c`、汇编出的 `*.trv`、`expect.txt`',
                 '库内对应件 `engineering/trirv/laderman23_gf3.c`（粘贴后的版本）'),
    'm21chk': ('`CheckM21` 的编译日志', '`engineering/kernel_checks/CheckM21.agda`'),
    'm22chk': ('`CheckM22` 的编译日志（检查件与 `~/work/checks` 里那份逐字节相同, 只留一份）', '`engineering/kernel_checks/CheckM22.agda`'),
    'r23fetch': ('M17 的数据与核对：`laderman_r23_Q.json`、`perminov_cn122_r23_Q.json`、`verify.py`、`check_cert.py`，以及发射件 `emitted_laderman.agda` / `trirv_data.c`'
                 '（2026-11-29 核对：与 `engineering/oracle_rank3_witness_gf3.py` 现在的输出逐字节相同）', '`engineering/oracle_rank3_witness_gf3.py`'),
    'rh-audit': ('RH 全称化线（M0–M14）的草稿与探针：`mini/Mini*.agda`、`nc/`（负对照探针）、`ListBounds.backup.agda`、日志；'
                 '另有 OpenAI 论文的阅读笔记 `oai-reading-notes.md` 与 `oai-fetch/`', '正式件在 `src/Sovereign/` 与 `docs/Riemann/`'),
    'oai-math-audit': ('OpenAI 仓库只读审计里自己写的三个文件：`closure.py`（经代理补取文件）、`probe.lean`、`mulEii_emitted.txt`'
                       '（这是 `engineering/oracle_matrix12_lower.py` 的发射块，与它现在的输出逐字节相同）。下载来的 Lean 树没有搬',
                       '`docs/techniques/OpenAI-omega-9-4-*.md`'),
    'wang-shim': ('Wang 框架的调试源码与脚本：`dbg/*.cc`、`orbit5_main.cc`、`f3_problem_check.cc`、`fq_matrix_test_main.cc`、`rank_lower_bound_*_dbg.h`、'
                  '流水线脚本、bazel 中央仓库的辅助脚本、`f2cert.pb.txt`（F₂ 证书文本）、`srcs.txt`', '`engineering/wang_f3ext/`'),
    'wang-f3-fast': ('快路径与 Get 内核调试时的对拍 / 微基准源码（`bench_get.cc`、`dbg_*.cc`、`dup_check*.cc`、`fan_debug.cc`、`hitpos_debug.cc`、`conv_debug.cc`）与 `build_check.sh`',
                     '`engineering/wang_f3ext/standalone/`'),
    'wang-det': ('`run.sh`、`tmpbuild_pristine.sh`（二进制对拍脚本）', '—'),
}
NOT_MOVED = [
    (['/tmp/hk2/hooktest/'], '用来测 pre-commit 钩子的一次性仓库克隆（`origin` 指向本仓库），不是过程代码'),
    (['/tmp/hk2/probe-rank3/ft8/all38.agda'], '过期的生成物草稿：d = 3 的 38 条回溯条目挤在一个模块里的第一版。仓库里是拆分后的版本，`engineering/gen_tensor_rank_leaves/` 可再生'),
    (['/tmp/hk2/probe-rank3/ft8/heavy/', '/tmp/hk2/probe-rank3/ft8/heavy/Data35.agda'], '同类：重条目拆分前的草稿与弃用的「数据模块」方案'),
    (['/tmp/hk2/lit/', '/tmp/lit-check/'], '下载的文献（PDF / arXiv XML / 网页），不是本项目代码'),
    (['/tmp/wang-tensor-rank/'], 'Wang 框架的上游副本（`wcgbg/tensor-rank-lower-bound @ 9db3d21` + `f3_extension.patch`）；按 `engineering/wang_f3ext/README.md` 重新克隆即可'),
    (['/tmp/wang-run/', '/tmp/wang-run-222/', '/tmp/wang-f3/', '/tmp/wang-f3-222/', '/tmp/wang-f3-rebuild/', '/tmp/wang-release-check/', '/tmp/wang-clone-check/'],
     '运行目录与二进制。证书 v1 在 `engineering/wang_f3ext/certs/`；v2 / v3 的 `.btp` 与运行日志在 GitHub Release `wang-f3-certs-20261128`'),
    (['/tmp/oai-math-audit/'], '下载来的 OpenAI Lean 仓库树（自己写的三个文件已搬，见上表）'),
    (['/tmp/bcr-full/', '/tmp/bcr-mirror/', '/tmp/bcr-mirror-full/', '/tmp/bcr-distdir/', '/tmp/distdir/', '/tmp/wang-shim/f2cert.btp'],
     'bazel 中央仓库镜像与分发缓存（bazel 路线在这台机器上放弃）；F₂ 证书的二进制'),
    (['/tmp/gate/'], '`dsh-gate` 登录代理的部署脚本——另一套系统（DSH 服务端），不属于本仓库'),
    (['~/work/wang-f3-certs/', '~/work/wang-f3-release/'], '证书 v2 / v3 的工作副本与 Release 暂存目录，已在 Release 里'),
]


def size_of(paths):
    tot = seen = 0
    for q in paths:
        q = os.path.expanduser(q)
        if not os.path.exists(q):
            continue
        if os.path.isfile(q):
            tot += os.path.getsize(q); seen += 1
            continue
        for dp, _, fs in os.walk(q):
            for f in fs:
                fp = os.path.join(dp, f)
                if not os.path.islink(fp):
                    tot += os.path.getsize(fp); seen += 1
    return tot, seen


def human(b):
    return '%.1f GB' % (b / 1e9) if b >= 1e9 else '%.0f MB' % (b / 1e6) if b >= 1e6 else '%.0f KB' % (b / 1e3)


tot_n = tot_b = 0
rows = []
for d in sorted(DESC):
    n = b = 0
    subs = any(k.startswith(d + '/') for k in DESC)
    for dp, _, fs in os.walk(os.path.join(ARCH, d)):
        if subs and os.path.normpath(dp) != os.path.normpath(os.path.join(ARCH, d)):
            continue          # 有自己条目的子目录单独列, 不在这里重复数
        for f in fs:
            n += 1
            b += os.path.getsize(os.path.join(dp, f))
    assert n > 0, d
    tot_n += n
    tot_b += b
    rows.append('| `%s/` | %d | %.0f | %s | %s |' % (d, n, b / 1e3, DESC[d][0], DESC[d][1]))
top = {d.split('/')[0] for d in DESC}
others = sorted(os.path.relpath(os.path.join(dp, f), ARCH)
                for dp, _, fs in os.walk(ARCH) for f in fs
                if os.path.relpath(dp, ARCH).split('/')[0] not in top | {'_move'})
assert others in ([], ['README.md']), others      # 除 README 外, 归档里每个文件都属于上表的某个目录
mv = sum(len(fs) for _, _, fs in os.walk(os.path.join(ARCH, '_move')))
nm = []
for paths, why in NOT_MOVED:
    b, k = size_of(paths)
    assert k > 0, paths
    nm.append('| %s | %s | %s |' % ('、'.join('`%s`' % q for q in paths), human(b), why))

doc = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'arch_readme_template.md'), encoding='utf-8').read()
doc = doc % {'n': tot_n, 'b': tot_b / 1e6, 'rows': '\n'.join(rows), 'mv': mv, 'nm': '\n'.join(nm)}
out = os.path.join(ARCH, 'README.md')
open(out, 'w', encoding='utf-8').write(doc)
assert open(out, encoding='utf-8').read() == doc
print('README.md: %d 字符; 归档正文 %d 个文件 %.2f MB; _move %d 个' % (len(doc), tot_n, tot_b / 1e6, mv))
