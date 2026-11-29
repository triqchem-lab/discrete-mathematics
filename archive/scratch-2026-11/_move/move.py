#!/usr/bin/env python3
"""把 /tmp 与 ~/work/checks 下的过程代码搬进仓库（2026-11-29, macOS → Linux 交接）。

规则全部写在这个文件里; 每个候选文件的处置写进 MANIFEST.tsv（搬 / 不搬 + 原因）, 搬了的逐文件校验哈希。
用法: move.py <仓库根> [--dry]
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys

TMP = '/private/tmp'
REPO = os.path.abspath(sys.argv[1])
DRY = '--dry' in sys.argv[2:]
ARCH_REL = 'archive/scratch-2026-11'
KC_REL = 'engineering/kernel_checks'
ARCH = os.path.join(REPO, ARCH_REL)
KC = os.path.join(REPO, KC_REL)
SRC_CHECKS = '~/work/checks'            # 内核检查件的原位置（不在 /tmp）
CHECKS_ROOT = os.path.expanduser(SRC_CHECKS)

TMP_DIRS = ['hk2', 'm16exp', 'm17chk', 'm17trirv', 'm21chk', 'm22chk', 'r23fetch',
            'rh-audit', 'wang-shim', 'wang-f3-fast', 'wang-det']
OAI_FILES = ['closure.py', 'probe.lean', 'mulEii_emitted.txt']
SKIP_DIRS = {'hk2/hooktest': '仓库克隆（测钩子用的一次性副本）, 不是过程代码',
             'hk2/lit': '下载的文献（PDF / arXiv XML）, 不是本项目代码',
             'hk2/move': '搬运脚本本身, 另行放进 _move/'}
SKIP_FILES = {'hk2/probe-rank3/ft8/all38.agda': '过期的生成物草稿（38 条未拆分的单模块, 65 MB; 仓库里是拆分后的版本, 生成器可再生）',
              'hk2/probe-rank3/ft8/heavy/Data35.agda': '过期的生成物草稿（「数据模块」方案, 已弃用）',
              'hk2/probe-rank3/ft8/heavy/TensorRankLeaves3Heavy35GF3.agda': '过期的生成物草稿（轨道 35 未拆分, 仓库里是 Data + Part0/1/2）'}
KC_FROM_TMP = re.compile(r'^(m16exp/CheckM16[BCD]|m17chk/CheckM(17|18|19|20)|m21chk/CheckM21|m22chk/CheckM22)\.agda$')
SKIP_EXT = {'.agdai': '编译产物', '.pyc': '编译产物', '.o': '编译产物'}


def blob_sha(path):
    h = hashlib.sha1()
    size = os.path.getsize(path)
    h.update(b'blob %d\0' % size)
    with open(path, 'rb') as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def is_binary(path):
    with open(path, 'rb') as f:
        return b'\0' in f.read(1024)


out = subprocess.run(['git', '-C', REPO, 'ls-files', '-s', '-z'], capture_output=True, check=True).stdout
repo = {}
for ent in out.split(b'\0'):
    if ent:
        meta, path = ent.split(b'\t', 1)
        repo.setdefault(meta.split()[1].decode(), []).append(path.decode())

kc_hashes = {}
for dp, _, fs in os.walk(CHECKS_ROOT):
    for f in fs:
        p = os.path.join(dp, f)
        kc_hashes.setdefault(blob_sha(p), []).append(os.path.relpath(p, CHECKS_ROOT))

plan = []       # (src, dst or None, size, disposition)
for d in TMP_DIRS:
    for root, dirs, files in os.walk(os.path.join(TMP, d)):
        dirs.sort()
        for f in sorted(files):
            p = os.path.join(root, f)
            rel = os.path.relpath(p, TMP)
            if os.path.islink(p):
                plan.append((p, None, 0, '不搬: 符号链接 → ' + os.readlink(p)))
                continue
            size = os.path.getsize(p)
            base = os.path.basename(rel)
            top = '/'.join(rel.split('/')[:2]) if rel.startswith('hk2/') else d
            if top in SKIP_DIRS:
                plan.append((p, None, size, '不搬: ' + SKIP_DIRS[top])); continue
            if rel in SKIP_FILES:
                plan.append((p, None, size, '不搬: ' + SKIP_FILES[rel])); continue
            if base.startswith('commit-') or base.startswith('commit_'):
                plan.append((p, None, size, '不搬: 提交说明（已在 git log 里）')); continue
            if '__pycache__' in rel.split('/') or base == '.DS_Store':
                plan.append((p, None, size, '不搬: 缓存 / 系统文件')); continue
            ext = os.path.splitext(rel)[1]
            if ext in SKIP_EXT:
                plan.append((p, None, size, '不搬: ' + SKIP_EXT[ext])); continue
            if is_binary(p) and not (rel.startswith('m17trirv/') and ext == '.trv'):
                plan.append((p, None, size, '不搬: 二进制（编译产物; 源码与构建脚本已搬）')); continue
            sha = blob_sha(p)
            if sha in repo:
                plan.append((p, None, size, '不搬: 内容已在仓库 ' + repo[sha][0])); continue
            m = KC_FROM_TMP.match(rel)
            if m:
                if sha in kc_hashes:
                    plan.append((p, None, size, '不搬: 与 kernel_checks/' + kc_hashes[sha][0] + ' 相同')); continue
                plan.append((p, os.path.join(KC, base), size, '搬 → ' + KC_REL + '/' + base)); continue
            if rel == 'hk2/dupscan.py':      # 写新件前的重名扫描是常用工具 → engineering/
                plan.append((p, os.path.join(REPO, 'engineering', 'dupscan.py'), size, '搬 → engineering/dupscan.py')); continue
            plan.append((p, os.path.join(ARCH, rel), size, '搬 → ' + ARCH_REL + '/' + rel))
for f in OAI_FILES:
    p = os.path.join(TMP, 'oai-math-audit', f)
    if os.path.isfile(p):
        plan.append((p, os.path.join(ARCH, 'oai-math-audit', f), os.path.getsize(p), '搬 → ' + ARCH_REL + '/oai-math-audit/' + f))
for root, dirs, files in os.walk(CHECKS_ROOT):
    dirs.sort()
    for f in sorted(files):
        p = os.path.join(root, f)
        rel = os.path.relpath(p, CHECKS_ROOT)
        if os.path.islink(p) or f == '.DS_Store' or '__pycache__' in rel.split('/'):
            plan.append((p, None, 0, '不搬: 符号链接 / 缓存 / 系统文件')); continue
        size = os.path.getsize(p)
        if f.startswith('commit-') or f.startswith('commit_'):
            plan.append((p, None, size, '不搬: 提交说明（已在 git log 里）')); continue
        if os.path.splitext(f)[1] in SKIP_EXT:
            plan.append((p, None, size, '不搬: ' + SKIP_EXT[os.path.splitext(f)[1]])); continue
        if is_binary(p):
            plan.append((p, None, size, '不搬: 二进制')); continue
        sha = blob_sha(p)
        if sha in repo:
            plan.append((p, None, size, '不搬: 内容已在仓库 ' + repo[sha][0])); continue
        if f == 'README.txt':
            plan.append((p, None, size, '不搬: 改写成 kernel_checks/README.md（命令改成与机器无关的写法）')); continue
        plan.append((p, os.path.join(KC, rel), size, '搬 → ' + KC_REL + '/' + rel))

moved = [x for x in plan if x[1]]
assert len({os.path.relpath(x[1], REPO) for x in moved}) == len(moved), '目标路径重复'
print('候选 %d 个; 搬 %d 个 (%.2f MB); 不搬 %d 个' % (len(plan), len(moved), sum(x[2] for x in moved) / 1e6, len(plan) - len(moved)))
import collections
reason = collections.Counter(x[3].split(':')[1].strip().split(' ')[0] for x in plan if not x[1])
for k, n in reason.most_common():
    print('  不搬 %-28s %5d' % (k, n))
dest = collections.Counter()
for x in moved:
    r = os.path.relpath(x[1], REPO).split('/')
    dest['/'.join(r[:3]) if r[0] == 'archive' and len(r) > 3 else '/'.join(r[:2])] += 1
for k, n in sorted(dest.items()):
    print('  %-44s %5d' % (k, n))
if os.environ.get('MOVE_DUMP'):
    with open(os.environ['MOVE_DUMP'], 'w', encoding='utf-8') as f:
        for x in moved:
            f.write('%s\t%s\n' % (x[0], x[1]))
if DRY:
    sys.exit(0)

for src, dst, size, _ in moved:
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    assert not os.path.exists(dst), dst
    shutil.copy2(src, dst)
    assert os.path.getsize(dst) == size == os.path.getsize(src)
    assert blob_sha(dst) == blob_sha(src)
md = os.path.join(ARCH, '_move')
os.makedirs(md, exist_ok=True)
with open(os.path.join(md, 'MANIFEST.tsv'), 'w', encoding='utf-8') as f:
    f.write('源路径\t仓库路径\t字节\t处置\n')
    for src, dst, size, disp in sorted(plan, key=lambda x: x[0]):
        f.write('%s\t%s\t%d\t%s\n' % (src, os.path.relpath(dst, REPO) if dst else '', size, disp))
shutil.copy2(os.path.abspath(__file__), os.path.join(md, 'move.py'))
n = sum(1 for line in open(os.path.join(md, 'MANIFEST.tsv'), encoding='utf-8')) - 1
assert n == len(plan), (n, len(plan))
print('已搬 %d 个文件, 逐文件哈希校验通过; 清单 %d 行' % (len(moved), n))
