#!/usr/bin/env python3
"""搬运后改写仓库里的路径引用（2026-11-29）。每条替换都断言命中数; 改写后逐个核对引用的路径在仓库里存在。"""
import os
import re
import sys

REPO = sys.argv[1]
A = 'archive/scratch-2026-11'
K = 'engineering/kernel_checks'


def rw(rel, pairs):
    p = os.path.join(REPO, rel)
    s = open(p, encoding='utf-8').read()
    for old, new, n in pairs:
        c = s.count(old)
        assert c == n, (rel, old, c, n)
        s = s.replace(old, new)
    assert s != open(p, encoding='utf-8').read()
    open(p, 'w', encoding='utf-8').write(s)
    t = open(p, encoding='utf-8').read()
    assert t == s
    print('%-62s %d → %d 字符' % (rel, len(open(p, encoding='utf-8').read()), len(t)))


# 1. 生成器: 从 /tmp 导入 lin3 → 从本目录导入（两份 lin3.py 内容相同, 已 diff 核对）
rw('engineering/gen_tensor_rank_leaves/gen_m55.py', [
    ("sys.path.insert(0, '/tmp/hk2/probe-rank3/m45')\n",
     "sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))     # lin3.py 与本文件同目录\n", 1)])

# 2. 测试的说明文字: 检查件现在在 engineering/kernel_checks/
for rel in ('engineering/tests/test_oracle_matrix_subspace_gf3.py',
            'engineering/tests/test_oracle_matrix_hyperplane_gf3.py'):
    p = os.path.join(REPO, rel)
    s = open(p, encoding='utf-8').read()
    n1 = s.count('~/work/checks/')
    s2 = s.replace('~/work/checks/README.txt', K + '/README.md').replace('~/work/checks/', K + '/')
    old = '（不在仓库里）'
    n2 = s2.count(old)
    s2 = s2.replace(old, '（在 `engineering/kernel_checks/`，不属于库）')
    assert n1 > 0
    open(p, 'w', encoding='utf-8').write(s2)
    t = open(p, encoding='utf-8').read()
    assert t == s2 and '~/work/checks' not in t
    print('%-62s 路径 %d 处, 「不在仓库里」%d 处' % (rel, n1, n2))

# 3. PROVEN 与立项书: /tmp 与 ~/work 的路径 → 仓库里的新位置
for rel in ('PROVEN.md', 'docs/plan/matrix-rank-line-plan.md'):
    p = os.path.join(REPO, rel)
    s = open(p, encoding='utf-8').read()
    before = s
    n_chk = s.count('~/work/checks/README.txt')
    s = s.replace('~/work/checks/README.txt', K + '/README.md')
    n_chk += s.count('~/work/checks')
    s = s.replace('~/work/checks', K)
    n_kc = sum(s.count('/tmp/%s/Check' % d) for d in ('m17chk', 'm21chk', 'm22chk', 'm16exp'))
    for d in ('m17chk', 'm21chk', 'm22chk', 'm16exp'):
        s = re.sub(r'/tmp/%s/(Check[A-Za-z0-9]+\.agda)' % d, K + r'/\1', s)
    n_arc = s.count('/tmp/hk2/')
    s = s.replace('/tmp/hk2/', A + '/hk2/')
    assert s != before
    open(p, 'w', encoding='utf-8').write(s)
    t = open(p, encoding='utf-8').read()
    assert t == s and '/tmp/hk2' not in t and '~/work/checks' not in t
    print('%-62s 检查件 %d 处, 其中 /tmp 下的检查件 %d 处, 过程代码 %d 处' % (rel, n_chk, n_kc, n_arc))

# 4. 核对: 这三个文件与两个测试里引用的新路径都必须存在
bad = 0
pat = re.compile(r'(?:%s|%s)/[A-Za-z0-9_./*-]+' % (re.escape(A), re.escape(K)))
for rel in ('PROVEN.md', 'docs/plan/matrix-rank-line-plan.md',
            'engineering/tests/test_oracle_matrix_subspace_gf3.py',
            'engineering/tests/test_oracle_matrix_hyperplane_gf3.py'):
    s = open(os.path.join(REPO, rel), encoding='utf-8').read()
    refs = sorted(set(pat.findall(s)))
    miss = [r for r in refs if '*' not in r and not os.path.exists(os.path.join(REPO, r))]
    print('%-62s 引用新路径 %d 个, 不存在 %d 个 %s' % (rel, len(refs), len(miss), miss))
    bad += len(miss)
sys.exit(1 if bad else 0)
