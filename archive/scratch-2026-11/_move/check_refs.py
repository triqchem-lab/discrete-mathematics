"""核对: PROVEN / 立项书 / 两个测试里引用的仓库内新路径都必须存在, 且不再出现 /tmp/hk2 与 ~/work/checks。"""
import os, re, sys
REPO = sys.argv[1]
A, K = 'archive/scratch-2026-11', 'engineering/kernel_checks'
pat = re.compile(r'(?:%s|%s)/[A-Za-z0-9_./*-]+' % (re.escape(A), re.escape(K)))
bad = 0
for rel in ('PROVEN.md', 'docs/plan/matrix-rank-line-plan.md',
            'engineering/tests/test_oracle_matrix_subspace_gf3.py',
            'engineering/tests/test_oracle_matrix_hyperplane_gf3.py',
            'engineering/gen_tensor_rank_leaves/gen_m55.py'):
    s = open(os.path.join(REPO, rel), encoding='utf-8').read()
    refs = sorted(set(pat.findall(s)))
    miss = [r for r in refs if '*' not in r and not os.path.exists(os.path.join(REPO, r))]
    stale = len(re.findall(r'/tmp/hk2|~/work/checks', s))
    print('%-62s 引用新路径 %d 个, 不存在 %d 个 %s; 旧路径残留 %d' % (rel, len(refs), len(miss), miss, stale))
    bad += len(miss) + stale
sys.exit(1 if bad else 0)
