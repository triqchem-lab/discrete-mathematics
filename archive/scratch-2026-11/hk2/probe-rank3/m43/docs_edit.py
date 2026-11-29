#!/usr/bin/env python3
# 立项书 + 检查件 README 的更新。TESTS 环境变量给全量测试的读数（"N 项, T 秒"）。
import os
import sys

ROOT = '/Users/zesheng/work/discrete-mathematics'
TESTS = os.environ.get('TESTS', '（待填）')


def rw(path, fn):
    s = open(path, encoding='utf-8').read()
    n0 = len(s.encode('utf-8'))
    s2 = fn(s)
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(s2)
    print('%s: %d → %d 字节' % (os.path.basename(path), n0, len(s2.encode('utf-8'))))


def plan(s):
    L = s.split('\n')
    i = next(k for k, l in enumerate(L) if l.startswith('| **F-T7s** |'))
    assert L[i].rstrip().endswith('|'), L[i][-40:]
    assert 'M43' not in L[i]
    add = ('。**2026-11-29 续: ✅ M42 `TensorRankForcedGenGF3.agda`（189 行, 通用骨架: arith₃ / ★ span-bound / ★ module Normalize3）+ '
           '✅ M43 `TensorRankForced3bGF3.agda`（293 行）——证书另一条 forced 条目轨道 20（余维 6, V₂₀ = span{E₁₂ + 2·E₂₀, E₂₁, E₂₂}）上的张量至少 12 项'
           '（★★ `V₂₀-bound`; 初等机制 5 / 6）。复用读数（按声明实测）: M41 里通用性的约 135 行在 M43 里是约 16 行接线, 且同一个 Normalize3 也接受轨道 5 的读法'
           '（检查件 ⑤）; 但张成嵌入约 120 行是每个轨道自己的工作, 没有复用。PROVEN §三十一。证书的 forced 2 条至此全部有原型')
    L[i] = L[i].rstrip()[:-1].rstrip() + add + ' |'
    j = next(k for k, l in enumerate(L) if l.startswith('F-T4 ✅ → F-T5 ✅ → F-T6 ✅'))
    assert 'M43' not in L[j]
    L[j] = L[j].rstrip() + ('→ **M42 / M43 ✅（2026-11-29, PROVEN §三十一）**: forced product 的通用骨架 + 证书轨道 20 上的 12 ≤ r'
                            '（forced 2 条全部进内核; 主定理不能用 with 写, 显式投影 3 秒）')
    return '\n'.join(L)


rw(os.path.join(ROOT, 'docs/plan/matrix-rank-line-plan.md'), plan)


def readme(s):
    anchor = 'CheckTensorRankForced3.agda   # PROVEN §三十 (M41 forced product 试验田: 轨道 5 上 9 ≤ r; Laderman 的限制上 9 ≤ 23; 8 项 ⟹ ⊥; 初等机制只给 4)\n'
    assert s.count(anchor) == 1
    new = anchor + ('  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckTensorRankForced3b.agda  # PROVEN §三十一 (M43 forced product 轨道 20: 12 ≤ r; Laderman 的限制上 12 ≤ 23; 11 项 ⟹ ⊥; 初等机制只给 5; ⑤ M42 的通用 Normalize3 接受轨道 5 的读法)\n')
    return s.replace(anchor, new)


rw(os.path.expanduser('~/work/checks/README.txt'), readme)
