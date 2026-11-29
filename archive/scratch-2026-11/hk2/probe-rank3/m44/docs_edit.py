#!/usr/bin/env python3
# PROVEN §三十二 + §三十/§三十一 的指针; 立项书; 检查件 README。读入 → 改 → 写, 每个锚点恰一次。
import os

ROOT = '/Users/zesheng/work/discrete-mathematics'


def rw(path, pairs, append=None):
    s = open(path, encoding='utf-8').read()
    n0 = len(s.encode('utf-8'))
    for a, b in pairs:
        assert s.count(a) == 1, (os.path.basename(path), a[:50], s.count(a))
        s = s.replace(a, b)
    if append:
        assert '## 三十二、' not in s
        s = s.rstrip('\n') + '\n' + append
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(s)
    print('%s: %d → %d 字节' % (os.path.basename(path), n0, len(s.encode('utf-8'))))


add = open('/tmp/hk2/probe-rank3/m44/proven_add.md', encoding='utf-8').read()
assert add.startswith('\n## 三十二、')
rw(os.path.join(ROOT, 'PROVEN.md'), [
    ("- 9 是下界，不是 T₅ 的真实秩的断言 [直觉·未验证：没有算过 T₅ 的真实秩]。\n",
     "- 9 是下界，不是 T₅ 的真实秩的断言 [直觉·未验证：没有算过 T₅ 的真实秩]。（2026-11-29 更新：已算出，真实秩恰为 9，见 §三十二。）\n"),
    ("- 12 是下界，不是 T₂₀ 的真实秩的断言 [直觉·未验证：没有算过 T₂₀ 的真实秩]。\n",
     "- 12 是下界，不是 T₂₀ 的真实秩的断言 [直觉·未验证：没有算过 T₂₀ 的真实秩]。（2026-11-29 更新：已算出，真实秩恰为 12，见 §三十二。）\n"),
], append=add)

L = open(os.path.join(ROOT, 'docs/plan/matrix-rank-line-plan.md'), encoding='utf-8').read().split('\n')
i = next(k for k, l in enumerate(L) if l.startswith('| **F-T7s** |'))
assert 'M44' not in L[i] and L[i].rstrip().endswith('|')
L[i] = L[i].rstrip()[:-1].rstrip() + ('。**2026-11-29 再续: ✅ M44 `TensorRankForcedExactGF3.agda`（212 行）——两片叶子的精确秩: T₂₀ 的秩恰为 12、T₅ 的秩恰为 9'
                                      '（★★ `T₂₀-min` / `T₅-min` = ★ module DiagBlock 的 P·3 项分解 + M43 / M41 的下界; 证书这两片 forced 叶子的界是紧的）。PROVEN §三十二 |')
j = next(k for k, l in enumerate(L) if l.startswith('F-T4 ✅ → F-T5 ✅ → F-T6 ✅'))
assert 'M44' not in L[j]
L[j] = L[j].rstrip() + '→ **M44 ✅（2026-11-29, PROVEN §三十二）**: 两片叶子的精确秩（T₂₀ 恰为 12, T₅ 恰为 9）'
with open(os.path.join(ROOT, 'docs/plan/matrix-rank-line-plan.md'), 'w', encoding='utf-8') as fh:
    fh.write('\n'.join(L))
print('matrix-rank-line-plan.md 已更新')

rw(os.path.expanduser('~/work/checks/README.txt'), [(
    'CheckTensorRankForced3b.agda  # PROVEN §三十一 (M43 forced product 轨道 20: 12 ≤ r; Laderman 的限制上 12 ≤ 23; 11 项 ⟹ ⊥; 初等机制只给 5; ⑤ M42 的通用 Normalize3 接受轨道 5 的读法)\n',
    'CheckTensorRankForced3b.agda  # PROVEN §三十一 (M43 forced product 轨道 20: 12 ≤ r; Laderman 的限制上 12 ≤ 23; 11 项 ⟹ ⊥; 初等机制只给 5; ⑤ M42 的通用 Normalize3 接受轨道 5 的读法)\n'
    '  ~/.local/bin/agda --no-write-interfaces -i src -i ~/work/checks ~/work/checks/CheckTensorRankForcedExact.agda # PROVEN §三十二 (M44 精确秩: T₂₀ 的 12 项分解与 11 项 ⟹ ⊥ 并排; T₅ 的 9 项分解与 8 项 ⟹ ⊥; 分解的读数由内核归约给出)\n')])
