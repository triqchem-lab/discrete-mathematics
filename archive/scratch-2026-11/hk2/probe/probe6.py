# 探针第六步（会话级, 修正版）: 落在给定超平面 H₀ 内的子空间 W 的 L(W^⊥) 分布。
# 码表事实: [19,9]₃ 的最大最小距离是 7 ⇒ 任何 19 点配置必有超平面含 ≥ 12 个点,
# 其法向量必须是秩 ≤ 2 的矩阵。把 H₀ 规范化为 {x₁₁ = 0}（秩 1）或 {x₁₁ + x₂₂ = 0}（秩 2）。
# 问题: H₀ 里面的 d 维 W, 其零化子 W^⊥ 的证书界是否比「无约束随机 d 维 W」更齐整?
import random
import sys
from collections import Counter

sys.path.insert(0, '/tmp/hk2/probe')
import probe3 as P3


def rref_key(rows):
    return tuple(P3.P.rref([list(r) for r in rows])[0])


def random_in(rng, hyperplane, d):
    """H₀ 里的随机 d 维子空间（H₀ 由一个法向量给出: 与法向量正交的非零向量）"""
    while True:
        rows = []
        while len(rows) < d:
            v = [rng.randrange(3) for _ in range(9)]
            if not any(v):
                continue
            if sum(a * b for a, b in zip(v, hyperplane)) % 3:
                continue
            rows.append(v)
        b = rref_key(rows)
        if len(b) == d:
            return [list(r) for r in b]


def random_subspace(rng, d):
    while True:
        rows = []
        while len(rows) < d:
            v = [rng.randrange(3) for _ in range(9)]
            if any(v):
                rows.append(v)
        b = rref_key(rows)
        if len(b) == d:
            return [list(r) for r in b]


if __name__ == '__main__':
    tool = P3.Tool()
    rng = random.Random(7)
    N = 400
    fams = [('无约束', None),
            ('H₀ = {x₁₁ = 0} (秩 1 法向量)', [1, 0, 0, 0, 0, 0, 0, 0, 0]),
            ('H₀ = {x₁₁ + x₂₂ = 0} (秩 2 法向量)', [1, 0, 0, 0, 1, 0, 0, 0, 0])]
    print('落在 H₀ 内的 d 维 W: L(W^⊥) 分布 (每档 %d 个随机样本); 括号里是 r = 19 时的上限 cap = 19 − L' % N)
    for d in range(2, 9):
        print('--- dim W = %d  (cap_min = %d)' % (d, P3.P.CAPMIN[d]))
        for name, normal in fams:
            qs = []
            while len(qs) < N:
                qs.append(random_in(rng, normal, d) if normal else random_subspace(rng, d))
            ans = tool.ask(qs)
            hist = Counter(b for b, p, qe, se in ans)
            bad = sum(c for b, c in hist.items() if P3.P.CAPMIN[d] + 1 > 19 - b)  # cap 低于「最少需要的 N」无关紧要; 这里给完整分布
            ok = sum(tool.check_witness(q, b, p, qe, se) for q, (b, p, qe, se) in zip(qs[:25], ans[:25]))
            print('  %-34s ' % name + '  '.join('L=%d(cap %2d): %3d' % (b, 19 - b, c) for b, c in sorted(hist.items()))
                  + '  | 见证复核 %d/25' % ok)
