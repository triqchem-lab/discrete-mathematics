# 探针第七步（会话级）: 规范化族里的随机样本。
# 族: m₀ 个点在 H₀ = {x₁₁ = 0} 里, m₁ = 19 − m₀ 个点在外面并规范化成 E₁₁ + h（h ∈ H₀ 非零, 互不相同,
#     且不等于……h = 0 对应 E₁₁ 本身, 也允许）。外面的点 q = E₁₁ + h_q 与点 p = E₁₁ + h_p 一起落进
#     W = U ⊕ ⟨p⟩ ⟺ h_q − h_p ∈ U, 所以整个配置的结构都在 8 维的 H₀ 里。
import random
import sys
import time
from collections import Counter

sys.path.insert(0, '/tmp/hk2/probe')
import probe4 as P4


def random_in_h0(rng):
    while True:
        v = [0] + [rng.randrange(3) for _ in range(8)]
        if any(v[1:]):
            return tuple(v)


def sample(rng, m0):
    pts = []
    seen = set()
    while len(pts) < m0:
        v = random_in_h0(rng)
        if v not in seen:
            seen.add(v)
            pts.append(v)
    while len(pts) < 19:
        h = random_in_h0(rng)
        v = (1,) + h[1:]
        if v not in seen:
            seen.add(v)
            pts.append(v)
    return pts


if __name__ == '__main__':
    tool = P4.P3.Tool()
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 11)
    reps = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    for m0 in (12, 13, 14, 15, 16):
        tot = []
        for t in range(reps):
            pts = sample(rng, m0)
            z, per_dim, viol = tool.config(19, pts)
            hist = Counter((d, n, l) for d, n, l, _ in viol)
            sr = sum(P4.P3.P.rank3(p) for p in pts)
            tot.append(z[1])
            print('m₀ = %d 样本 %d: Σ秩 %d | 候选 %d / 违规 %d / 超出 %d | 逐维: %s'
                  % (m0, t, sr, z[0], z[1], z[2], ' '.join('d%d:%s' % (d, per_dim[d]) for d in sorted(per_dim) if per_dim[d][0])))
            if viol:
                print('      违规 (dim, N, L): ' + ' '.join('%s×%d' % (k, c) for k, c in sorted(hist.items())))
        print('  → m₀ = %d: 违规数 %s' % (m0, tot))
