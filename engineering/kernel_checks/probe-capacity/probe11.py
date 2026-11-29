# 探针第十一步（会话级）: 穷举「秩 1 法向量超平面 H₀ = {x₁₁ = 0} 内部」的 7 维与 6 维子空间的证书界。
# H₀ ≅ F₃⁸。H₀ 里的 7 维子空间 = H₀ 的超平面, 共 (3⁸−1)/2 = 3280 个;
# H₀ 里的 6 维子空间共 [8 choose 2]₃ = 896,260 个（由两条独立的线性条件给出, 按子空间去重）。
# 查表件收到的约束行是 W 自己的基。
import itertools
import sys
import time
from collections import Counter

sys.path.insert(0, '/tmp/hk2/probe')
import probe3 as P3


def null_space(rows):
    M = [list(r) for r in rows if any(x % 3 for x in r)]
    piv = []
    r0 = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r0, len(M)) if M[i][c] % 3), None)
        if p is None:
            continue
        M[r0], M[p] = M[p], M[r0]
        iv = 1 if M[r0][c] == 1 else 2
        M[r0] = [(x * iv) % 3 for x in M[r0]]
        for i in range(len(M)):
            if i != r0 and M[i][c] % 3:
                f = M[i][c]
                M[i] = [(x - f * y) % 3 for x, y in zip(M[i], M[r0])]
        piv.append(c)
        r0 += 1
    free = [c for c in range(len(M[0])) if c not in piv]
    out = []
    for f in free:
        x = [0] * len(M[0])
        x[f] = 1
        for i, p in enumerate(piv):
            x[p] = (-M[i][f]) % 3
        out.append(x)
    return out


def lines_of_F3_8():
    out = []
    for code in range(3 ** 8):
        v = [0] + [(code // (3 ** i)) % 3 for i in range(8)]
        if not any(v):
            continue
        first = next(i for i, x in enumerate(v) if x)
        if v[first] != 1:
            continue
        out.append(tuple(v))
    return out


def key_of(basis):
    return tuple(tuple(r) for r in P3.P.rref([list(r) for r in basis])[0])


if __name__ == '__main__':
    tool = P3.Tool()
    L = lines_of_F3_8()
    print('H₀ 里规范化的直线数: %d (应为 3280)' % len(L))
    assert len(L) == 3280
    # ---- 7 维: 每条直线给一个超平面 ----
    qs = [null_space([[1, 0, 0, 0, 0, 0, 0, 0, 0], list(v)]) for v in L]
    assert all(len(q) == 7 for q in qs)
    ans = tool.ask(qs)
    hist = Counter(b for b, p, qe, se in ans)
    print('H₀ 内 7 维子空间（全部 3280 个）的 L(W^⊥): ' + '  '.join('L=%d: %d' % (b, c) for b, c in sorted(hist.items())))
    ok = sum(tool.check_witness(q, b, p, qe, se) for q, (b, p, qe, se) in zip(qs[:40], ans[:40]))
    print('  见证复核 %d/40' % ok)
    assert ok == 40
    # ---- 6 维: 每对线性无关的直线给一个余维 2 的子空间 ----
    t0 = time.time()
    seen = {}
    qs = []
    metakeys = []
    for a, b in itertools.combinations(L, 2):
        rk = P3.P.rank_of([list(a), list(b)])
        if rk < 2:
            continue
        w = null_space([[1, 0, 0, 0, 0, 0, 0, 0, 0], list(a), list(b)])
        k = key_of(w)
        if k in seen:
            continue
        seen[k] = len(qs)
        qs.append(w)
    print('H₀ 内 6 维子空间个数: %d (应为 [8c2]₃ = 896260), 用时 %.0fs' % (len(qs), time.time() - t0))
    assert len(qs) == 896260
    hist = Counter()
    pos = Counter()
    t1 = time.time()
    B = 5000
    for s in range(0, len(qs), B):
        for (b, p, qe, se) in tool.ask(qs[s:s + B], chunk=250):
            hist[b] += 1
            pos[p] += 1
    print('H₀ 内 6 维子空间（全部 %d 个）的 L(W^⊥): ' % len(qs) + '  '.join('L=%d: %d' % (b, c) for b, c in sorted(hist.items()))
          + '   | 用时 %.0fs | 涉及的证书轨道数 %d' % (time.time() - t1, len(pos)))
    print('  逐轨道计数（证书位置: 个数）:', ' '.join('%d:%d' % kv for kv in sorted(pos.items())))
