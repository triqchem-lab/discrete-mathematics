# 核对外部分析（会话级）: 两件可量化的事。
#   (a) 随机 19 点配置的违规里, 「7 维 + 恰 8 个点 + L = 12」这一类占多少?（外部说法: 唯一的结构性瓶颈）
#   (b) 证书里 L = 12 的那个平面轨道的代表元: 它是不是「正则幂零束」（A⁻¹B 是单个 3×3 若尔当块的幂零矩阵）?
import os
import random
import sys
from collections import Counter

sys.path.insert(0, '/Users/zesheng/work/discrete-mathematics/engineering')
import wang_capacity_probe as P

BIN = '/tmp/hk2/probe/orbit_lookup_repo'


def class_of(d, n, l):
    if d == 7 and n == 8 and l == 12:
        return '7维·恰8点·L=12'
    if d == 7:
        return '7维·其余'
    if d == 8:
        return '8维(超平面)'
    if d == 6:
        return '6维'
    return 'dim ≤ 5'


if __name__ == '__main__':
    orbits = P.load_orbits()
    # ---- (b) ----
    bad = [o for o in orbits if o['codim'] == 7 and o['bound'] == 12]
    print('(b) 余维 7（W 是 7 维）且 L = 12 的轨道: %d 个, 证书位置 %s' % (len(bad), [o['index'] for o in bad]))
    # 它的约束行张成 W（7 维）; W^⊥ 才是那个平面。求 W^⊥ 的一组基。
    rows = bad[0]['rows']
    perp = P.rref([])[0] if False else None
    # 零空间: {x : 行·x = 0}
    M = [list(r) for r in rows]
    piv = []
    r0 = 0
    for c in range(9):
        p_ = next((i for i in range(r0, len(M)) if M[i][c] % 3), None)
        if p_ is None:
            continue
        M[r0], M[p_] = M[p_], M[r0]
        iv = 1 if M[r0][c] == 1 else 2
        M[r0] = [(x * iv) % 3 for x in M[r0]]
        for i in range(len(M)):
            if i != r0 and M[i][c] % 3:
                f = M[i][c]
                M[i] = [(x - f * y) % 3 for x, y in zip(M[i], M[r0])]
        piv.append(c)
        r0 += 1
    free = [c for c in range(9) if c not in piv]
    basis = []
    for f in free:
        x = [0] * 9
        x[f] = 1
        for i, p_ in enumerate(piv):
            x[p_] = (-M[i][f]) % 3
        basis.append(tuple(x))
    print('    平面 W^⊥ 的一组基（行主序 9 位）:', [''.join(map(str, b)) for b in basis])
    # 用查表件确认: 以这个平面为零化子的 7 维 W 的界 = 12
    with P.LookupTool(BIN) as tool:
        # 平面自己的零化子（7 维）
        M2 = [list(b) for b in basis]
        piv = []
        r0 = 0
        for c in range(9):
            p_ = next((i for i in range(r0, len(M2)) if M2[i][c] % 3), None)
            if p_ is None:
                continue
            M2[r0], M2[p_] = M2[p_], M2[r0]
            iv = 1 if M2[r0][c] == 1 else 2
            M2[r0] = [(x * iv) % 3 for x in M2[r0]]
            for i in range(len(M2)):
                if i != r0 and M2[i][c] % 3:
                    f = M2[i][c]
                    M2[i] = [(x - f * y) % 3 for x, y in zip(M2[i], M2[r0])]
            piv.append(c)
            r0 += 1
        free2 = [c for c in range(9) if c not in piv]
        perp = []
        for f in free2:
            x = [0] * 9
            x[f] = 1
            for i, p_ in enumerate(piv):
                x[p_] = (-M2[i][f]) % 3
            perp.append(x)
        assert len(perp) == 7
        print('    以它为零化子的 7 维子空间的证书界（查表）:', tool.ask([perp])[0][:2])
        # ---- (a) ----
        rng = random.Random(4242)
        agg = Counter()
        tot = 0
        for t in range(4):
            pts = P.random_config(rng)
            z, per_dim, viol = tool.config(19, pts)
            c = Counter(class_of(d, n, l) for d, n, l in viol)
            # 逐条明细最多打印 2000 条, 这里每个配置都不到
            assert sum(c.values()) == z[1]
            agg.update(c)
            tot += z[1]
        print('(a) 4 个随机 19 点配置, 共 %d 处违规, 按类:' % tot)
        for k, v in agg.most_common():
            print('    %-16s %5d  (%.0f%%)' % (k, v, 100.0 * v / tot))
