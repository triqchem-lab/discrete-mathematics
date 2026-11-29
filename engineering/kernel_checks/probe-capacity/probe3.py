# 探针第三步（会话级）: 验证 C 命令（自顶向下枚举的容量检查）。
#   1. 自检重复一遍。
#   2. 两套完备枚举互相印证: C 命令（自顶向下取超平面）与 probe2.full_check（子集枚举, 纯 Python）
#      对同一随机配置给出的违规多重集 (dim, N, L) 必须相同。
#   3. 强验证: Laderman 的真实 23 项分解的首因子, 在 r = 23 下必须零违规
#      （真实分解一定满足容量约束; 有违规就是推导或工具有错）。
#   4. 同一组 23 个首因子在更小的 r 下: 容量约束能排除到哪一步（只是观察）。
import random
import sys
import time
from collections import Counter

sys.path.insert(0, '/tmp/hk2/probe')
sys.path.insert(0, 'engineering')
import probe2 as P


class Tool(P.Lookup):
    def config(self, r, points):
        self.p.stdin.write('C %d %d %s\n' % (r, len(points), ' '.join(''.join(map(str, p)) for p in points)))
        self.p.stdin.flush()
        per_dim = {}
        viol = []
        while True:
            line = self.p.stdout.readline()
            if not line:
                raise RuntimeError('tool died')
            f = line.split()
            if f[0] == 'D':
                per_dim[int(f[1])] = (int(f[2]), int(f[3]))
            elif f[0] == 'V':
                viol.append((int(f[1]), int(f[2]), int(f[3]), int(f[4])))
            elif f[0] == 'Z':
                return (int(f[1]), int(f[2]), int(f[3])), per_dim, viol


def laderman_first_factors():
    import oracle_rank3_witness_gf3 as O
    n = len(O.LAD['U'][0])
    return [tuple(O.LAD['U'][x][k] % 3 for x in range(9)) for k in range(n)]


if __name__ == '__main__':
    tool = Tool()
    rng = random.Random(20261128)
    # ---- 1. 自检 ----
    tool.p.stdin.write('S 7 4\n')
    tool.p.stdin.flush()
    print('自检 (种子 7, 每条目 4 个随机群像):', tool.p.stdout.readline().strip())
    # ---- 2. 两套枚举互证 ----
    print()
    print('互证: C 命令 vs 纯 Python 子集枚举 (r = 19, 随机配置)')
    for trial in range(2):
        pts = P.random_config(rng)
        t0 = time.time()
        z, per_dim, viol = tool.config(19, pts)
        t1 = time.time()
        # Python 侧: 子集枚举（与 C 命令不同的完备方法）
        pyviol = Counter()
        cand = {}
        import itertools
        by_size = {}
        for d in range(1, 9):
            by_size.setdefault(P.SUBSET_SIZE[d], []).append(d)
        for size, ds in sorted(by_size.items()):
            for S in itertools.combinations(range(len(pts)), size):
                rows = [pts[i] for i in S]
                rk = P.rank_of(rows)
                if rk in ds:
                    cand.setdefault(tuple(P.rref(rows)[0]), rk)
        answers = tool.ask([list(k) for k in cand])
        for key, d, (bound, pos, qe, se) in zip(cand, cand.values(), answers):
            piv = [next(i for i, x in enumerate(row) if x) for row in key]
            nw = sum(1 for p in pts if P.in_span(p, key, piv))
            if nw + bound > 19:
                pyviol[(d, nw, bound)] += 1
        t2 = time.time()
        cviol = Counter((d, n, l) for d, n, l, _ in viol)
        print('  配置 %d: C 命令 候选 %d / 违规 %d / 超出 %d (%.2fs) | Python 枚举 候选 %d / 违规 %d (%.1fs) | 违规多重集逐项相同: %s'
              % (trial, z[0], z[1], z[2], t1 - t0, len(cand), sum(pyviol.values()), t2 - t1, cviol == pyviol))
        assert cviol == pyviol, (sorted(cviol.items())[:5], sorted(pyviol.items())[:5])
    # ---- 3. Laderman 强验证 ----
    print()
    lad = laderman_first_factors()
    assert len(lad) == 23
    sr = sum(P.rank3(p) for p in lad)
    print('Laderman 23 个首因子: Σ rank = %d (Δ = %d)' % (sr, sr - 27))
    z, per_dim, viol = tool.config(23, lad)
    print('  r = 23: 候选 %d / 违规 %d / 超出 %d | 逐维 (候选, 违规): %s' % (z[0], z[1], z[2], {d: per_dim[d] for d in sorted(per_dim)}))
    assert z[1] == 0, 'Laderman 的真实分解出现容量违规 —— 推导或工具有错: %s' % viol[:5]
    print('  ✓ 真实分解零违规')
    # ---- 4. 同一组首因子在更小的 r 下 ----
    print()
    print('同一组 23 个首因子, 更小的 r:')
    for r in (22, 21, 20, 19):
        z, per_dim, viol = tool.config(r, lad)
        print('  r = %d: 候选 %d / 违规 %d / 超出 %d | 逐维 (候选, 违规): %s'
              % (r, z[0], z[1], z[2], {d: per_dim[d] for d in sorted(per_dim)}))
