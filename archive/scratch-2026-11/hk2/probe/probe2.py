# 探针第二步（会话级）: 用 orbit_lookup 查表件回答两个问题。
#   A. 随机 d 维子空间 W 的证书界 L(W^⊥) 的分布（哪个类型是「常见」的）。
#   B. 随机 19 点配置（19 个互不相同的非零向量 = 19 个互不相同的直线上的首因子）
#      违反多少条容量约束 N(W) + L(W^⊥) ≤ 19。
# 检查是完备的: 违反的 W 满足 N(W) ≥ cap_min(dim W) + 1（cap_min = 19 − 该维数的最大 L）,
# 于是 W 含有一个 (cap_min+1) 元子集恰好张成 W —— 逐一枚举这些子集就不会漏。
# 见证复核: 工具返回 (query_elem, store_elem), 这里用独立的 Python 实现重放
#   v ↦ (L·τᵗ(v))·R⁻¹, 必须落回证书条目的子空间。
import itertools
import json
import random
import subprocess
import sys
import time
from collections import Counter, defaultdict

TOOL = '/tmp/hk2/probe/orbit_lookup'
CERT = 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt'
ORBITS = json.load(open('/tmp/hk2/orbits.json'))
R = 19
N = 9


# ---------- F₃ 线性代数（纯 Python, 独立于框架） ----------
def rref(rows):
    """行向量的 RREF（最左主元）, 返回 (基, 秩)"""
    m = [list(r) for r in rows if any(x % 3 for x in r)]
    piv = []
    r0 = 0
    for c in range(len(m[0])) if m else ():
        p = next((i for i in range(r0, len(m)) if m[i][c] % 3), None)
        if p is None:
            continue
        m[r0], m[p] = m[p], m[r0]
        iv = 1 if m[r0][c] == 1 else 2
        m[r0] = [(x * iv) % 3 for x in m[r0]]
        for i in range(len(m)):
            if i != r0 and m[i][c] % 3:
                f = m[i][c]
                m[i] = [(x - f * y) % 3 for x, y in zip(m[i], m[r0])]
        piv.append(c)
        r0 += 1
        if r0 == len(m):
            break
    return [tuple(m[i]) for i in range(r0)], r0


def rank_of(rows):
    return rref(rows)[1]


def in_span(p, basis, piv):
    v = list(p)
    for b, c in zip(basis, piv):
        if v[c] % 3:
            f = v[c]
            v = [(x - f * y) % 3 for x, y in zip(v, b)]
    return not any(x % 3 for x in v)


def basis_with_pivots(rows):
    b, k = rref(rows)
    piv = [next(i for i, x in enumerate(row) if x) for row in b]
    return b, piv


def mat_mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(3)) % 3 for j in range(3)] for i in range(3)]


def mat_inv(a):
    m = [list(row) + [1 if i == j else 0 for j in range(3)] for i, row in enumerate(a)]
    for c in range(3):
        p = next(i for i in range(c, 3) if m[i][c] % 3)
        m[c], m[p] = m[p], m[c]
        iv = 1 if m[c][c] == 1 else 2
        m[c] = [(x * iv) % 3 for x in m[c]]
        for i in range(3):
            if i != c and m[i][c] % 3:
                f = m[i][c]
                m[i] = [(x - f * y) % 3 for x, y in zip(m[i], m[c])]
    return [row[3:] for row in m]


def data_to_mat(d):
    return [[(d // (3 ** (3 * i + j))) % 3 for j in range(3)] for i in range(3)]


def rank3(v):
    return rank_of([[v[3 * i + j] for j in range(3)] for i in range(3)])


# ---------- 查表 ----------
class Lookup:
    def __init__(self):
        self.p = subprocess.Popen([TOOL, CERT], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  stderr=subprocess.DEVNULL, text=True, bufsize=1)

    def ask(self, queries, chunk=200):
        """queries: 子空间的基（行的列表）的列表; 返回 [(界, 证书位置, qe, se)]。
        分批往返（每批 chunk 条）: 一次写太多会填满工具的输出管道, 两边互等（死锁——首版就卡在这里）。"""
        out = [None] * len(queries)
        for s in range(0, len(queries), chunk):
            part = queries[s:s + chunk]
            for i, rows in enumerate(part):
                self.p.stdin.write('Q %d %d %s\n' % (i, len(rows), ' '.join(''.join(map(str, r)) for r in rows)))
            self.p.stdin.flush()
            for _ in range(len(part)):
                f = self.p.stdout.readline().split()
                assert f[0] == 'R', f
                out[s + int(f[1])] = (int(f[2]), int(f[3]), int(f[4]), int(f[5]))
        return out

    def check_witness(self, rows, bound, pos, qe, se):
        """独立复核: v ↦ (L·τᵗ(v))·R⁻¹ 的张成 = 证书条目 pos 的子空间, 且界一致"""
        L = data_to_mat(qe & 0xFFFF)
        t = (qe >> 16) & 0xFFFF
        Rinv = mat_inv(data_to_mat(se))
        back = []
        for v in rows:
            V = [[v[3 * i + j] for j in range(3)] for i in range(3)]
            if t:
                V = [list(r) for r in zip(*V)]
            W = mat_mul(mat_mul(L, V), Rinv)
            back.append([W[i][j] for i in range(3) for j in range(3)])
        return rref(back)[0] == rref(ORBITS[pos]['rows'])[0] and bound == ORBITS[pos]['bound']


CAPMIN = {}
for c in range(10):
    CAPMIN[c] = R - max(o['bound'] for o in ORBITS if o['codim'] == c)
SUBSET_SIZE = {d: CAPMIN[d] + 1 for d in range(1, 9)}


def full_check(points, lookup, check_witness_k=20):
    n = len(points)
    # 1) 枚举候选子空间（按子空间去重）
    cand = {}
    by_size = defaultdict(list)
    for d in range(1, 9):
        by_size[SUBSET_SIZE[d]].append(d)
    t0 = time.time()
    for size, ds in sorted(by_size.items()):
        for S in itertools.combinations(range(n), size):
            rows = [points[i] for i in S]
            rk = rank_of(rows)
            if rk in ds:
                cand.setdefault(tuple(rref(rows)[0]), rk)
    t1 = time.time()
    # 2) 每个候选的 N(W) 与 L(W^⊥)
    results = []
    queries = [list(k) for k in cand]
    answers = lookup.ask(queries)
    t2 = time.time()
    stats = defaultdict(lambda: Counter())
    nv = 0
    max_excess = -99
    for key, (bound, pos, qe, se) in zip(cand, answers):
        d = cand[key]
        piv = [next(i for i, x in enumerate(row) if x) for row in key]
        nw = sum(1 for p in points if in_span(p, key, piv))
        excess = nw + bound - R
        stats[d]['checked'] += 1
        stats[d]['L=%d' % bound] += 1
        stats[d]['N=%d' % nw] += 1
        if excess > 0:
            nv += 1
            stats[d]['viol'] += 1
            stats[d]['excess=%d' % excess] += 1
            max_excess = max(max_excess, excess)
            worst_local = (excess, d, nw, bound, pos)
            results.append(worst_local)
    t3 = time.time()
    # 3) 见证的独立复核（前 k 个）
    okw = 0
    for key, (bound, pos, qe, se) in list(zip(cand, answers))[:check_witness_k]:
        okw += lookup.check_witness(list(key), bound, pos, qe, se)
    return dict(cand=len(cand), viol=nv, max_excess=max_excess, stats=stats,
                t_enum=t1 - t0, t_query=t2 - t1, t_count=t3 - t2, witness_ok=okw,
                witness_k=min(check_witness_k, len(cand)), worst=sorted(results, reverse=True)[:5])


def random_point(rng):
    while True:
        v = tuple(rng.randrange(3) for _ in range(N))
        if any(v):
            return v


def random_config(rng, k=19):
    pts = []
    seen = set()
    while len(pts) < k:
        v = random_point(rng)
        if v not in seen:
            seen.add(v)
            pts.append(v)
    return pts


def random_subspace(rng, d):
    while True:
        rows = [random_point(rng) for _ in range(d)]
        if rank_of(rows) == d:
            return rref(rows)[0]


if __name__ == '__main__':
    rng = random.Random(20261128)
    lookup = Lookup()
    print('cap_min(dim W) =', {d: CAPMIN[d] for d in range(1, 10)})
    print('子集大小(枚举用) =', {d: SUBSET_SIZE[d] for d in range(1, 9)})
    # ---- A. 随机子空间的界分布 ----
    print()
    print('A. 随机 d 维子空间 W: 证书界 L(W^⊥) 的分布 (每维 300 个样本)')
    dist = {}
    for d in range(1, 9):
        qs = [list(random_subspace(rng, d)) for _ in range(300)]
        ans = lookup.ask(qs)
        hist = Counter(b for b, _, _, _ in ans)
        dist[d] = hist
        print('  dim W = %d: ' % d + '  '.join('L=%d: %d' % (b, c) for b, c in sorted(hist.items())))
    # 见证独立复核
    qs = [list(random_subspace(rng, 7)) for _ in range(30)] + [list(random_subspace(rng, 3)) for _ in range(30)]
    ans = lookup.ask(qs)
    ok = sum(lookup.check_witness(q, b, p, qe, se) for q, (b, p, qe, se) in zip(qs, ans))
    print('  见证独立复核(Python 重放群作用, 30 个 7 维 + 30 个 3 维): %d/%d' % (ok, len(qs)))
    assert ok == len(qs), 'witness check failed'
    json.dump({str(d): {str(b): c for b, c in dist[d].items()} for d in dist},
              open('/tmp/hk2/probe/dist_random_subspaces.json', 'w'))
    # ---- B. 随机 19 点配置 ----
    print()
    print('B. 随机 19 点配置 (互不相同的直线) 的容量约束违反数')
    for trial in range(int(sys.argv[1]) if len(sys.argv) > 1 else 3):
        pts = random_config(rng)
        sr = sum(rank3(p) for p in pts)
        res = full_check(pts, lookup)
        print('  配置 %d: Σ rank = %d (Δ = %d) | 候选子空间 %d 个 | 违反 %d 个 (最大超出 %d) | 见证复核 %d/%d | 用时 枚举 %.1fs 查询 %.1fs 计数 %.1fs'
              % (trial, sr, sr - 27, res['cand'], res['viol'], res['max_excess'], res['witness_ok'], res['witness_k'],
                 res['t_enum'], res['t_query'], res['t_count']))
        for d in sorted(res['stats']):
            s = res['stats'][d]
            if s['viol']:
                ex = ' '.join('%s×%d' % (k[7:], c) for k, c in sorted(s.items()) if k.startswith('excess='))
                ls = ' '.join('L=%d×%d' % (int(k[2:]), c) for k, c in sorted(s.items()) if k.startswith('L=') and c)
                print('     dim W = %d: 检查 %d, 违反 %d (超出: %s) | 这些 W 的 L: %s' % (d, s['checked'], s['viol'], ex, ls))
        print('     最严重的 5 个 (超出, dim W, N(W), L, 证书位置):', res['worst'])
