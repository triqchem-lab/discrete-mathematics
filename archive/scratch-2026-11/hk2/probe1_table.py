# 探针第一步: 从 736 轨道证书重算容量表（不沿用任何摘要里的数字）。
# 容量约束的推导: 设 ⟨3,3,3⟩ 有 r 项分解, 首因子 a_t ∈ A (9 维)。W ⊆ A 是子空间,
#   N(W) = #{t : a_t ∈ W}。把第一变元限制到 V ⊆ W^⊥（零化子）时, 首因子落在 W 里的项全消失,
#   剩下的 r − N(W) 项给出 T|_{V×B×C} 的分解 ⟹ L(V) ≤ r − N(W)。取 V = W^⊥ 最强:
#       N(W) + L(W^⊥) ≤ r。
# 证书里「余维 c」的约束集合 = 一个 9 − c 维的 X-子空间 = 某个 W^⊥, 所以 dim W = c。
# 本脚本输出: 每个 dim W 的 cap = r − L 的取值范围, 以及 r = 19 时「至少要多少项才算可疑」。
import itertools, json, sys
from collections import Counter, defaultdict

sys.path.insert(0, 'engineering')
import wang_cert_check as base
import wang_cert_check_fq as W

CERT = 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt'
cert = base.parse_certificate(CERT)
assert cert['characteristic'] == 3, cert['characteristic']
assert cert['na'] == 9, cert['na']


def ncon(o):
    return sum(len(x) for x in o['raw_rows']) // 9


def digits(v):
    return [W.digit(v, k) for k in range(9)]


def constraint_rows(o):
    """证书条目的约束行 (RREF), 每行 9 个 F₃ 系数; 它们张成 W (不是 W^⊥)"""
    rows = W.rows_from_bytes_fq(b''.join(o['raw_rows']), 9)
    return [digits(v) for v in rows]


orbits = cert['orbits']
assert len(orbits) == 736, len(orbits)
codim_count = Counter(ncon(o) for o in orbits)
print('证书: %d 个轨道; 余维 0..9 的轨道数 = %s' % (len(orbits), [codim_count[c] for c in range(10)]))

# 余维 c 的约束行数必须恰为 c
for o in orbits:
    assert len(constraint_rows(o)) == ncon(o), o['index']

print()
print('容量表 (r = 19): dim W = 余维 c; cap(W) = 19 − L(W^⊥)')
print('  dim W | 轨道数 | L 的取值(各轨道数)                              | cap 范围   | 最小 cap | 违规至少需要 N(W) ≥')
R = 19
tab = {}
for c in range(10):
    bs = sorted(o['rank_lower_bound'] or 0 for o in orbits if ncon(o) == c)
    hist = sorted(Counter(bs).items())
    capmin, capmax = R - max(bs), R - min(bs)
    tab[c] = dict(hist=hist, capmin=capmin, capmax=capmax, n=len(bs))
    print('  %6d | %6d | %-50s | %2d..%-2d | %8d | %d'
          % (c, len(bs), ' '.join('%d×%d' % (b, k) for b, k in hist), capmin, capmax, capmin, capmin + 1))

print()
print('Δ 与秩剖面: Σ_t rank(a_t) = %d − Σ_t (3 − rank a_t); Δ = Σ rank − 27' % (3 * R))
prof = []
for n1 in range(R + 1):
    for n2 in range(R + 1 - n1):
        n3 = R - n1 - n2
        d = n1 + 2 * n2 + 3 * n3 - 27
        prof.append((d, (n1, n2, n3)))
print('  Δ = 0 的剖面:', [p for d, p in sorted(prof) if d == 0])
print('  Δ = 1 的剖面:', [p for d, p in sorted(prof) if d == 1])
print('  Δ 的最小值:', min(d for d, _ in prof), '(19 项全可逆时 Δ = %d)' % (3 * R - 27))

print()
print('低维 X-子空间的逐轨道数据 (供人工看形状)')
for want in (8, 7):
    label = {8: 'X-维 1 = 直线 (W 是 8 维超平面)', 7: 'X-维 2 = 平面 (W 是 7 维)'}[want]
    print('=== 余维 %d: %s' % (want, label))
    out = []
    for o in orbits:
        if ncon(o) != want:
            continue
        rows = constraint_rows(o)
        # 约束行的零化子的一组基 = X-子空间的基
        M = [r[:] for r in rows]
        piv = []
        r0 = 0
        for ccol in range(9):
            p = next((i for i in range(r0, len(M)) if M[i][ccol] % 3), None)
            if p is None:
                continue
            M[r0], M[p] = M[p], M[r0]
            iv = W.modinv(M[r0][ccol])
            M[r0] = [(x * iv) % 3 for x in M[r0]]
            for i in range(len(M)):
                if i != r0 and M[i][ccol] % 3:
                    f = M[i][ccol]
                    M[i] = [(x - f * y) % 3 for x, y in zip(M[i], M[r0])]
            piv.append(ccol)
            r0 += 1
        free = [ccol for ccol in range(9) if ccol not in piv]
        basis = []
        for f in free:
            v = [0] * 9
            v[f] = 1
            for i, p in enumerate(piv):
                v[p] = (-M[i][f]) % 3
            basis.append(v)
        out.append((o['rank_lower_bound'] or 0, o['index'], o['kind'], basis, rows))
    for lb, idx, kind, basis, rows in sorted(out):
        mats = ' ; '.join(''.join(str(x) for x in b) for b in basis)
        print('  L = %2d (cap %2d) | 轨道 %3d %-12s | X-基: %-28s | 约束行(W 的基): %s'
              % (lb, R - lb, idx, kind, mats,
                 ' ; '.join(''.join(str(x) for x in r) for r in rows[:3]) + (' …' if len(rows) > 3 else '')))

json.dump([dict(codim=ncon(o), bound=o['rank_lower_bound'] or 0, kind=o['kind'], index=o['index'],
                rows=constraint_rows(o)) for o in orbits],
          open('/tmp/hk2/orbits.json', 'w'))
print()
print('已写 /tmp/hk2/orbits.json')
