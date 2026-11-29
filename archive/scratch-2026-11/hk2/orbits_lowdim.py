import itertools, sys
from collections import Counter
sys.path.insert(0, 'engineering')
import wang_cert_check as base
import wang_cert_check_fq as W
cert = base.parse_certificate('engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt')
P = cert['characteristic']
def ncon(o): return sum(len(x) for x in o['raw_rows']) // 9
def rank3(v):
    M = [[v[3 * i + j] for j in range(3)] for i in range(3)]
    r = 0
    for c in range(3):
        p = next((i for i in range(r, 3) if M[i][c] % 3), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        inv = W.modinv(M[r][c]); M[r] = [(x * inv) % 3 for x in M[r]]
        for i in range(3):
            if i != r and M[i][c] % 3:
                f = M[i][c]; M[i] = [(a - f * b) % 3 for a, b in zip(M[i], M[r])]
        r += 1
    return r
print('全部 736 个轨道: 余维数 × 证明技术')
tab = Counter((ncon(o), o['kind']) for o in cert['orbits'])
kinds = sorted(set(k for _, k in tab))
print('  余维 ' + ' '.join('%12s' % k for k in kinds) + '   下界范围')
for d in range(10):
    bs = [o['rank_lower_bound'] or 0 for o in cert['orbits'] if ncon(o) == d]
    print('  %4d ' % d + ' '.join('%12d' % tab.get((d, k), 0) for k in kinds) + '   %d..%d' % (min(bs), max(bs)))
for want, label in [(8, '直线(1 维)'), (7, '平面(2 维)')]:
    print('===', label)
    out = []
    for o in cert['orbits']:
        if ncon(o) != want: continue
        rows = W.rows_from_bytes_fq(b''.join(o['raw_rows']), 9)
        M = [[W.digit(v, k) for k in range(9)] for v in rows]
        piv = []; r0 = 0
        for c in range(9):
            p = next((i for i in range(r0, len(M)) if M[i][c] % 3), None)
            if p is None: continue
            M[r0], M[p] = M[p], M[r0]
            inv = W.modinv(M[r0][c]); M[r0] = [(x * inv) % 3 for x in M[r0]]
            for i in range(len(M)):
                if i != r0 and M[i][c] % 3:
                    f = M[i][c]; M[i] = [(x - f * y) % 3 for x, y in zip(M[i], M[r0])]
            piv.append(c); r0 += 1
        free = [c for c in range(9) if c not in piv]
        basis = []
        for f in free:
            v = [0] * 9; v[f] = 1
            for i, p in enumerate(piv):
                v[p] = (-M[i][f]) % 3
            basis.append(v)
        pts = []
        for coeffs in itertools.product(range(3), repeat=len(basis)):
            if all(x == 0 for x in coeffs): continue
            pts.append([sum(a * basis[k][i] for k, a in enumerate(coeffs)) % 3 for i in range(9)])
        ranks = sorted(set(rank3(v) for v in pts))
        n1 = sum(1 for v in pts if rank3(v) == 1)
        mats = ' ; '.join(''.join(str(x) for x in basis[k]) for k in range(len(basis)))
        out.append((o['rank_lower_bound'] or 0, o['index'], o['kind'], mats, ranks, n1, len(pts)))
    for lb, idx, kind, mats, ranks, n1, n in sorted(out):
        print('  下界 %2d | 轨道 %3d %-12s | 基(行主序 9 位): %-22s | 秩 %s | 秩-1 点 %d/%d' % (lb, idx, kind, mats, ranks, n1, n))
