#!/usr/bin/env python3
# 生成 M55: 证书里 d = 3 的 backtracking 条目的回溯树, 建在 M49 的一般树上。
# 叶子是直线的走 M50（与坐标无关）; 叶子是平面的经 M54 的搬运定理（transport-mat / transport-matᵀ）搬到证书见证所指的规范平面
# （flatten / forced / backtracking 平面, 都已在内核）。实例每块只给四个矩阵与两条闭项矩阵等式, 逐点等式由 M54 的通用引理证出。
# 用法: gen_m55.py <仓库根> <输出路径> <模块名> <轨道号> [<轨道号> ...]
# 行、坐标、见证给出的矩阵都由 GF(3) 线代与证书重放算出; 生成前先在数值上核对两条矩阵等式与逐点等式, 闭项再由内核归约核一遍。
# 输出部分在同目录的 m55_emit.py。
import itertools
import os
import sys

ROOT = sys.argv[1]
OUT = sys.argv[2]
MOD = sys.argv[3]
IDX = sorted(int(x) for x in sys.argv[4:])          # 条目按轨道号升序, 与命令行次序无关（可复现性测试逐字节比较）
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))     # lin3.py 与本文件同目录
sys.path.insert(0, os.path.join(ROOT, 'engineering'))
import lin3                                     # noqa: E402
import wang_cert_check as base                  # noqa: E402
import wang_cert_check_fq as F                  # noqa: E402

F.P = 3
CERT = os.path.join(ROOT, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt')
ORBITS = base.parse_certificate(CERT)['orbits']
ARCHIVE = base.load_btp(CERT[:-7] + '.btp')
for o in ORBITS:
    o['r'] = list(F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9))
    o['r9'] = [tuple(F.digit(v, k) for k in range(9)) for v in o['r']]
    if o['rank_lower_bound'] is None:
        o['rank_lower_bound'] = 0
BY = {o['index']: o for o in ORBITS}
INDEX_OF = {tuple(o['r']): o for o in ORBITS}
ALL_D3_BT = sorted(o['index'] for o in ORBITS if 9 - len(o['r']) == 3 and o['kind'] == 'backtracking')
assert len(ALL_D3_BT) == 38, ALL_D3_BT
# 目标平面的规范基在内核里的名字
PLANE = {4: 'TensorRankPlaneFlatGF3', 6: 'TensorRankPlaneFlatGF3', 7: 'TensorRankPlaneFlatGF3', 9: 'TensorRankPlaneFlatGF3',
         10: 'TensorRankPlaneFlatGF3', 12: 'TensorRankPlaneFlatGF3', 15: 'TensorRankPlaneFlatGF3', 5: 'TensorRankForced3GF3',
         8: 'TensorRankLeavesPlaneGF3', 11: 'TensorRankLeavesPlaneGF3', 13: 'TensorRankLeavesPlaneGF3',
         14: 'TensorRankLeavesPlaneGF3', 16: 'TensorRankLeavesPlaneGF3', 17: 'TensorRankLeavesPlaneGF3'}
assert set(PLANE) == set(range(4, 18))
# 轨道 5: 库里的 B₅（TensorRankForced3GF3, M41）逐项抄自它的子句 = span{E₁₂ + 2E₂₁, E₂₂}; 证书规范基 = 约束的零空间基 span{2E₁₂ + E₂₁, E₂₂}（同一个平面, 基向量差一个倍数）。
# X₅·规范基·Y₅ = 库基（逐个基向量）
LIB5 = [[[0, 0, 0], [0, 0, 1], [0, 2, 0]], [[0, 0, 0], [0, 0, 0], [0, 0, 1]]]
X5 = [[1, 0, 0], [0, 2, 0], [0, 0, 1]]
Y5 = [[1, 0, 0], [0, 2, 0], [0, 0, 1]]

SUB = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')


def sub(n):
    return str(n).translate(SUB)


def fin(k):
    return 'fzero' if k == 0 else '(fsuc ' * k + 'fzero' + ')' * k


def trit(v):
    return ('T₀', 'T₁', 'T₂')[v]


def ip(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


def md(m):
    """证书里的 3×3 矩阵（打包数字）→ 3×3 表"""
    return [[F.mdigit(m, i, j) for j in range(3)] for i in range(3)]


def mv(M):
    """3×3 表 → 9 元组 (3i + j)"""
    return tuple(M[i][j] for i in range(3) for j in range(3))


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % 3 for j in range(3)] for i in range(3)]


def tr(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


def sl(M, y, z):
    """SL(M) (a, b) (k′, k) = [b = k]·M(k′, a)"""
    (a, b), (k1, k) = y, z
    return M[k1][a] if b == k else 0


def alpha_tab(kind, M):
    """αR / βT（修正后的两张表）与 αT / βL（第一版, 错）的数值表: 第一指标是原点（9 元组下标）, 第二指标是像的基元素。
    读法按库里的约定: SL M (a,b) (k′,k) = [b = k]·M(k′,a) = tr(M·E_ab·E_kk′), 第三因子的点读作 E_kk′。"""
    T = [[0] * 9 for _ in range(9)]
    for i in range(9):
        a, b = divmod(i, 3)
        for ip_ in range(9):
            r, c = divmod(ip_, 3)
            if kind == 'αR':
                T[i][ip_] = M[r][a] if c == b else 0            # 右乘: E_ab ↦ R·E_ab
            elif kind == 'βT':
                T[i][ip_] = M[a][r] if c == b else 0            # E_kk′ ↦ E_kk′·L, 即 (k′, k) ↦ (c, k)
            elif kind == 'αT':
                T[i][ip_] = M[c][a] if r == b else 0            # 第一版（错）: 右乘再转置
            else:
                T[i][ip_] = M[b][c] if r == a else 0            # 第一版（错）: 左乘
    return T


def pointwise(al, be, C, Bm, sw):
    """逐点等式 SL(B′_k) y z = Σ_i α y i ⊗ Σ_j β z j ⊗ SL(C_k) (…) 的不成立点数（Bm: 两个 3×3 表）"""
    bad = 0
    for kk in range(2):
        for y in range(9):
            for z in range(9):
                rhs = 0
                for i in range(9):
                    if al[y][i] == 0:
                        continue
                    for j in range(9):
                        if be[z][j]:
                            rhs += al[y][i] * be[z][j] * sl(C[kk], divmod(j, 3), divmod(i, 3)) if sw else \
                                al[y][i] * be[z][j] * sl(C[kk], divmod(i, 3), divmod(j, 3))
                bad += rhs % 3 != sl(Bm[kk], divmod(y, 3), divmod(z, 3))
    return bad


def mat_lit(digits):
    terms = []
    for r in range(3):
        for c in range(3):
            v = digits[3 * r + c]
            if v:
                terms.append('(%s ⊗ ((δc i %s) ⊗ (δc j %s)))' % (trit(v), fin(r), fin(c)))
    assert terms
    out = terms[0]
    for t in terms[1:]:
        out = '(%s ⊕ %s)' % (out, t)
    return out


def le(a):
    """a ≤ i′（i′ ≥ a）的证明: a 层 s≤s 套在 z≤n 上"""
    return '(s≤s ' * a + 'z≤n' + ')' * a


def lt(a, b):
    """a < b 的证明: suc a ≤ b"""
    assert a < b
    t = 'z≤n'
    for _ in range(a + 1):
        t = '(s≤s %s)' % t
    return t


def path_lit(path):
    t = 'ε'
    for i in path:
        t = '(%s ▷ %s)' % (t, fin(i))
    return t


def entry(idx):
    o = BY[idx]
    assert idx in ALL_D3_BT
    B = lin3.nullspace(o['r9'], 9)
    assert len(B) == 3
    minimal = F.build_minimal_fq(o['r'])
    assert len(minimal) == 13
    M9 = [tuple(F.digit(v, k) for k in range(9)) for v in minimal]
    W = [tuple(ip(b, m) for b in B) for m in M9]            # 候选限制到 V 上的泛函
    assert all(any(w) for w in W) and len({lin3.canonical(w) for w in W}) == 13
    cov = {}
    for a in itertools.product(range(3), repeat=3):
        if not any(a):
            continue
        hit = [i for i, w in enumerate(W) if lin3.canonical(w) == lin3.canonical(a)]
        assert len(hit) == 1
        fz = next(k for k in range(3) if a[k])
        mu = a[fz] * lin3.INV[W[hit[0]][fz]] % 3
        assert tuple(mu * W[hit[0]][k] % 3 for k in range(3)) == a
        cov[a] = (hit[0], mu)
    pr = base.decode_proof(ARCHIVE[idx])
    sizes, masks = pr['sizes'], pr['masks']
    rows = list(o['r'])
    leaves = []
    nodes = 0
    state = {'pi': 0}

    def dfs(max_idx, path):
        nonlocal nodes
        p = state['pi']
        if len(path) == sizes[p]:
            mask = masks[p]
            pos = [q for q in range(len(path)) if (mask >> q) & 1]
            ext9 = o['r9'] + [M9[path[q]] for q in pos]
            q_raw, s_raw = pr['queries'][p], pr['stores'][p]
            tgt = INDEX_OF[tuple(F.canonical_from_witness_fq(rows + [minimal[path[q]] for q in pos], q_raw, s_raw))]
            leaves.append(dict(path=tuple(path), mask=mask, pos=pos, tgt=tgt['index'], kind=tgt['kind'], hb=tgt['rank_lower_bound'],
                               ext9=ext9, q_l=q_raw & 0xFFFF, q_t=(q_raw >> 16) & 0xFFFF, s_r=s_raw))
            state['pi'] += 1
            return
        nodes += 1
        assert len(path) < o['rank_lower_bound'] - 1
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(12, [])
    assert state['pi'] == len(sizes)
    blocks = {}
    for k, lf in enumerate(leaves):
        assert lf['pos'] and lf['pos'][-1] == len(lf['path']) - 1
        rowsN = [W[lf['path'][q]] for q in lf['pos']]
        ns = lin3.nullspace(rowsN, 3)
        assert len(ns) in (1, 2) and 3 - len(ns) == lin3.rank(rowsN, 3), (idx, k, ns)
        ns9 = lin3.nullspace(lf['ext9'], 9)
        assert len(ns9) == len(ns), (idx, k)
        span = [tuple(sum(h[j] * B[j][t] for j in range(3)) % 3 for t in range(9)) for h in ns]
        assert lin3.rank(span, 9) == lin3.rank(span + ns9, 9) == len(ns), (idx, k)
        lf['dim'] = len(ns)
        if len(ns) == 1:
            h = ns[0]
            Mx = [[span[0][3 * r + c] for c in range(3)] for r in range(3)]
            rk = lin3.rank(Mx, 3)
            assert 3 * rk == lf['hb'], (idx, k, lf['tgt'], lf['kind'], lf['hb'], rk)
            lf['A'] = [h]
            continue
        assert lf['tgt'] in PLANE and lf['hb'] == BY[lf['tgt']]['rank_lower_bound'], (idx, k, lf)
        key = tuple(tuple(r) for r in lin3.rref(lf['ext9'], 9)[0][:lin3.rank(lf['ext9'], 9)])
        if key not in blocks:
            blocks[key] = dict(id=len(blocks), tgt=lf['tgt'], kind=lf['kind'], hb=lf['hb'], q_l=lf['q_l'], q_t=lf['q_t'], s_r=lf['s_r'])
            bk = blocks[key]
            Bp = lin3.nullspace(BY[bk['tgt']]['r9'], 9)
            assert len(Bp) == 2
            Lf = tr(md(bk['q_l']))                              # L = q_lᵀ
            Rf = tr(md(F.mat_inv_fq(bk['s_r'])))               # R = s_r⁻ᵀ
            Li = tr(md(F.mat_inv_fq(bk['q_l'])))              # L̂ = L⁻¹ = q_l⁻ᵀ
            Ri = tr(md(bk['s_r']))                             # R̂ = R⁻¹ = s_rᵀ
            Bm = [[[Bp[kk][3 * r + c] for c in range(3)] for r in range(3)] for kk in range(2)]
            C = []
            for kk in range(2):
                Ck = mul(mul(Lf, Bm[kk]), Rf)
                if bk['q_t']:
                    Ck = tr(Ck)
                C.append(Ck)
            # 目标轨道 5 的库基（M41 的 B₅）不是证书规范代表的零空间基: span{E₁₂+2E₂₀, E₂₂} 对 span{E₁₂+2E₂₁, E₂₂}, 差一个列重排
            if bk['tgt'] == 5:
                for kk in range(2):
                    assert mul(mul(X5, Bm[kk]), Y5) == LIB5[kk], (idx, k, kk)
            # 矩阵等式 eqB: L̂·C_k·R̂ = B′_k（无转置）; L̂·C_kᵀ·R̂ = B′_k（有转置; 内核里 C_k 已是转置后的, eqB 再转置一次）
            for kk in range(2):
                Cc = tr(C[kk]) if bk['q_t'] else C[kk]
                assert mul(mul(Li, Cc), Ri) == Bm[kk], (idx, k, kk)
            # 坐标: C_k = Σ_l A k l ⊗ B l
            A = []
            for kk in range(2):
                hit = [a for a in itertools.product(range(3), repeat=3)
                       if tuple(sum(a[l] * B[l][t] for l in range(3)) % 3 for t in range(9)) == mv(C[kk])]
                assert len(hit) == 1, (idx, k, kk)
                A.append(hit[0])
            assert lin3.rank([tuple(a) for a in A], 3) == 2
            # 逐点等式的数值核对（独立于 M54 的证明）: α = αR R̂、β = βT L̂; 有转置时两个变元交叉
            al, be = alpha_tab('αR', Ri), alpha_tab('βT', Li)
            assert pointwise(al, be, C, Bm, bk['q_t']) == 0, (idx, k)
            # 区分力: 第一版公式（第三因子按 E_k′k 读: αT / βL）在这块上是否被否掉（记入统计; 见证矩阵对称时两张表可能重合）
            al_old, be_old = (alpha_tab('αT', Li), alpha_tab('βL', Ri)) if bk['q_t'] else (alpha_tab('αR', Ri), alpha_tab('βL', Li))
            bk['old-fails'] = pointwise(al_old, be_old, C, Bm, False)
            # 搬过去的基张成叶子子空间
            assert lin3.rank([mv(c) for c in C] + ns9, 9) == 2
            bk.update(A=A, C=C, Lf=Lf, Rf=Rf, Li=Li, Ri=Ri)
        lf['blk'] = blocks[key]['id']
    for lf in leaves:
        if lf['dim'] == 2:
            assert lf['blk'] is not None
    return dict(o=o, B=B, W=W, cov=cov, leaves=leaves, nodes=nodes, L=o['rank_lower_bound'], blocks=[blocks[k] for k in sorted(blocks, key=lambda k: blocks[k]['id'])])




if __name__ == '__main__':
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import m55_emit
    m55_emit.emit(entries={idx: entry(idx) for idx in IDX}, OUT=OUT, MOD=MOD, IDX=IDX, PLANE=PLANE,
                  sub=sub, fin=fin, trit=trit, md=md, mv=mv, mat_lit=mat_lit, lt=lt, path_lit=path_lit,
                  X5=X5, Y5=Y5, canon5=lin3.nullspace(BY[5]['r9'], 9))
