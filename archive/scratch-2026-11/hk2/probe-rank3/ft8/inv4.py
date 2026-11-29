#!/usr/bin/env python3
# F-T8b 盘点: d = 3 的回溯叶子里, 用证书见证 (q_l, q_t, s_r) 把目标轨道的规范子空间搬到叶子子空间是否逐片成立。
# 约定（由 canonical_from_witness_fq 推出）: 规范行 C' = q_l·C^(ᵀ)·s_r⁻¹ 与 X 的配对 ⟨C', X⟩ = ⟨C, q_lᵀ·X·s_r⁻ᵀ⟩,
# 所以规范子空间 V' = {q_l⁻ᵀ·Y·s_rᵀ : Y ∈ W^(ᵀ)}, 即 W = {(q_lᵀ·N·s_r⁻ᵀ)^(ᵀ) : N ∈ V'}（有转置时转置作用于整个乘积）。
# （第一版把 q_l 丢了, 只对 3126 / 18068 片成立; 第二版左边写错, 13931 片; 第三版转置只作用在 N 上, 16977 片。）
# 用法: inv4.py <仓库根>
import sys, os, time
from collections import Counter
sys.path.insert(0, '/tmp/hk2/probe-rank3/m45')
sys.path.insert(0, os.path.join(root := sys.argv[1], 'engineering'))
import lin3
import wang_cert_check as base
import wang_cert_check_fq as F
F.P = 3
CERT = os.path.join(root, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt')
orbits = base.parse_certificate(CERT)['orbits']
archive = base.load_btp(CERT[:-7] + '.btp')
for o in orbits:
    o['r'] = list(F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9))
    o['r9'] = [tuple(F.digit(v, k) for k in range(9)) for v in o['r']]
    if o['rank_lower_bound'] is None:
        o['rank_lower_bound'] = 0
by = {o['index']: o for o in orbits}
index_of = {tuple(o['r']): o for o in orbits}

def md(m):      # 3×3
    return [[F.mdigit(m, i, j) for j in range(3)] for i in range(3)]

def mv(M):      # 3×3 → 9 元组 (3i + j)
    return tuple(M[i][j] for i in range(3) for j in range(3))

def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % 3 for j in range(3)] for i in range(3)]

def tr(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]

def ip(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3

def in_span(v, basis):
    """v 是否落在 basis 张成的子空间里"""
    return lin3.rank([tuple(b) for b in basis], 9) == lin3.rank([tuple(b) for b in basis] + [tuple(v)], 9)

t0 = time.time()
stats = Counter()
bad = []
rows_out = []
for o in orbits:
    if 9 - len(o['r']) != 3 or o['kind'] != 'backtracking':
        continue
    rows = list(o['r'])
    minimal = F.build_minimal_fq(rows)
    pr = base.decode_proof(archive[o['index']])
    pi = [0]
    lv = Counter()
    def dfs(max_idx, path):
        p = pi[0]
        n = len(path)
        if n == pr['sizes'][p]:
            mask = pr['masks'][p]
            pos = [q for q in range(n) if (mask >> q) & 1]
            ext = rows + [minimal[path[q]] for q in pos]
            q_raw, s_raw = pr['queries'][p], pr['stores'][p]
            q_l, q_t, s_r = q_raw & 0xFFFF, (q_raw >> 16) & 0xFFFF, s_raw
            can = F.canonical_from_witness_fq(ext, q_raw, s_raw)
            tgt = index_of[tuple(can)]
            # 叶子子空间 W: ext 的零空间
            W = lin3.nullspace([tuple(F.digit(v, k) for k in range(9)) for v in ext], 9)
            # 目标的规范子空间 V': 目标约束行的零空间
            Vp = lin3.nullspace(tgt['r9'], 9)
            assert len(W) == len(Vp), (o['index'], path)
            L = tr(md(q_l))                       # q_lᵀ
            Rt = tr(md(F.mat_inv_fq(s_r)))         # s_r⁻ᵀ
            # 预测: C_k = (q_lᵀ·N·s_r⁻ᵀ)^(ᵀ) if q_t else q_lᵀ·N·s_r⁻ᵀ（转置作用于整个乘积）
            ok = True
            for N in Vp:
                Nm = [[N[3 * i + j] for j in range(3)] for i in range(3)]
                C = mul(mul(L, Nm), Rt)
                if q_t:
                    C = tr(C)
                ok = ok and in_span(mv(C), W)
            # 反过来: W 的每个向量都来自 V'（维数相同 + 包含 ⟹ 相等）
            stats[('leaves', len(W), tgt['kind'], q_t)] += 1
            stats[('ok', ok)] += 1
            if not ok:
                bad.append((o['index'], tuple(path), tgt['index'], q_t))
            lv[(len(W), tgt['kind'], tgt['rank_lower_bound'], len(pos))] += 1
            pi[0] += 1
            return
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()
    dfs(len(minimal) - 1, [])
    rows_out.append((o['index'], o['rank_lower_bound'], sum(lv.values()), len(minimal), dict(sorted(lv.items()))))
print('用时 %d 秒' % (time.time() - t0))
for k, v in sorted(stats.items(), key=str):
    print(k, v)
print('见证搬运不成立的叶子:', len(bad), bad[:5])
from collections import Counter as _C
print('按 (轨道, τ):', sorted(_C((b[0], b[3]) for b in bad).items()))
print('按 (目标轨道, τ):', sorted(_C((b[2], b[3]) for b in bad).items()))
for (idx, b, n, nc, lv) in sorted(rows_out, key=lambda x: x[2]):
    print('轨道 %3d 界 %2d 候选 %4d 叶子 %5d: %s' % (idx, b, nc, n, lv))
