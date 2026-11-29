# 探针第十步（会话级）: 穷举「过一条固定直线的全部平面」的证书界。
# 过直线 ⟨A⟩ 的平面 ↔ 8 维商空间里的直线, 共 (3⁸−1)/2 = 3280 个 —— 可以全查, 不必抽样。
# 要查的是 X-子空间 P = span{A, v} 自己的界 L(P): 送进查表件的约束行是 P^⊥（7 维）。
import itertools
import sys
from collections import Counter

sys.path.insert(0, '/tmp/hk2/probe')
import probe3 as P3


def rows_of(v):
    return [list(v)]


def annihilator(plane_basis):
    """P^⊥ 的一组基: 与 P 的基都正交的向量"""
    b, _ = P3.P.rref([list(r) for r in plane_basis])
    piv_free = None
    # 解 Σ_i x_i·b_ij = 0 对每个 j: 即 x 与每个 b_i 正交 ⇒ x 在 (矩阵 b 的列空间... ) 直接用 RREF 求零空间
    # M: 2 × 9, 行 = 基; 零空间 = {x : M x = 0}
    M = [list(r) for r in b]
    piv = []
    r0 = 0
    for c in range(9):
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
    free = [c for c in range(9) if c not in piv]
    out = []
    for f in free:
        x = [0] * 9
        x[f] = 1
        for i, p in enumerate(piv):
            x[p] = (-M[i][f]) % 3
        out.append(x)
    return out


if __name__ == '__main__':
    tool = P3.Tool()
    anchors = [('E₁₁ (秩 1)', (1, 0, 0, 0, 0, 0, 0, 0, 0)),
               ('E₁₁+E₂₂ (秩 2)', (1, 0, 0, 0, 1, 0, 0, 0, 0)),
               ('I (秩 3)', (1, 0, 0, 0, 1, 0, 0, 0, 1))]
    allq = []
    meta = []
    for name, A in anchors:
        # 商空间 F₃⁹/⟨A⟩ 的代表: 以 A 的首个非零分量为 0 的向量, 首个非零（其余坐标）规范为 1
        k0 = next(i for i, x in enumerate(A) if x)
        for code in range(3 ** 8):
            v = [0] * 9
            c = code
            for i in range(9):
                if i == k0:
                    continue
                v[i] = c % 3
                c //= 3
            if not any(v):
                continue
            first = next((i for i, x in enumerate(v) if x), None)
            if v[first] != 1:
                continue
            plane = [list(A), v]
            allq.append(annihilator(plane))
            meta.append((name, tuple(v)))
    print('查询总数 %d (应为 3 × 3280 = 9840)' % len(allq))
    assert len(allq) == 3 * 3280
    ans = tool.ask(allq)
    orbits = P3.P.ORBITS
    by = {}
    ok = 0
    for (name, v), q, (b, p, qe, se) in zip(meta, allq, ans):
        by.setdefault(name, Counter())[b] += 1
    for name in anchors:
        nm = name[0]
        hist = by[nm]
        print('过 %s 的 3280 个平面: ' % nm + '  '.join('L=%d: %d' % (b, c) for b, c in sorted(hist.items()))
              + '   | 证书轨道位置: ' + str(sorted({p for (n, _), (b, p, qe, se) in zip(meta, ans) if n == nm})))
    # 见证复核（每个锚点 40 个）
    for name, A in anchors:
        sel = [(q, a) for (n, _), q, a in zip(meta, allq, ans) if n == name][:40]
        oks = sum(tool.check_witness(q, b, p, qe, se) for q, (b, p, qe, se) in sel)
        assert len(sel) == 40
        print('  %s: 见证复核 %d/40' % (name, oks))
