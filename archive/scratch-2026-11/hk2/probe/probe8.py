# 探针第八步（会话级）: 对称候选配置。
# 在 (S₃ × S₃) ⋊ C₂（同时置换行、列, 可带转置）下不变的配置 = 若干个小轨道的并。
# 轨道: U = 9 个矩阵单位; P = 6 个对称对 E_ij + E_ji (i<j); Q = 6 个反对称对 E_ij − E_ji;
#       D1 = 3 个 diag(1,1,2)-型; D2 = 3 个 diag(1,2,2)-型; I = 单位阵; J = 全 1; C = 2 个循环 {E₁₂+E₂₃+E₃₁, 反向};
#       R = 行和 E₁₁+E₁₂+E₁₃ 的 3 个 (每行一个)…; K = 反对角 2 个
import sys
from collections import Counter

sys.path.insert(0, '/tmp/hk2/probe')
import probe4 as P4


def v(d):
    return tuple(d[k] for k in range(9))


def mat(entries):
    d = [0] * 9
    for (i, j), c in entries.items():
        d[3 * i + j] = c % 3
    return tuple(d)


E = lambda i, j, c=1: {(i, j): c}
U = [mat(E(i, j)) for i in range(3) for j in range(3)]
P = [mat({(i, j): 1, (j, i): 1}) for i in range(3) for j in range(i + 1, 3)]
Q = [mat({(i, j): 1, (j, i): 2}) for i in range(3) for j in range(i + 1, 3)]
D1 = [mat({(i, i): 2}) if False else mat({(k, k): (2 if k == i else 1) for k in range(3)}) for i in range(3)]
D2 = [mat({(k, k): (1 if k == i else 2) for k in range(3)}) for i in range(3)]
I = [mat({(k, k): 1 for k in range(3)})]
J = [mat({(i, j): 1 for i in range(3) for j in range(3)})]
C = [mat({(0, 1): 1, (1, 2): 1, (2, 0): 1}), mat({(1, 0): 1, (2, 1): 1, (0, 2): 1})]
R = [mat({(i, j): 1 for j in range(3)}) for i in range(3)]
K = [mat({(0, 2): 1, (1, 1): 1, (2, 0): 1}), mat({(0, 0): 1, (1, 1): 1, (2, 2): 1})]
UD = [mat({(i, i): 1, (i, (i + 1) % 3): 1}) for i in range(3)]   # E_ii + E_i,i+1
UU = [mat({(i, i): 1, ((i + 1) % 3, (i + 1) % 3): 1}) for i in range(3)]  # 两个对角单位之和
S = [mat({(i, i): 2, (i, (i + 1) % 3): 1}) for i in range(3)]

CANDS = [
    ('U+P+D1+I', U + P + D1 + I),
    ('U+P+D2+I', U + P + D2 + I),
    ('U+P+D1+J', U + P + D1 + J),
    ('U+P+D2+J', U + P + D2 + J),
    ('U+D1+D2+C+I+J', U + D1 + D2 + C + I + J),
    ('U+D1+D2+Q+I+J', U + D1 + D2 + Q[:2] + I + J),
    ('U+P+UD+I', U + P + UD + I),
    ('U+P+UU+I', U + P + UU + I),
    ('U+P+S+I', U + P + S + I),
    ('U+D1+D2+C+C[1:] +J', U + D1 + D2 + C + [mat({(0, 1): 1, (1, 2): 2, (2, 0): 1})] + J),
    ('U+P+D1+D2 (20 点, 仅观察)', U + P + D1 + D2),
]

if __name__ == '__main__':
    tool = P4.P3.Tool()
    for name, pts in CANDS:
        pts = [tuple(x % 3 for x in p) for p in pts]
        assert len(set(pts)) == len(pts), name
        P4.report(tool, '%s (%d 点)' % (name, len(pts)), pts, r=19 if len(pts) == 19 else len(pts))
