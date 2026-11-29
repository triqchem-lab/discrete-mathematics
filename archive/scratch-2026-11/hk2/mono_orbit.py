# C-T2 设计用 oracle: 单项式对称群(带符号置换 × 转置)作用下, K = span{J, E22} 的轨道能否覆盖所有非零泛函?
# 即: 每个非零泛函 l 是否在某个 W ∈ orbit(K) 上恒零 (l|_W ≡ 0)。零外部依赖。
import itertools
P = 3
def mats():
    return [m for m in itertools.product(range(P), repeat=4)]
I4 = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
J = (0,1,2,0)      # [[0,1],[-1,0]]
E22 = (0,0,0,1)
def mul(a, b):
    return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2)) % P for i in range(2) for j in range(2))
def tr(a):
    return (a[0], a[2], a[1], a[3])
def scal(c, a):
    return tuple(c*x % P for x in a)
def add(a, b):
    return tuple((x+y) % P for x, y in zip(a, b))
def det(a):
    return (a[0]*a[3] - a[1]*a[2]) % P
def inv(a):
    d = det(a)
    di = 1 if d == 1 else 2
    return tuple(di*x % P for x in (a[3], -a[1], -a[2], a[0]))
def monomials():
    out = []
    for perm in itertools.permutations(range(2)):
        for s0, s1 in itertools.product((1,2), repeat=2):
            m = [0]*4
            for i in range(2):
                m[2*i+perm[i]] = (s0, s1)[i]
            out.append(tuple(m))
    return out
def ev(l, x):
    return sum(a*b for a, b in zip(l, x)) % P
def span2(v1, v2):
    return {add(scal(a, v1), scal(b, v2)) for a in range(P) for b in range(P)}
MONO = monomials()
subs = set()
for p in MONO:
    for q in MONO:
        for tp in (False, True):
            def g(x):
                y = mul(p, x)
                y = mul(y, inv(q))
                return tr(y) if tp else y
            w1, w2 = g(J), g(E22)
            subs.add(frozenset(span2(w1, w2)))
subs = sorted(subs, key=lambda s: sorted(s))
print('distinct subspaces in monomial orbit of K:', len(subs))
nz = [l for l in mats() if l != (0,0,0,0)]
print('nonzero forms:', len(nz))
cov = {}
for l in nz:
    cov[l] = [i for i, s in enumerate(subs) if all(ev(l, x) == 0 for x in s)]
miss = [l for l in nz if not cov[l]]
print('forms NOT vanishing on any orbit member:', len(miss), miss[:12])
# 每个泛函覆盖它的子空间个数分布
from collections import Counter
print('coverage count histogram:', sorted(Counter(len(v) for v in cov.values()).items()))
# 两轨道(秩 1 / 可逆)分别看
r1 = [l for l in nz if det(l) == 0]
r2 = [l for l in nz if det(l) != 0]
print('rank-1 forms:', len(r1), 'missed', sum(1 for l in r1 if not cov[l]))
print('invertible forms:', len(r2), 'missed', sum(1 for l in r2 if not cov[l]))
# 子空间的基向量, 打印前几个
for i, s in enumerate(subs[:6]):
    print(i, sorted(s))
