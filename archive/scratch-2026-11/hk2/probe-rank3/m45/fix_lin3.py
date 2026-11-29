p = '/tmp/hk2/probe-rank3/m45/lin3.py'
s = open(p, encoding='utf-8').read()
i0 = s.index("def hyperplanes(B):")
new_tail = '''def hyperplanes(B):
    """V (基 B: d 个 n 位向量) 的全部超平面。返回 [(ω ∈ F^d 的坐标泛函, H 的基 (n 位向量表))]:
    H_w = {c ∈ F^d : w·c = 0}, 基映回矩阵空间 Σ_k c_k B_k; ω 取规范代表, 按字典序排列"""
    import itertools
    d, n = len(B), len(B[0])
    out = {}
    for w in itertools.product(range(3), repeat=d):
        if not any(w):
            continue
        w = canonical(w)
        if w in out:
            continue
        cs = nullspace([list(w)], d)
        out[w] = [tuple(sum(c[k] * B[k][j] for k in range(d)) % 3 for j in range(n)) for c in cs]
    return sorted(out.items())
'''
s = s[:i0] + new_tail
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
