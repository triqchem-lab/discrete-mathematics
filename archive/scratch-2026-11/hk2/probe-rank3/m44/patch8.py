p = '/tmp/hk2/probe-rank3/m44/gen_m44.py'
s = open(p, encoding='utf-8').read()
a = '''    out = terms[-1]
    for x in reversed(terms[:-1]):
        out = P(x, out)
    return out


def PIECES_CALL(rows, n):'''
assert s.count(a) == 1
s = s.replace(a, '''    # sumFin 在 Fin P 上展开是右嵌的, 末尾带零尾 ⊕ T₀（x ⊕ T₀ 不归约, 要照实镜像）
    out = P(terms[-1], '(conₜ T₀)')
    for x in reversed(terms[:-1]):
        out = P(x, out)
    return out


def PIECES_CALL(rows, n):''')
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
