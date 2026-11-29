import re, sys
from collections import Counter
cnt = Counter(); size = Counter()
SUB = '₀₁₂₃₄₅₆₇₈₉'
nm = '[' + SUB + '0-9' + ']+'
pats = [(r'^eq' + nm + r'ₚ[0-9]+ ', 'eq 逐点 refl'), (r'^eqA' + nm + r'ₚ[0-9]+ ', 'eqA refl'),
        (r'^M' + nm + r'ₗ[0-9]+-inj ', 'M-inj 子句'), (r'^orth' + nm + r'ₗ[0-9]+ ', 'orth 子句'),
        (r'^M' + nm + r'ₗ[0-9]+ ', 'M 子句')]
pats = [(re.compile(p), c) for p, c in pats]
for line in open(sys.argv[1], encoding='utf-8'):
    s = line.strip()
    c = None
    for p, name in pats:
        if p.match(s):
            c = name
            break
    if c is None:
        if s.startswith('--   叶子'): c = '叶子注释'
        elif s.startswith('--   块'): c = '块注释'
        elif s == '': c = '空行'
        elif 'h →' in s or s.startswith('node ') or s.startswith('⊥-elim') or s.startswith('})') or s.startswith('(λ'): c = '树'
        else: c = '其它'
    cnt[c] += 1; size[c] += len(line.encode('utf-8'))
tot = sum(size.values())
for c in sorted(cnt, key=lambda c: -size[c]):
    print('%-14s 行 %7d  字节 %9d  (%4.1f MB)' % (c, cnt[c], size[c], size[c] / 1e6))
print('合计 %.1f MB' % (tot / 1e6))
