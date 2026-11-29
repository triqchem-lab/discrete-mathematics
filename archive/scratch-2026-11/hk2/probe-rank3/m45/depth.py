import sys
s = open(sys.argv[1], encoding='utf-8').read()
d = 0
bad = 0
for n, l in enumerate(s.split('\n'), 1):
    c = l.split('--')[0]
    d += c.count('(') - c.count(')')
    if d < 0:
        print('负深度 行', n, l[:90]); bad += 1; break
print('深度', d, '行数', s.count('\n') + 1)
