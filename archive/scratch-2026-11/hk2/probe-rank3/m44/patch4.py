p = '/tmp/hk2/probe-rank3/m44/gen_m44.py'
s = open(p, encoding='utf-8').read()
pairs = [
    ('''(trans (sumFin-cong (block " + BINDER + "))''', '''(trans (sumFin-cong (block c a b k' k))'''),
    ('''+ " " * 6 + "(trans (sumFin-cong''', '''+ " " * 8 + "(trans (sumFin-cong'''),
    ('''+ " " * 14 + "(trans (sumFin-⊗ʳ''', '''+ " " * 16 + "(trans (sumFin-⊗ʳ'''),
    ('''+ " " * 22 + "(trans (cong''', '''+ " " * 24 + "(trans (cong'''),
    ('''+ " " * 30 + "(trans (cong''', '''+ " " * 32 + "(trans (cong'''),
    ('''+ " " * 38 + "(sym (SL-eval''', '''+ " " * 40 + "(sym (SL-eval'''),
]
for a, b in pairs:
    assert s.count(a) == 1, (a, s.count(a))
    s = s.replace(a, b)
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
