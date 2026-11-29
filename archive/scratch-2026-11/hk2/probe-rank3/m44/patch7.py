p = '/tmp/hk2/probe-rank3/m44/gen_m44.py'
s = open(p, encoding='utf-8').read()
a = '''(trans (cong (λ q → q ⊗ " + BK + ") (H c k' a))'''
assert s.count(a) == 1
s = s.replace(a, '''(trans (cong (λ q → q ⊗ " + BK + ") (sym (H c k' a)))''')
compile(s, 'gen', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
