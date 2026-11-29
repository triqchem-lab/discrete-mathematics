p = '/tmp/hk2/probe-rank3/m44/test_edit.py'
s = open(p, encoding='utf-8').read()
a = '''rep("""             ~/work/checks/CheckTensorRankForced3.agda、~/work/checks/CheckTensorRankForced3b.agda（不在仓库里）
""", """             ~/work/checks/CheckTensorRankForced3.agda、~/work/checks/CheckTensorRankForced3b.agda、
             ~/work/checks/CheckTensorRankForcedExact.agda（不在仓库里）
""")'''
assert s.count(a) == 1
s = s.replace(a, '''rep("""             ~/work/checks/CheckTensorRankForced3b.agda（不在仓库里）
""", """             ~/work/checks/CheckTensorRankForced3b.agda、~/work/checks/CheckTensorRankForcedExact.agda（不在仓库里）
""")''')
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
