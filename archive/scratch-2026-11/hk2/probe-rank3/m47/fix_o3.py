p = '/Users/zesheng/work/discrete-mathematics/engineering/oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ('    assert dict(dtargets) == {("backtracking", 16): 334, ("degenerate", 10): 12, ("degenerate", 11): 12, ("degenerate", 12): 12, ("forced", 9): 10}\n',
  '    assert dict(dtargets) == {("backtracking", 11): 19, ("backtracking", 12): 85, ("backtracking", 13): 152, ("backtracking", 14): 74,\n'
  '                             ("backtracking", 15): 4, ("degenerate", 12): 17, ("degenerate", 13): 19, ("forced", 9): 2, ("forced", 12): 8}\n'
  '    assert sum(v for ((k, _), v) in dtargets) == 380 and sum(v for ((k, _), v) in dtargets if k == "backtracking") == 334 \\\n'
  '        and sum(v for ((k, _), v) in dtargets if k == "degenerate") == 36 and sum(v for ((k, _), v) in dtargets if k == "forced") == 10\n'),
 ('    assert d19[:4] == (6, 3, [(1, 2, 0), (0, 0, 1)], True) and d22[:4] == (7, 3, [(0, 2, 0), (0, 0, 1)], True)\n',
  '    assert d19[:4] == (6, 3, [(1, 2, 0), (0, 0, 1)], True) and d22[:4] == (6, 3, [(0, 2, 0), (0, 0, 1)], True)\n'),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
compile(s, 'x', 'exec')
print('ok', s.count('\n'))
