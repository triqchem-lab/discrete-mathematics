p = '/Users/zesheng/work/discrete-mathematics/engineering/oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
a = '    orbits = base.parse_certificate(CERT_V1 + ".pb.txt")\n'
assert s.count(a) == 1
s = s.replace(a, '    orbits = base.parse_certificate(CERT_V1 + ".pb.txt")["orbits"]\n')
open(p, 'w', encoding='utf-8').write(s)
