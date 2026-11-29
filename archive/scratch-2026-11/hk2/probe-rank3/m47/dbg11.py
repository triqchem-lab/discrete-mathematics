#!/usr/bin/env python3
import sys, os
root = sys.argv[1]
sys.path.insert(0, '/tmp/hk2/probe-rank3/m45')
sys.path.insert(0, os.path.join(root, 'engineering'))
import lin3
import wang_cert_check as base
import wang_cert_check_fq as F
F.P = 3
cert = base.parse_certificate(os.path.join(root, 'engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt'))
o = [q for q in cert['orbits'] if q['index'] == 11][0]
rows = list(F.rows_from_bytes_fq(b''.join(o['raw_rows']), 9))
rows9 = [tuple(F.digit(v, k) for k in range(9)) for v in rows]
print('rows9:'); [print('  ', r) for r in rows9]
B = lin3.nullspace(rows9, 9)
print('nullspace:', B)
def ip(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3
print('B 与各约束行的内积:', [[ip(b, r) for r in rows9] for b in B])
m = F.build_minimal_fq(rows)
print('minimal:', m)
for v in m:
    v9 = tuple(F.digit(v, k) for k in range(9))
    print('  ', v9, '与约束行的内积', [ip(v9, r) for r in rows9])
print('lin3 源码节选:')
import inspect
print(inspect.getsource(lin3.nullspace))
print(inspect.getsource(lin3.canonical))
