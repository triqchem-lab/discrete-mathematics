p = '/Users/zesheng/work/discrete-mathematics/engineering/oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
a = '    orbits = base.parse_certificate(CERT_V1 + ".pb.txt")["orbits"]\n'
assert s.count(a) == 1
s = s.replace(a, '''    orbits = base.parse_certificate(CERT_V1 + ".pb.txt")["orbits"]
    for o in orbits:                                     # 与核对器 main 相同的预处理
        o["rows"] = F.rows_from_bytes_fq(b"".join(o["raw_rows"]), 9)
        o["dim"] = len(o["rows"])
        if o["rank_lower_bound"] is None:
            o["rank_lower_bound"] = 0
''')
open(p, 'w', encoding='utf-8').write(s)
compile(s, 'x', 'exec')
