p = '/Users/zesheng/work/discrete-mathematics/engineering/oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
a = "\ndef main():\n    m, b1, b2, b3, b4, neg = check_row_wit()\n"
assert s.count(a) == 1
code = '''

def restricted_tensor_stats(orbits, F, idx):
    """辛(5): 轨道 idx 上限制张量的数值: (约束行数, 维数, 三个循环展平秩, 非零表值数, Laderman 23 项限制后首因子非零的项数)。
    张量按 Agda 的读法: T c (a, b) (k′, k) = [b = k]·(par B c)(k′, a)"""
    o = [q for q in orbits if q["index"] == idx][0]
    rows9 = rows9_of(F, o["rows"])
    B = nullspace3(rows9, 9)
    d = len(B)

    def T(c, y, z):
        return sum(c[k] * (1 if y[1] == z[1] else 0) * B[k][3 * z[0] + y[0]] for k in range(d)) % 3

    cs = list(itertools.product(range(3), repeat=d))
    Tt = [[[T(c, y, z) for z in H.POS3] for y in H.POS3] for c in cs]
    rx = rank3([[Tt[i][j][k] for j in range(9) for k in range(9)] for i in range(3 ** d)], 81)
    ry = rank3([[Tt[i][j][k] for i in range(3 ** d) for k in range(9)] for j in range(9)], 9 * 3 ** d)
    rz = rank3([[Tt[i][j][k] for i in range(3 ** d) for j in range(9)] for k in range(9)], 9 * 3 ** d)
    first = [H.as_mat9(x) for x in C.laderman()[0]]
    nz = sum(any(ip3(a, r) for r in rows9) for a in first)
    return (len(rows9), d, (rx, ry, rz), sum(Tt[i][j][k] != 0 for i in range(3 ** d) for j in range(9) for k in range(9)), nz)

'''
s = s.replace(a, code + a)
a = '    print("Matrix3 subspace oracle: ALL_PASS")\n'
assert s.count(a) == 1
b = '''    for idx, want in ((19, (6, 3, (3, 6, 6), 162, 20)), (22, (6, 3, (3, 6, 6), 216, 20)), (28, (6, 3, (3, 9, 6), 324, 23)),
                      (63, (6, 3, (3, 9, 9), 324, 23)), (11, (7, 2, (2, 9, 9), 72, 22))):
        st = restricted_tensor_stats(orbits, wF, idx)
        print("M45–M48 辛(5) 轨道 %d 上的限制张量: (约束行数, 维数, 三个循环展平秩, 非零表值, Laderman 限制后首因子非零) = %s; 展平只到 %d, 内核的界见 Agda 件"
              % (idx, st, max(st[2])))
        assert st == want, (idx, st)
'''
s = s.replace(a, b + a)
# 文件头的说明加 (5)
a = "          负对照: 把候选的数字直接当成 V 里的坐标, 四条直线都与证书的叶子不同; 链截到深度 6 不闭合。\n"
assert s.count(a) == 1
s = s.replace(a, a + "      (5) 这五个子空间上限制张量的数值: 三个循环展平秩只到 6 / 6 / 9 / 9 / 9（都低于内核的界 9 / 9 / 10 / 10 / 10）, 非零表值数 > 0（非空转）,\n"
                   "          Laderman 23 项限制后首因子非零的项数。\n")
open(p, 'w', encoding='utf-8').write(s)
compile(s, 'x', 'exec')
print('ok', s.count('\n'))
