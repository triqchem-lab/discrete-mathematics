#!/usr/bin/env python3
# oracle 子段: 轻条目 18 条（补 31 / 64 / 67）+ 重条目 18 条。
p = '/Users/zesheng/work/discrete-mathematics/engineering/oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()


def rep(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a[:80])
    s = s.replace(a, b)


rep("""D3_LIGHT_TREES = (23, 24, 25, 27, 29, 30, 33, 37, 38, 51, 71, 73, 79, 100, 101)
""", """D3_LIGHT_TREES = (23, 24, 25, 27, 29, 30, 31, 33, 37, 38, 51, 64, 67, 71, 73, 79, 100, 101)   # 叶子数 ≤ 61、不在 M46 的 18 条
D3_HEAVY_TREES = (32, 35, 36, 39, 40, 41, 43, 44, 45, 49, 50, 55, 58, 60, 65, 69, 70, 88)        # 其余 18 条, 一条一个分册
# 更正 2026-11-29: 第一版把轻条目列成 15 条, 凭印象漏了轨道 31 / 64 / 67（各 13 片叶子）。「轻 / 重」的分界由程序数出:
# d = 3 的 38 条 backtracking 里叶子数 ≤ 61 的 20 条, 其中 28、63 在 M46。
assert len(set(D3_LIGHT_TREES)) == 18 and len(set(D3_HEAVY_TREES)) == 18 \
    and not (set(D3_LIGHT_TREES) & set(D3_HEAVY_TREES)) and not ((set(D3_LIGHT_TREES) | set(D3_HEAVY_TREES)) & {28, 63}) \
    and len(set(D3_LIGHT_TREES) | set(D3_HEAVY_TREES) | {28, 63}) == 38
""")
rep("""    d3_want = {23: (10, 13, 4), 24: (10, 13, 1), 25: (10, 13, 4), 27: (10, 17, 2), 29: (10, 13, 1), 30: (10, 13, 4),
               33: (12, 24, 24), 37: (11, 39, 80), 38: (11, 39, 80), 51: (12, 24, 24), 71: (12, 61, 48), 73: (12, 61, 48),
               79: (13, 24, 16), 100: (13, 13, 1), 101: (13, 13, 1)}
""", """    d3_want = {23: (10, 13, 4), 24: (10, 13, 1), 25: (10, 13, 4), 27: (10, 17, 2), 29: (10, 13, 1), 30: (10, 13, 4),
               31: (11, 13, 5), 33: (12, 24, 24), 37: (11, 39, 80), 38: (11, 39, 80), 51: (12, 24, 24),
               64: (12, 13, 3), 67: (12, 13, 3), 71: (12, 61, 48), 73: (12, 61, 48), 79: (13, 24, 16), 100: (13, 13, 1), 101: (13, 13, 1)}
""")
rep("""    assert d3_tot == [380, 338, 0, 380, 195, 5, 8] and d3_bad == [0, 0, 0], (d3_tot, d3_bad)
    assert d3_old == [104, 4328], d3_old
""", """    assert d3_tot == [419, 349, 0, 419, 234, 5, 8] and d3_bad == [0, 0, 0], (d3_tot, d3_bad)
    assert d3_old == [137, 5566], d3_old
    # 18 条重条目（一条一个分册）: 同样的核对
    d3h_want = {32: (11, 275, 340), 35: (12, 2663, 3789), 36: (12, 2663, 3789), 39: (12, 2236, 2844), 40: (11, 668, 512), 41: (11, 668, 512),
                43: (11, 570, 544), 44: (11, 305, 200), 45: (12, 2317, 2844), 49: (11, 346, 200), 50: (11, 243, 128), 55: (12, 847, 1035),
                58: (12, 631, 576), 60: (12, 201, 243), 65: (12, 1978, 2385), 69: (11, 243, 128), 70: (12, 636, 576), 88: (13, 133, 192)}
    d3h_tot = [0] * 7
    d3h_bad = [0] * 3
    d3h_old = [0, 0]
    for idx in D3_HEAVY_TREES:
        r = d3_tree_transport(orbits, archive, wbase, wF, idx)
        assert (r[0], r[1], r[2]) == d3h_want[idx] and r[3] + r[4] == r[1] and r[5] == 13, (idx, r)
        assert r[8:11] == (0, 0, 0), (idx, r)
        d3h_tot = [a + b for a, b in zip(d3h_tot, (r[1], r[2], r[3], r[4], r[5], r[6], r[7]))]
        d3h_bad = [a + b for a, b in zip(d3h_bad, r[8:11])]
        d3h_old = [a + b for a, b in zip(d3h_old, r[11:13])]
    print("丑 续 重条目: 18 条合计 叶子 %d, 内部节点 %d, 直线 %d, 平面 %d, 平面块 %d（有转置 %d, 落到轨道 5 的 %d）; "
          "搬运数据失配合计 (eqA, eqB, 修正公式的逐点等式) = %s; 第一版公式被否的块 %d, 不成立的点 %d"
          % tuple(d3h_tot + [tuple(d3h_bad)] + d3h_old))
    assert d3h_tot == [17623, 20837, 3262, 14361, 234, 10, 3] and d3h_bad == [0, 0, 0], (d3h_tot, d3h_bad)
    assert d3h_old == [188, 6434], d3h_old
""")
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert s2 == s
print('oracle 已改, %d 字符' % len(s))
