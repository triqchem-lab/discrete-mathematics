p = '/Users/zesheng/work/discrete-mathematics/engineering/oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("        assert n1 > 0 and n2 == tr[4], (idx, n1, n2)\n",
  "        # 读数: 方向读错只影响「部分 mask」的叶子（全选时倒过来还是同一组格子）; 候选错读时几乎每片叶子的直线都不同（轨道 17 有 1 片碰巧相同）\n"
  "        assert n1 == tr[6] and n2 >= tr[4] - 1, (idx, n1, n2)\n"),
 ("    assert (tot_lv, tot_nd) == (96, 200) and tot_part > 0\n",
  "    assert (tot_lv, tot_nd, tot_part, tot_n1, tot_n2) == (96, 200, 72, 72, 105), (tot_lv, tot_nd, tot_part, tot_n1, tot_n2)\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:50]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
compile(s, 'x', 'exec')
