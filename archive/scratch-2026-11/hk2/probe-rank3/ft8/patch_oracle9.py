p = '/Users/zesheng/work/discrete-mathematics/engineering/oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
code = open('/tmp/hk2/probe-rank3/ft8/xin9_code.py', encoding='utf-8').read()
a = "\ndef main():\n    m, b1, b2, b3, b4, neg = check_row_wit()\n"
assert s.count(a) == 1
s = s.replace(a, code + a)
# 文件头: M47 / M48 → M49 / M50 / M51
i = s.index("  · src/Sovereign/Algebra/LinearAlgebra/TensorRankTreeGF3.agda（M47;")
k = s.index("本 oracle 不重证任何定理")
s = s[:i] + """  · src/Sovereign/Algebra/LinearAlgebra/TensorRankBacktrackGF3.agda（M49, 立项书 F-T8a; 一般 mask 的回溯树, 取代 M47）
      ★ sumFin-cut / rank-pad / ★ rank-pad′（补零项）/ unskip / skip≢ / skip-inj / ★ inj-≤ / ★ drops（同时丢弃 k 项）/
      BPath / data BT / argmax-ℕ / ★ module Walk（walk）/ nz-or-zero / ★★ bt-sound
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankLineGF3.agda（M50）
      ★ line-bound / ★ line-bound≡: Fin 1 上的张量至少 3·rk(M) 项（M39 的 SL-sum-rank 的读法）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankLeavesPlaneGF3.agda（M51; 实例, 生成器）
      证书 d = 2 的 6 条 backtracking 条目（轨道 8 / 11 / 13 / 14 / 16 / 17, 界 8 / 10 / 11 / 10 / 11 / 12）: ★★ V₈-bound … V₁₇-bound
""" + s[k:]
a = "  诚实边界: 这些只是数值事实; 叶子的界 ≥ 10 / ≥ 9 本身以 Agda 件与检查件为准。mask 只取路径一部分的 287 条回溯条目没有引理。\n"
assert s.count(a) == 1
s = s.replace(a, """  壬  d = 2 的六棵回溯树（M49–M51, 2026-11-29）: 每条按验证端的 DFS 重放, 数出叶子与内部节点, 按「mask 只选路径一部分」的叶子数;
      每片叶子的直线 = mask 候选（限制到 V 上的泛函）的零空间, 与证书叶子（约束行 ∪ mask 候选的零空间）相同, 界 = 3·rk;
      内核的 path-nth 从最新的一格数起, 所以内核里 mask 的值是证书位置倒过来的（n−1−q）。
      负对照: ① M 照抄证书方向而 path-nth 仍从最新数起（我第一版就是这样, 内核在第一片这样的叶子上报 orth 不成立）, 读出的候选与证书不同的叶子数;
      ② 候选直接取证书候选的前两个数字（不取泛函）, 与证书叶子不同的直线数。
  诚实边界: 这些只是数值事实; 叶子的界本身以 Agda 件与检查件为准。d ≥ 3 的回溯条目与级联的 degenerate 条目还没有进内核。
""")
a = '    print("Matrix3 subspace oracle: ALL_PASS")\n'
assert s.count(a) == 1
b = '''    want_trees = {8: (8, 15, 16), 11: (10, 4, 7), 13: (11, 15, 40), 14: (10, 7, 16), 16: (11, 15, 40), 17: (12, 40, 81)}
    tot_lv = tot_nd = tot_part = tot_n1 = tot_n2 = 0
    for idx in D2_TREES:
        tr = replay_tree_full(orbits, archive, wbase, wF, idx)
        n1, n2 = check_bt_tree_negatives(orbits, archive, wbase, wF, idx)
        partial_examples = [(path, pos) for (path, pos, _, _, _, _, _) in tr[7] if len(pos) != len(path)][:2]
        print("壬 轨道 %d: 界 %d, 约束 %d 条, 候选泛函 %s, 叶子 %d, 内部节点 %d, 部分 mask 的叶子 %d; 叶子 (路径, 证书 mask, 内核 M, h, 3·rk, 目标) 的前两片 %s; "
              "部分 mask 的例子 %s; 负对照: mask 方向读错时候选不同的叶子 %d, 候选错读时直线不同 %d"
              % (idx, tr[0], tr[1], tr[3], tr[4], tr[5], tr[6], tr[7][:2], partial_examples, n1, n2))
        assert (tr[0], tr[4], tr[5]) == want_trees[idx], (idx, tr[0], tr[4], tr[5])
        assert n1 > 0 and n2 == tr[4], (idx, n1, n2)
        tot_lv += tr[4]; tot_nd += tr[5]; tot_part += tr[6]; tot_n1 += n1; tot_n2 += n2
    print("壬 合计: 叶子 %d, 内部节点 %d, 部分 mask 的叶子 %d; 负对照合计 %d / %d" % (tot_lv, tot_nd, tot_part, tot_n1, tot_n2))
    assert (tot_lv, tot_nd) == (96, 200) and tot_part > 0
'''
s = s.replace(a, b + a)
open(p, 'w', encoding='utf-8').write(s)
compile(s, 'x', 'exec')
print('oracle 壬 补丁完成', s.count('\n'), '行')
