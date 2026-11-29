p = '/Users/zesheng/work/discrete-mathematics/engineering/oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
code = open('/tmp/hk2/probe-rank3/ft8/gui_code.py', encoding='utf-8').read()
a = "\ndef main():\n    m, b1, b2, b3, b4, neg = check_row_wit()\n"
assert s.count(a) == 1
s = s.replace(a, code + a)
# 文件头
a = "  · src/Sovereign/Algebra/LinearAlgebra/TensorRankLeavesPlaneGF3.agda（M51; 实例, 生成器）\n"
assert s.count(a) == 1
s = s.replace(a, a + """  · src/Sovereign/Algebra/LinearAlgebra/TensorRankSubmatrixGF3.agda（M52）
      ★ module SubMatrix（bound: y-展平的 b×b 子矩阵有右逆 ⟹ 至少 b 项; FlattenRows 的一般化）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankPlaneFlatGF3.agda（M53; 实例, 生成器）
      证书 d = 1 的 3 条直线（轨道 1 / 2 / 3 ≥ 3 / 6 / 9）与 d = 2 的 7 个展平平面（轨道 4 / 6 ≥ 6, 7 / 9 / 10 / 12 / 15 ≥ 9）
""")
a = "  诚实边界: 这些只是数值事实; 叶子的界本身以 Agda 件与检查件为准。d ≥ 3 的回溯条目与级联的 degenerate 条目还没有进内核。\n"
assert s.count(a) == 1
s = s.replace(a, """  癸  d = 1、2 的 flatten 条目（M52 / M53, 2026-11-29）: 基矩阵的秩、三个循环展平秩; 直线的界 = 3·rk; 平面的界 = 沿 y 的展平秩
      （所以只需 y-展平的子矩阵证书）; 选中的行、列与右逆（G·C = I）。
      负对照: 界 6 的平面若行取字典序前 6 行、或列取字典序前 6 列, 子矩阵降秩。至此证书里 1 ≤ d ≤ 2 的 17 条全部有内核下界。
  诚实边界: 这些只是数值事实; 叶子的界本身以 Agda 件与检查件为准。d ≥ 3 的条目还没有进内核。
""")
a = '    print("Matrix3 subspace oracle: ALL_PASS")\n'
assert s.count(a) == 1
b = '''    flat_bad = [0, 0]
    for idx, bound in FLAT_ENTRIES:
        fe = check_flat_entry(orbits, wF, idx)
        assert fe[3][1] == bound and max(fe[3]) == bound, (idx, fe[3])
        if fe[1] == 1:
            print("癸 轨道 %d（直线, 界 %d）: 约束 %d 条, 基矩阵的秩 %s, 三个循环展平秩 %s = (1, 3·rk, 3·rk)" % (idx, bound, fe[0], fe[2], fe[3]))
            continue
        assert fe[7], (idx, "G·C ≠ I")
        print("癸 轨道 %d（平面, 界 %d）: 约束 %d 条, 基矩阵的秩 %s, 三个循环展平秩 %s（沿 y 的 = 界）; 行 %s, 列 %s, 右逆 C = %s, G·C = I %s; "
              "负对照: 行取前 %d 行时子矩阵的秩 %d, 列取前 %d 列时子矩阵的秩 %d"
              % (idx, bound, fe[0], fe[2], fe[3], fe[4], fe[5], fe[6], fe[7], bound, fe[8][0], bound, fe[8][1]))
        flat_bad[0] += fe[8][0] < bound
        flat_bad[1] += fe[8][1] < bound
    print("癸 负对照合计: 行取前 b 行时降秩的平面 %d / 7, 列取前 b 列时降秩的平面 %d / 7" % tuple(flat_bad))
    assert flat_bad[0] >= 1 and flat_bad[1] >= 1
'''
s = s.replace(a, b + a)
open(p, 'w', encoding='utf-8').write(s)
compile(s, 'x', 'exec')
print('oracle 癸 补丁完成', s.count('\n'), '行')
