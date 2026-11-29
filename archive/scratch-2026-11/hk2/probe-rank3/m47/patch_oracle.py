p = '/Users/zesheng/work/discrete-mathematics/engineering/oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
code = open('/tmp/hk2/probe-rank3/m47/xin_code.agdaless.py', encoding='utf-8').read()

a = "  · src/Sovereign/Algebra/LinearAlgebra/Matrix3SliceRankGF3.agda（M39, 立项书 F-T6d）\n"
assert s.count(a) == 1
b = """  · src/Sovereign/Algebra/LinearAlgebra/TensorRankLeafGF3.agda（M45, 立项书 F-T8; degenerate 与 backtracking 两类叶子的通用形状）
      ix / TB-ix / rank-ix / rank-coef / kill / kill-drop / rows-bound / rows-bound-y / ★ bt₁（一级回溯的可靠性）/
      ★ module FlattenRows（每列 3 行独立 ⟹ 沿 y 展平秩 9）/ ★ degen（退化: 限制到由系数给出的子空间）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3GF3.agda（M46; 实例）
      degenerate 轨道 19 / 22（★ V₁₉-bound′ / V₂₂-bound′: 至少 9 项, 经 M41 的 V₅-bound）;
      一级回溯轨道 28 / 63（13 个超平面各一张展平 9 证书; ★ V₂₈-bound / V₆₃-bound: 至少 10 项）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankTreeGF3.agda（M47; 叶子的 mask 取整条路径的任意深度回溯树）
      ★ argmax / data BT / res-eq / ★ res / ★ zero-sound（按燃料递归）/ ★ sound（按项数递归）/ nz-or-zero / ★★ bt-sound
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves2GF3.agda（M48; 实例）
      证书轨道 11（2 维, 界 10）的深度 7 的树: ★★ V₁₁-bound（至少 10 项）
"""
s = s.replace(a, a + b)

a = "（rank(切片) = 3·rk(A) 的全枚举在 M36 oracle 的乙里, 这里不重复;"
assert s.count(a) == 1
b = """  辛  degenerate 与 backtracking 两类叶子的形状（M45–M48）。约定: 证书条目的行是约束, V 是它们的零空间, 界是 ⟨3,3,3⟩ 限制到 V 之后的
      张量秩的下界; 首因子的数字下标是 3·行 + 列（与独立核对器的 build_mul_tensor 一致）。
      (1) 统计: 条目按技术 flatten / forced / degenerate / backtracking 的条数; degenerate 条目「加一条约束」之后的目标轨道按技术与界;
          backtracking 条目的最大深度分布, 叶子 mask 恰为整条路径的条数（其中深度 ≥ 2 的）, 叶子总数。
      (2) degenerate 轨道 19 / 22（M46）: V 是 3 维; V₅ = span{E₁₂ + 2·E₂₁, E₂₂} 的两个生成元落在 V 里, 在 V 的基上的坐标与 Agda 的表相同;
          证书那一步加上的约束不排斥 V₅（所以它的超平面恰好是 V₅）, 目标轨道是 5、界 9 = 本条的界。
          负对照: 换成 V₂₀ 的生成元, 有不在那个超平面里的。
      (3) 一级回溯轨道 28 / 63（M45 的 bt₁, M46）: V 是 3 维, 13 条候选限制到 V 上的泛函就是 V 的 13 个类; 每个超平面 2 维,
          6 行堆叠矩阵的秩都是 3（展平 9）; 证书的 13 片叶子全是深度 1、mask 只选最新一项、目标界 9, 1 + 9 ≥ 10。负对照: 把声明提到 11 就不闭合。
      (4) 轨道 11（M47 / M48, 深度 7 的树）: 证书的「极小约束」候选不在 V 里, 起作用的是它们限制到 V 上的泛函 ⟨B_k, m_i⟩;
          候选 i 的超平面直线 =（约束行 ∪ {m_i}）的零空间, 与证书的叶子逐条相同; 四条直线上的张量的循环展平界是 3、9、9、9
          （用独立核对器的 apply_constraints_fq + rank_lower_bound_flatten_fq 算）, 四片叶子 7 + 3、1 + 9 ×3 都闭合;
          证书 .btp 轨迹重放出的 (路径, mask, 目标界) 与 Agda 的树逐条相同。
          负对照: 把候选的数字直接当成 V 里的坐标, 四条直线都与证书的叶子不同; 链截到深度 6 不闭合。
      诚实边界: 这些只是数值事实; 叶子的界 ≥ 10 / ≥ 9 本身以 Agda 件与检查件为准。mask 只取路径一部分的 287 条回溯条目没有引理。
"""
s = s.replace(a, b + a)

i = s.index("def main():\n    m, b1, b2, b3, b4, neg = check_row_wit()\n")
s = s[:i] + code + s[i:]

a = '    print("Matrix3 subspace oracle: ALL_PASS")\n'
assert s.count(a) == 1
b = '''    orbits, archive, wbase, wF = load_certificate()
    kinds, dtargets, inherit, depth, full, full_deep, leaves = leaf_shape_stats(orbits, archive, wbase, wF)
    print("M45–M48 辛(1) 证书条目 %s; degenerate 加一条约束后的目标 (技术, 界) %s, 其中目标界 = 本条界的 %d 条; "
          "backtracking 最大深度分布 %s, 叶子 mask 恰为整条路径的 %d 条（其中深度 ≥ 2 的 %d 条）, 叶子总数 %d"
          % (dict(kinds), dict(dtargets), inherit, dict(depth), full, full_deep, leaves))
    assert dict(kinds) == {"flatten": 15, "forced": 2, "degenerate": 380, "backtracking": 339}
    assert dict(dtargets) == {("backtracking", 16): 334, ("degenerate", 10): 12, ("degenerate", 11): 12, ("degenerate", 12): 12, ("forced", 9): 10}
    assert inherit == 380 and full == 52 and full_deep == 20 and leaves == 18822872
    assert sum(v for (_, v) in depth) == 339 and dict(depth)[1] == 32
    d19, d22, dneg = check_degenerate_leaves(orbits, wF)
    print("M46 辛(2) degenerate 轨道 19: 约束 %d 条, V 是 %d 维, V₅ 的坐标 %s, V₅ ⊆ V %s, 证书的超平面包含 V₅ %s, 目标轨道 %d（%s, 界 %d）, 本条的界 %d; "
          "轨道 22: V₅ 的坐标 %s, 超平面包含 V₅ %s, 目标轨道 %d, 界 %d; 负对照: V₂₀ 的生成元里不在轨道 19 那个超平面里的 %d 个"
          % (d19[0], d19[1], d19[2], d19[3], d19[4], d19[5], d19[6], d19[7], d19[8], d22[2], d22[4], d22[5], d22[7], dneg))
    assert d19[:4] == (6, 3, [(1, 2, 0), (0, 0, 1)], True) and d22[:4] == (7, 3, [(0, 2, 0), (0, 0, 1)], True)
    assert d19[4] and d22[4] and dneg > 0
    assert d19[5:9] == (5, "forced", 9, 9) and d22[5:9] == (5, "forced", 9, 9)
    for idx in (28, 63):
        r = check_bt_depth1(orbits, archive, wbase, wF, idx)
        print("M45/M46 辛(3) 一级回溯轨道 %d: 约束 %d 条, V 是 %d 维, 候选 %d 条（V 里的类 %d 个）, 每个超平面 2 维且堆叠秩 3: %s; "
              "证书叶子 %d 片, 全是深度 1: %s, 全是 popcount 1: %s, 目标界 %s, 最小闭合值 %d ≥ %d; 负对照: 声明 11 时不闭合的叶子 %d 片"
              % ((idx,) + r[:3] + (r[3], r[4]) + r[5:8] + (r[8],) + r[9:12]))
        assert r[:9] == (6, 3, 13, 13, True, 13, True, True, (9,)) and r[9:12] == (10, 10, 13)
    r11 = check_bt_orbit11(orbits, archive, wbase, wF)
    print("M47/M48 辛(4) 轨道 11: 约束 %d 条, V 是 %d 维; 候选的泛函 %s; 直线的坐标 %s; 四个矩阵的秩 %s; 四条直线上的循环展平界 %s; "
          "证书的叶子 (路径, mask, 目标轨道, 技术, 界) %s; 最小闭合值 %d ≥ %d; "
          "负对照: 把候选的数字直接当坐标时与证书叶子不同的直线 %d 条, 链截到深度 6 的闭合值 %d"
          % (r11[0], r11[1], r11[2], r11[3], r11[4], r11[5], r11[6], r11[7], r11[8], r11[9], r11[10]))
    assert r11[:2] == (7, 2) and r11[2] == ((2, 0), (0, 1), (2, 1), (1, 1)) and r11[3] == ((0, 1), (1, 0), (1, 1), (2, 1))
    assert r11[4] == (1, 3, 3, 3) and r11[5] == (3, 9, 9, 9) and r11[7] == 10 and r11[8] == 10
    assert r11[6] == (((0, 0, 0, 0, 0, 0, 0), 127, 1, "flatten", 3), ((1,), 1, 3, "flatten", 9),
                      ((2,), 1, 3, "flatten", 9), ((3,), 1, 3, "flatten", 9))
    assert r11[9] == 4 and r11[10] == 9
'''
s = s.replace(a, b + a)
open(p, 'w', encoding='utf-8').write(s)
compile(s, 'x', 'exec')
print('oracle 补丁完成', s.count('\n'), '行', len(s.encode('utf-8')), '字节')
