#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""M38 / M39 oracle: 一般子空间的容量不等式（M38）与切片秩 = 3·rk（M39）的数值对应（零第三方依赖）

对应的 Agda 件:
  · src/Sovereign/Algebra/LinearAlgebra/Matrix3SubspaceGF3.agda（M38, 立项书 F-T6c）
      ★ sub-le（切片族至少 (u+1)+n 项）、★★ cap-sub（#{P-项} + (u+1+n) ≤ r）、cap₃、full-le11′（= M37 的 11）
  · src/Sovereign/Algebra/LinearAlgebra/Matrix3F27GF3.agda（M40）
      ★ F27-det（27 个行列式逐个算, 26 个非零元全可逆）、F27-inj、H₈、w / orth、W-eq / W-eq? / W-eq→span、
      ★★ F27-cap（首因子落在 W 里的项数 N 满足 N + 11 ≤ r）、F27-cap⊥
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankForced3GF3.agda（M41, 立项书 F-T7s）
      证书轨道 5（余维 7）上的 forced product: ★ slice₅ / slice₅′ / normalize₅（三次切片规范化）/ S₅-eval /
      ★★ res-bound₅（余项至少 6 项）/ ★★ V₅-bound（轨道 5 上的张量至少 9 项）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankForcedGenGF3.agda（M42, 通用骨架）
      r+3 / arith₃ / ★ span-bound（切片组合的嵌入若单射, 则维数 ≤ 项数）/ G¹ G² R¹ R² Res（余项的通用定义）/
      G¹-val G²-val / ★ module Normalize3（normalize: 三个单积切片 ⟹ 余项只有 r ∸ 3 项）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankForced3bGF3.agda（M43, 立项书 F-T7s 续）
      证书轨道 20（余维 6）上的 forced product, 建在 M42 上: ★ slice₂₀ / g₂₀-w / ★ normalize₂₀ / ★ S₂₀-eval / ★ Wemb /
      ★★ res-bound₂₀（余项至少 9 项）/ ★★ V₂₀-bound（轨道 20 上的张量至少 12 项）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankForcedExactGF3.agda（M44, 两片叶子的精确秩）
      ★ module DiagBlock（dec: 基矩阵都是秩 1 块的线性组合 ⟹ TB B 有 P·3 项分解）/ ★ pieces₂₀ / dec₂₀（12 项分解）/
      ★★ T₂₀-min（T₂₀ 的秩恰为 12）/ ★ pieces₅ / dec₅（9 项分解）/ ★★ T₅-min（T₅ 的秩恰为 9）
  · src/Sovereign/Algebra/LinearAlgebra/Matrix3SliceRankGF3.agda（M39, 立项书 F-T6d）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankLeafGF3.agda（M45, 立项书 F-T8; degenerate 与 backtracking 两类叶子的通用形状）
      ix / TB-ix / rank-ix / rank-coef / kill / kill-drop / rows-bound / rows-bound-y / ★ bt₁（一级回溯的可靠性）/
      ★ module FlattenRows（每列 3 行独立 ⟹ 沿 y 展平秩 9）/ ★ degen（退化: 限制到由系数给出的子空间）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3GF3.agda（M46; 实例）
      degenerate 轨道 19 / 22（★ V₁₉-bound′ / V₂₂-bound′: 至少 9 项, 经 M41 的 V₅-bound）;
      一级回溯轨道 28 / 63（13 个超平面各一张展平 9 证书; ★ V₂₈-bound / V₆₃-bound: 至少 10 项）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankBacktrackGF3.agda（M49, 立项书 F-T8a; 一般 mask 的回溯树, 取代 M47）
      ★ sumFin-cut / rank-pad / ★ rank-pad′（补零项）/ unskip / skip≢ / skip-inj / ★ inj-≤ / ★ drops（同时丢弃 k 项）/
      BPath / data BT / argmax-ℕ / ★ module Walk（walk）/ nz-or-zero / ★★ bt-sound
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankLineGF3.agda（M50）
      ★ line-bound / ★ line-bound≡: Fin 1 上的张量至少 3·rk(M) 项（M39 的 SL-sum-rank 的读法）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankLeavesPlaneGF3.agda（M51; 实例, 生成器）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankSubmatrixGF3.agda（M52）
      ★ module SubMatrix（bound: y-展平的 b×b 子矩阵有右逆 ⟹ 至少 b 项; FlattenRows 的一般化）
  · src/Sovereign/Algebra/LinearAlgebra/TensorRankPlaneFlatGF3.agda（M53; 实例, 生成器）
      证书 d = 1 的 3 条直线（轨道 1 / 2 / 3 ≥ 3 / 6 / 9）与 d = 2 的 7 个展平平面（轨道 4 / 6 ≥ 6, 7 / 9 / 10 / 12 / 15 ≥ 9）
      证书 d = 2 的 6 条 backtracking 条目（轨道 8 / 11 / 13 / 14 / 16 / 17, 界 8 / 10 / 11 / 10 / 11 / 12）: ★★ V₈-bound … V₁₇-bound
本 oracle 不重证任何定理（裁决在 Agda 内核）。它守住七件事, 每条都打印「前提成立数」并断言 > 0:
  甲  行无关见证的搜索（与 row-wit 同形的三步搜索, 用在 Aᵀ 上）在全枚举 19683 个 A 上:
      选出的 n 个 Aᵀ 的行（= A 的列）线性无关; n = rk(A)（与 RankF 一致, 用独立的 RREF 秩 gf3_rank 对账）;
      把它们嵌进切片的行 (σₜ, b) 后这 3n 行线性无关, 且 3n = rank(切片) —— SL-sum-rank 在每个 A 上取等。
      负对照: 把「Aᵀ 的行」换成「A 的行」（我最初把切片的行读成 A 的行, 被类型检查否掉）, 嵌进切片后在部分 A 上线性相关。
  乙  转置恒等式全枚举: det(Aᵀ) = det(A)（19683 个）; xminor(Aᵀ; r,c,p,q) = xminor(A; c,r,q,p)（19683 × 81 组）; rk(Aᵀ) = rk(A)。
  丙  无迹超平面实例（检查件 chk-traceless-9 的数值对应）: 八个生成元都与 I₃ 正交、秩为 8（无迹矩阵共 3⁸ = 6561 个,
      所以无迹超平面是 8 维, 生成元恰好张满）; Laderman 23 项分解里迹为零的首因子 N = 12 个, N + 9 = 21 ≤ 23（余 2）。
  丁  F27 = span{I, N, N²}（N 是 x³ + 2x + 2 的友矩阵）: 27 个元素里非零且不可逆的 0 个; W 的六个生成元（与 Agda 件的 w
      出自同一张表）都满足三条定义方程、秩 6、与 I、N、N² 正交; 三条方程定义的集合有 3⁶ = 729 个矩阵且全部与 I、N、N² 正交
      （所以 W-eq 恰是 F27^⊥）; 第 2 行的三个因变量公式在集合上全部成立; Laderman 23 项里满足三条方程的首因子 N = 1, N + 11 = 12 ≤ 23。
      负对照: 去掉 w₀ 的一个修正项后与 I 不正交; 少一条方程后集合不是 729 个。
  戊  轨道 5 = V₅ = span{E₁₂ + 2·E₂₁, E₂₂} 上的 forced product（M41）: 8 个非零元的秩分布 1,1,2,2,2,2,2,2;
      沿第二因子 y 的 9 个切片的秩是 0/1/2 各三个（三个单积切片各强制一项）; 余项的闭式
      S(x, (k′,k), b) = [b=k]·([x=0]·[k′=1] + [x=1]·[k′=2]) − [k′=2]·[x=0]·E(b,k) 与直接按定义算出的余项逐点相同
      （30 组随机未知量）, 且对有效未知量 E 的全部 3⁹ 种取值都有 6 个线性独立的 z-切片;
      镜像框架的「把强制切片按系数加进其余切片、取三个循环位的最优展平秩、再取最小」: 3 + 6 = 9, 与证书的 claim 相同
      （缺省只枚举起作用的 3 个系数共 27 组; FORCED_FULL=1 时枚举全部 3⁹ 组）。
      负对照: 我最初的错误模型（以为 k ≠ b 处强制项为零）在同样的随机未知量上失配 > 0 处;
      初等机制在 V₅ 上直接只给出 4（E 表值 6）, 都低于 9。
  己  轨道 20 = V₂₀ = span{E₁₂ + 2·E₂₀, E₂₁, E₂₂}（= 第 0 行为 0 的矩阵）上的 forced product（M43, 建在通用骨架 M42 上）:
      26 个非零元全部奇异, 秩分布 1×8、2×18; 沿第三变元 z = (k′, k) 的 9 个切片的秩是 0/1/3 各三个
      （三个单积切片 z = (1, k) 各强制一项, z = (2, k) 是秩 3 切片）; 余项的闭式
      S(δ x, (a, b), (2, k)) = [b = k]·m(a, x) − [a = 2][x = 0]·E(b, k), m(a, x) = 2[a = 0][x = 0] + [a = 1][x = 1] + [a = 2][x = 2],
      与直接按定义算出的余项逐点相同（40 组随机未知量）, 且对有效未知量 E 的全部 3⁹ 种取值, 限制在 z = (2, k) 上的余项的
      y-展平秩（行 y = (a, b), 列 (x, k)）都是 9（与轨道 5 同样的消法: 未知量只进入 x = 0 那一行, 靠 x = 2 行上的修正项消掉; 这里三行得 9, 轨道 5 两行得 6）;
      镜像框架的枚举（3⁹ 组全部）: 最小最优展平秩 9, 3 + 9 = 12, 与证书的 claim 相同。
      负对照: 把 E 变号、或去掉强制项的因子 [a = 2], 闭式与直接计算都有失配; 初等机制在 V₂₀ 上直接只给出 5（E 表值 6）, 都低于 12。
  庚  两片 forced product 叶子的精确秩（M44）: 把张量按 Y、Z 的列切开, 每一列上是同一个 3×3×3 小张量 𝒯(c; u; v), 而 V 的基矩阵都是
      秩 1 块的线性组合（V₂₀ 四块、V₅ 三块）, 所以 𝒯 有 4 项 / 3 项分解, 整个张量有 12 项 / 9 项分解 —— 与内核的下界（12、9）相合,
      即真实秩恰为 12 与 9, 证书这两片叶子的界都是紧的。这里核对: 这两个分解在全部点上逐点正确（0 失配）, 且抽掉任何一项都拼不出
      （没有凑数的零项）; 秩 1 块按所属基矩阵加起来恰是 V 的基矩阵。对照: Laderman 的 23 项限制到 V₂₀ 后首因子不为零的还有 16 项。
    辛  degenerate 与 backtracking 两类叶子的形状（M45–M48）。约定: 证书条目的行是约束, V 是它们的零空间, 界是 ⟨3,3,3⟩ 限制到 V 之后的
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
      (5) 这五个子空间上限制张量的数值: 三个循环展平秩只到 6 / 6 / 9 / 9 / 9（都低于内核的界 9 / 9 / 10 / 10 / 10）, 非零表值数 > 0（非空转）,
          Laderman 23 项限制后首因子非零的项数。
      壬  d = 2 的六棵回溯树（M49–M51, 2026-11-29）: 每条按验证端的 DFS 重放, 数出叶子与内部节点, 按「mask 只选路径一部分」的叶子数;
      每片叶子的直线 = mask 候选（限制到 V 上的泛函）的零空间, 与证书叶子（约束行 ∪ mask 候选的零空间）相同, 界 = 3·rk;
      内核的 path-nth 从最新的一格数起, 所以内核里 mask 的值是证书位置倒过来的（n−1−q）。
      负对照: ① M 照抄证书方向而 path-nth 仍从最新数起（我第一版就是这样, 内核在第一片这样的叶子上报 orth 不成立）, 读出的候选与证书不同的叶子数;
      ② 候选直接取证书候选的前两个数字（不取泛函）, 与证书叶子不同的直线数。
  癸  d = 1、2 的 flatten 条目（M52 / M53, 2026-11-29）: 基矩阵的秩、三个循环展平秩; 直线的界 = 3·rk; 平面的界 = 沿 y 的展平秩
      （所以只需 y-展平的子矩阵证书）; 选中的行、列与右逆（G·C = I）。
      负对照: 界 6 的平面若行取字典序前 6 行、或列取字典序前 6 列, 子矩阵降秩。至此证书里 1 ≤ d ≤ 2 的 17 条全部有内核下界。
  诚实边界: 这些只是数值事实; 叶子的界本身以 Agda 件与检查件为准。d ≥ 3 的条目还没有进内核。
（rank(切片) = 3·rk(A) 的全枚举在 M36 oracle 的乙里, 这里不重复; SL-det≥9 是它在 det ≠ 0 情形的读法:
      det ≠ 0 ⟹ rk = 3 ⟹ 切片秩 9。可逆矩阵的个数 11232 = |GL(3,3)| = 26·18·24 在乙里顺带核对。）

诚实边界: 这些是数值事实, 不是证明。cap-sub / sub-le 本身（「任何分解都满足 …」）无法暴力验证
（分解空间太大）, 定理以 Agda 件与检查件为准; 这里只核对它的前提在具体实例上成立。
用法: python3 engineering/oracle_matrix_subspace_gf3.py
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import oracle_rank3_witness_gf3 as O                 # gf3_rank（RREF 秩, 独立实现）
import oracle_tensor_rank_capacity_gf3 as C          # laderman()
import oracle_matrix_hyperplane_gf3 as H             # as_mat9 / ent / eye / dot3 / MATS3


def transpose(a):
    return tuple(H.ent(a, j, i) for i in range(3) for j in range(3))


def det3(a):
    """3×3 行列式（与 Matrix3DetGF3.det₉ 同一公式）"""
    e = lambda i, j: H.ent(a, i, j)
    return ((e(0, 0) * e(1, 1) * e(2, 2) + e(0, 1) * e(1, 2) * e(2, 0) + e(0, 2) * e(1, 0) * e(2, 1))
            - (e(0, 2) * e(1, 1) * e(2, 0) + e(0, 1) * e(1, 0) * e(2, 2) + e(0, 0) * e(1, 2) * e(2, 1))) % 3


def xminor(a, r, c, p, q):
    """交叉子式（与 Matrix3CrossGF3.xminor 同一公式）: A(r,c)·A(p,q) − A(p,c)·A(r,q)"""
    return (H.ent(a, r, c) * H.ent(a, p, q) - H.ent(a, p, c) * H.ent(a, r, q)) % 3


def rank_of(a):
    return O.gf3_rank([tuple(H.ent(a, i, j) for j in range(3)) for i in range(3)])


def row_wit(m):
    """行无关见证的搜索（与 row-wit 同形）: 返回 (n, σ)。用在 Aᵀ 上时 σ 是 A 的列指标。"""
    if det3(m) != 0:
        return 3, (0, 1, 2)
    piv = next(((r, c) for r in range(3) for c in range(3) if H.ent(m, r, c) != 0), None)
    if piv is None:
        return 0, ()
    r, c = piv
    xm = next(((p, q) for p in range(3) for q in range(3) if xminor(m, r, c, p, q) != 0), None)
    if xm is None:
        return 1, (r,)
    return 2, (r, xm[0])


def slice_rows(a):
    """切片矩阵的 9 行: 行 (a, b) 在列 (k', k) 处 = [b = k]·A[k'][a]"""
    return [[H.ent(a, kp, ab[0]) if ab[1] == k else 0 for kp in range(3) for k in range(3)] for ab in H.POS3]


def embedded_rows(a, sigma):
    """行族 (σₜ, b) 嵌进切片的行: t < n × b < 3, 共 3n 行（与 SL-y / remQuot 的次序一致: 先 b 后 t）"""
    rows = slice_rows(a)
    return [rows[3 * s + b] for b in range(3) for s in sigma]      # 行 (a, b) 的序号是 3a + b


def check_row_wit():
    """甲: 返回 (矩阵数, 见证行不独立的个数, n ≠ rk(A) 的个数, 嵌入行不独立的个数, 3n ≠ rank(切片) 的个数,
    负对照「用 A 的行」里嵌入行线性相关的矩阵数)"""
    m = b1 = b2 = b3 = b4 = neg = 0
    for a in H.MATS3:
        m += 1
        at = transpose(a)
        n, sigma = row_wit(at)
        rows_at = [tuple(H.ent(at, s, j) for j in range(3)) for s in sigma]
        if O.gf3_rank(rows_at) != n:
            b1 += 1
        rk = rank_of(a)
        if n != rk:
            b2 += 1
        emb = embedded_rows(a, sigma)
        if O.gf3_rank([tuple(r) for r in emb]) != 3 * n:
            b3 += 1
        if 3 * n != O.gf3_rank([tuple(r) for r in slice_rows(a)]):
            b4 += 1
        # 负对照: 见证取在 A 的行上（我最初的错法）
        n2, sigma2 = row_wit(a)
        if O.gf3_rank([tuple(r) for r in embedded_rows(a, sigma2)]) != 3 * n2:
            neg += 1
    return m, b1, b2, b3, b4, neg


def check_transpose():
    """乙: 返回 (det 失配数, xminor 失配数, xminor 比较次数, rk 失配数, 可逆矩阵数)"""
    bd = bx = br = nx = inv = 0
    for a in H.MATS3:
        at = transpose(a)
        if det3(at) != det3(a):
            bd += 1
        if det3(a) != 0:
            inv += 1
        if rank_of(at) != rank_of(a):
            br += 1
        for r in range(3):
            for c in range(3):
                for p in range(3):
                    for q in range(3):
                        nx += 1
                        if xminor(at, r, c, p, q) != xminor(a, c, r, q, p):
                            bx += 1
    return bd, bx, nx, br, inv


def traceless_gens():
    """无迹超平面的八个生成元（与检查件 chk-traceless-9 的 w 逐一相同, 行优先 9 元组）"""
    e = H.eye
    add = lambda u, v: tuple((x + y) % 3 for x, y in zip(u, v))
    scale = lambda k, u: tuple((k * x) % 3 for x in u)
    return [e(0, 1), e(0, 2), e(1, 0), e(1, 2), e(2, 0), e(2, 1),
            add(e(0, 0), scale(2, e(1, 1))), add(e(0, 0), scale(2, e(2, 2)))]


def trace(a):
    return sum(H.ent(a, i, i) for i in range(3)) % 3


def check_traceless():
    """丙: 返回 (正交的生成元数, 生成元的秩（9 维空间里的 8 个向量）, 无迹矩阵的总数, Laderman 迹为零的首因子数 N, 首因子总数)

    N = 12 是实测值（我原先凭印象猜 14, 算出来不是）; 无迹矩阵共 3⁸ = 6561 个, 所以无迹超平面是 8 维,
    秩为 8 的 8 个生成元恰好把它张满。"""
    g = traceless_gens()
    I3 = tuple(1 if i == j else 0 for i in range(3) for j in range(3))
    orth = sum(1 for u in g if H.dot3(u, I3) == 0)
    rk = O.gf3_rank([tuple(u) for u in g])
    ntr = sum(1 for a in H.MATS3 if trace(a) == 0)
    A, _, _, _ = C.laderman()
    first = [H.as_mat9(M) for M in A]
    n0 = sum(1 for u in first if trace(u) == 0)
    return orth, rk, ntr, n0, len(first)


N3 = (0, 0, 1, 1, 0, 1, 0, 1, 0)                 # x³ + 2x + 2 的友矩阵
N2 = (0, 1, 0, 0, 1, 1, 1, 0, 1)                 # N·N
I3 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
F27 = (I3, N3, N2)
# W 的六个生成元: [((行, 列), 系数), …]（与 Matrix3F27GF3.agda 的 w 逐项相同）
W_TERMS = (
    (((0, 0), 1), ((2, 0), 1), ((2, 2), 2)),
    (((0, 1), 1), ((2, 0), 2)),
    (((0, 2), 1), ((2, 1), 2)),
    (((1, 0), 1), ((2, 1), 2)),
    (((1, 1), 1), ((2, 2), 2)),
    (((1, 2), 1), ((2, 0), 2), ((2, 1), 2)),
)


def w_gen(sv):
    u = [0] * 9
    for (p, c) in W_TERMS[sv]:
        u[3 * p[0] + p[1]] = c
    return tuple(u)


def eqs(a):
    """W 的三条定义方程的左边"""
    return ((a[0] + a[4] + a[8]) % 3, (a[2] + a[3] + a[5] + a[7]) % 3, (a[1] + a[4] + a[5] + a[6] + a[8]) % 3)


def in_W(a):
    return eqs(a) == (0, 0, 0)


def check_f27():
    """丁: 返回 (F27 的元素数, 非零且不可逆的个数, 满足三条方程的生成元数, 生成元的秩, 与 F27 正交的 (生成元, 基矩阵) 对数,
    三条方程定义的集合的大小, 其中与 F27 不正交的个数, 第 2 行因变量公式不成立的个数, Laderman 里落在集合里的首因子数,
    负对照: 去掉 w₀ 的修正项 −E₂₂ 后与 I 的内积, 少一条方程后的集合大小)"""
    elems = set()
    bad = 0
    for x in range(3):
        for y in range(3):
            for z in range(3):
                a = tuple((x * F27[0][k] + y * F27[1][k] + z * F27[2][k]) % 3 for k in range(9))
                elems.add(a)
                if (x, y, z) != (0, 0, 0) and det3(a) == 0:
                    bad += 1
    gens = [w_gen(sv) for sv in range(6)]
    ok_eq = sum(1 for u in gens if in_W(u))
    rk = O.gf3_rank(gens)
    orth = sum(1 for u in gens for f in F27 if H.dot3(u, f) == 0)
    ws = [a for a in H.MATS3 if in_W(a)]
    notorth = sum(1 for a in ws for f in F27 if H.dot3(a, f) != 0)
    dep_bad = sum(1 for a in ws if (a[6] - (a[0] - a[1] - a[5])) % 3 != 0
                  or (a[7] - (-a[2] - a[3] - a[5])) % 3 != 0 or (a[8] - (-a[0] - a[4])) % 3 != 0)
    A, _, _, _ = C.laderman()
    first = [H.as_mat9(M) for M in A]
    n0 = sum(1 for u in first if in_W(u))
    w0_broken = tuple((v - (2 if k == 8 else 0)) % 3 for k, v in enumerate(gens[0]))   # 去掉 2·E₂₂
    two_eq = sum(1 for a in H.MATS3 if eqs(a)[:2] == (0, 0))
    return len(elems), bad, ok_eq, rk, orth, len(ws), notorth, dep_bad, n0, H.dot3(w0_broken, I3), two_eq


V5 = ((0, 0, 0, 0, 0, 1, 0, 2, 0),      # E₁₂ + 2·E₂₁（行优先）
      (0, 0, 0, 0, 0, 0, 0, 0, 1))      # E₂₂
Y1, Y2 = (1, 1), (1, 2)                 # 第二、三个单积切片的位置 y = (1, 1)、(1, 2)


def t5(x, y, z):
    """V₅ 上的张量在第 x 个系数基向量处的值: [b = k]·(V₅ x)(k′, a)（与 Agda 的 ★ T₅-eval 同一公式）"""
    return H.ent(V5[x], z[0], y[0]) if y[1] == z[1] else 0


def zrank(rows):
    return O.gf3_rank([tuple(r) for r in rows])


def g5(j, z):
    """单积切片的第二因子: g₅ j z = 2·[z = (2, j)]"""
    return 2 if z == (2, j) else 0


def residual_direct(u, v, w, x, kp, k, b):
    """三次规范化后的余项, 直接按定义算（不经过闭式）。u、v、w 是未知量: Pos 3 → {0,1,2} 的函数（按 3a+b 编号）"""
    z, yb = (kp, k), (2, b)
    g1 = (g5(1, z) - u[3 * Y1[0] + Y1[1]] * g5(0, z)) % 3
    g2 = (g5(2, z) - u[3 * Y2[0] + Y2[1]] * g5(0, z) - v[3 * Y2[0] + Y2[1]] * g1) % 3
    f = 1 if x == 0 else 0                     # f₅ (δ x) = [x = 0]
    return (t5(x, yb, z) - f * (g5(0, z) * u[3 * yb[0] + yb[1]] + g1 * v[3 * yb[0] + yb[1]] + g2 * w[3 * yb[0] + yb[1]])) % 3


def E_of(u, v, w):
    """有效未知量 E(b, k): 强制项在 z = (2, k)、y = (2, b) 处的合计（Agda 的 E₅）"""
    out = [[0] * 3 for _ in range(3)]
    for b in range(3):
        for k in range(3):
            zb, yb = (2, k), (2, b)
            g1 = (g5(1, zb) - u[3 * Y1[0] + Y1[1]] * g5(0, zb)) % 3
            g2 = (g5(2, zb) - u[3 * Y2[0] + Y2[1]] * g5(0, zb) - v[3 * Y2[0] + Y2[1]] * g1) % 3
            out[b][k] = (g5(0, zb) * u[3 * yb[0] + yb[1]] + g1 * v[3 * yb[0] + yb[1]] + g2 * w[3 * yb[0] + yb[1]]) % 3
    return out


def residual_closed(x, kp, k, b, E):
    """余项的闭式（Agda 的 ★ S₅-eval）: [b = k]·([x = 0]·[k′ = 1] + [x = 1]·[k′ = 2]) − [k′ = 2]·[x = 0]·E(b, k)"""
    base = (1 if b == k else 0) * ((1 if x == 0 else 0) * (1 if kp == 1 else 0) + (1 if x == 1 else 0) * (1 if kp == 2 else 0))
    return (base - (1 if kp == 2 else 0) * (1 if x == 0 else 0) * E[b][k]) % 3


def best_flatten(tt):
    """三个循环位的最优展平秩。tt[b][x][z]: b 是切片 y = (2, b) 的指标, x 是系数基向量, z 按 (k′, k) 展开成 0..8"""
    return max(zrank([[tt[b][x][z] for x in range(2) for z in range(9)] for b in range(3)]),
               zrank([[tt[b][x][z] for b in range(3) for z in range(9)] for x in range(2)]),
               zrank([[tt[b][x][z] for b in range(3) for x in range(2)] for z in range(9)]))


def forced_enum(effective_only):
    """镜像框架的 forced product: 三个秩 2 切片 y = (2, b), 把三个单积切片 y = (1, b′) 按系数加进去, 枚举取最小。
    返回 (3 + 最小最优展平秩, 枚举的组数)。effective_only = True 时只枚举起作用的 3 个系数（b′ = b）。"""
    r2p = [[[t5(x, (2, b), H.POS3[z]) for z in range(9)] for x in range(2)] for b in range(3)]
    r1 = [[[t5(x, (1, bp), H.POS3[z]) for z in range(9)] for x in range(2)] for bp in range(3)]
    combos = (itertools.product(range(3), repeat=9) if not effective_only
              else ([[d[b] if bp == b else 0 for b in range(3) for bp in range(3)] for d in itertools.product(range(3), repeat=3)]))
    mn, n = 99, 0
    for co in combos:
        n += 1
        tt = [[list(r) for r in r2p[b]] for b in range(3)]
        idx = 0
        for b in range(3):
            for bp in range(3):
                d = co[idx]
                idx += 1
                if d:
                    for x in range(2):
                        for z in range(9):
                            tt[b][x][z] = (tt[b][x][z] + d * r1[bp][x][z]) % 3
        mn = min(mn, best_flatten(tt))
    return 3 + mn, n


def check_forced_v5(full=False):
    """戊: 返回 (非零元的秩分布, 沿 y 的 9 个切片的秩, 有效未知量 3⁹ 种取值里 z-展平秩低于 6 的个数,
    闭式与直接计算失配的个数（30 组随机未知量）, 负对照: 错误模型的失配个数, 框架式枚举的界, 枚举的组数,
    不加强制切片时的最优展平秩, 初等机制在 V₅ 上直接给出的界, 初等机制的 E 表值)"""
    dist = sorted(rank_of(tuple((a * V5[0][k] + b * V5[1][k]) % 3 for k in range(9)))
                  for a in range(3) for b in range(3) if (a, b) != (0, 0))
    sr = [zrank([[t5(x, (a, b), H.POS3[z]) for z in range(9)] for x in range(2)]) for (a, b) in H.POS3]
    low = 0
    for E in H.MATS3:
        Emat = [[E[3 * b + k] for k in range(3)] for b in range(3)]        # 有效未知量 E(b, k) 取遍 3⁹ 种
        rows = [[residual_closed(x, kp, k, b, Emat) for x in range(2) for b in range(3)] for kp in range(3) for k in range(3)]
        if zrank(rows) < 6:
            low += 1
    bad = bad_wrong = 0
    for u, v, w in zip(H.sample_mats(30, 20261129), H.sample_mats(30, 20261130), H.sample_mats(30, 20261201)):
        E = E_of(u, v, w)
        wrong = [[E[b][k] if b == k else 0 for k in range(3)] for b in range(3)]     # 我最初的错法: 以为 k ≠ b 处强制项为零
        for x in range(2):
            for kp in range(3):
                for k in range(3):
                    for b in range(3):
                        d = residual_direct(u, v, w, x, kp, k, b)
                        bad += d != residual_closed(x, kp, k, b, E)
                        bad_wrong += d != residual_closed(x, kp, k, b, wrong)
    fb, ncomb = forced_enum(effective_only=not full)
    base = best_flatten([[[t5(x, (2, b), H.POS3[z]) for z in range(9)] for x in range(2)] for b in range(3)])
    # 初等机制 E(U) = dim U + 3·minrank(U) − 1: 在 V₅ 本身上直接算, 以及对 V₅ 的所有子空间取最大（4 条直线 + V₅）
    nz = [tuple((a * V5[0][k] + b * V5[1][k]) % 3 for k in range(9)) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
    lines = {}
    for a in nz:
        lines.setdefault(H.canonical(a), []).append(rank_of(a))
    elem_direct = 2 + 3 * min(rank_of(a) for a in nz) - 1
    elem_E = max([1 + 3 * min(r) - 1 for r in lines.values()] + [elem_direct])
    return dist, sr, low, bad, bad_wrong, fb, ncomb, base, elem_direct, elem_E

V20 = ((0, 0, 0, 0, 0, 1, 2, 0, 0),      # E₁₂ + 2·E₂₀（行优先）
       (0, 0, 0, 0, 0, 0, 0, 1, 0),      # E₂₁
       (0, 0, 0, 0, 0, 0, 0, 0, 1))      # E₂₂
Z20, X20 = (lambda k: (1, k)), (lambda k: (2, k))   # 单积切片 z = (1, k); 秩 3 切片、见证点 y = (2, k)


def idx(p):
    """Out 3 / Pos 3 的点 (k′, k) 的编号 3k′ + k"""
    return 3 * p[0] + p[1]


def t20(x, y, z):
    """V₂₀ 上的张量在第 x 个系数基向量处的值: [b = k]·(V₂₀ x)(k′, a)（与 Agda 的 ★ T₂₀-eval 同一公式）"""
    return H.ent(V20[x], z[0], y[0]) if y[1] == z[1] else 0


def g20(j, y):
    """单积切片的第二因子: g₂₀ j (a, b) = [a = 2][b = j]"""
    return 1 if (y[0] == 2 and y[1] == j) else 0


def G1_20(u, y):
    """第二次规范化时单积切片的第二因子（Agda 的 G¹ g₂₀ ζ₂₀ u）"""
    return (g20(1, y) - u[idx(Z20(1))] * g20(0, y)) % 3


def G2_20(u, v, y):
    """第三次规范化时单积切片的第二因子（Agda 的 G² g₂₀ ζ₂₀ u v）"""
    return (g20(2, y) - u[idx(Z20(2))] * g20(0, y) - v[idx(Z20(2))] * G1_20(u, y)) % 3


def residual_direct20(u, v, w, x, y, z):
    """三次规范化后的余项, 直接按定义算（不经过闭式）。u、v、w 是未知量: Out 3 → {0,1,2} 的函数（按 3k′ + k 编号）"""
    f = 1 if x == 0 else 0
    return (t20(x, y, z) - f * (g20(0, y) * u[idx(z)] + G1_20(u, y) * v[idx(z)] + G2_20(u, v, y) * w[idx(z)])) % 3


def E_of20(u, v, w):
    """有效未知量 E(b, k): 强制项在 y = (2, b)、z = (2, k) 处的合计（Agda 的 E₂₀）"""
    out = [[0] * 3 for _ in range(3)]
    for b in range(3):
        for k in range(3):
            y, z = X20(b), X20(k)
            out[b][k] = (g20(0, y) * u[idx(z)] + G1_20(u, y) * v[idx(z)] + G2_20(u, v, y) * w[idx(z)]) % 3
    return out


def row20(x, a):
    """(V₂₀ x) 的第 2 行第 a 列 = m(a, x) = 2[a = 0][x = 0] + [a = 1][x = 1] + [a = 2][x = 2]"""
    return H.ent(V20[x], 2, a)


def residual_closed20(x, a, b, E):
    """余项在 z = (2, k) 上的闭式（Agda 的 ★ S₂₀-eval）: [b = k]·m(a, x) − [a = 2][x = 0]·E(b, k)。返回 k = 0, 1, 2 三个值"""
    return [((1 if b == k else 0) * row20(x, a) - (1 if a == 2 else 0) * (1 if x == 0 else 0) * E[b][k]) % 3
            for k in range(3)]


def yflat20(E):
    """限制在 z = (2, k) 三片上的余项的 y-展平秩: 行 y = (a, b), 列 (x, k)"""
    return zrank([[residual_closed20(x, a, b, E)[k] for x in range(3) for k in range(3)] for a in range(3) for b in range(3)])


def best_flatten20(tt):
    """三个循环位的最优展平秩。tt[k][x][y]: k 是切片 z = (2, k) 的指标, x 是系数基向量, y 按 (a, b) 展开成 0..8"""
    return max(zrank([[tt[k][x][y] for x in range(3) for y in range(9)] for k in range(3)]),
               zrank([[tt[k][x][y] for k in range(3) for y in range(9)] for x in range(3)]),
               zrank([[tt[k][x][y] for k in range(3) for x in range(3)] for y in range(9)]))


def forced_enum20():
    """镜像框架的 forced product: 三个秩 3 切片 z = (2, k), 把三个单积切片 z = (1, k′) 按系数加进去, 枚举全部 3⁹ 组取最小。
    返回 (3 + 最小最优展平秩, 枚举的组数, 最优展平秩低于 9 的组数)。"""
    r2p = [[[t20(x, H.POS3[y], X20(k)) for y in range(9)] for x in range(3)] for k in range(3)]
    r1 = [[[t20(x, H.POS3[y], Z20(kp)) for y in range(9)] for x in range(3)] for kp in range(3)]
    mn, n, low = 99, 0, 0
    for co in itertools.product(range(3), repeat=9):
        n += 1
        tt = [[list(r) for r in r2p[k]] for k in range(3)]
        i = 0
        for k in range(3):
            for kp in range(3):
                d = co[i]
                i += 1
                if d:
                    for x in range(3):
                        for y in range(9):
                            tt[k][x][y] = (tt[k][x][y] + d * r1[kp][x][y]) % 3
        bf = best_flatten20(tt)
        mn = min(mn, bf)
        low += bf < 9
    return 3 + mn, n, low


def check_forced_v20():
    """己: 返回 (非零元的秩分布, 沿 z 的 9 个切片的秩, 有效未知量 3⁹ 种取值里 y-展平秩低于 9 的个数,
    闭式与直接计算失配的个数（40 组随机未知量, z = (2, k) 上）, 负对照: E 变号后的失配个数, 负对照: 去掉因子 [a = 2] 后的失配个数,
    框架式枚举的界, 枚举的组数, 枚举里最优展平秩低于 9 的组数, 不加强制切片时的最优展平秩,
    初等机制在 V₂₀ 上直接给出的界, 初等机制的 E 表值)"""
    nz = [tuple((a * V20[0][k] + b * V20[1][k] + c * V20[2][k]) % 3 for k in range(9))
          for a in range(3) for b in range(3) for c in range(3) if (a, b, c) != (0, 0, 0)]
    dist = sorted(rank_of(m) for m in nz)
    sz = [zrank([[t20(x, H.POS3[y], H.POS3[z]) for y in range(9)] for x in range(3)]) for z in range(9)]
    low = 0
    for E in H.MATS3:
        Emat = [[E[3 * b + k] for k in range(3)] for b in range(3)]        # 有效未知量 E(b, k) 取遍 3⁹ 种
        low += yflat20(Emat) < 9
    bad = bad_neg = bad_noa = 0
    for u, v, w in zip(H.sample_mats(40, 20261129), H.sample_mats(40, 20261130), H.sample_mats(40, 20261201)):
        E = E_of20(u, v, w)
        neg = [[(-x) % 3 for x in row] for row in E]
        for x in range(3):
            for a in range(3):
                for b in range(3):
                    cl = residual_closed20(x, a, b, E)
                    for k in range(3):
                        d = residual_direct20(u, v, w, x, (a, b), X20(k))
                        bad += d != cl[k]
                        bad_neg += d != residual_closed20(x, a, b, neg)[k]
                        # 错法: 以为强制项不带因子 [a = 2]（在 a ≠ 2 处也有贡献）
                        wrong = ((1 if b == k else 0) * row20(x, a) - (1 if x == 0 else 0) * E[b][k]) % 3
                        bad_noa += d != wrong
    fb, ncomb, nlow = forced_enum20()
    base = best_flatten20([[[t20(x, H.POS3[y], X20(k)) for y in range(9)] for x in range(3)] for k in range(3)])
    # 初等机制 E(U) = dim U + 3·minrank(U) − 1: 在 V₂₀ 本身上直接算, 以及对 V₂₀ 的所有直线、平面取最大
    lines = {}
    for m in nz:
        lines.setdefault(H.canonical(m), []).append(rank_of(m))
    elem_direct = 3 + 3 * min(rank_of(m) for m in nz) - 1
    planes = {}
    for i in range(len(nz)):
        for j in range(i + 1, len(nz)):
            A, B = nz[i], nz[j]
            if H.canonical(A) == H.canonical(B):
                continue
            el = set()
            for s in range(3):
                for t in range(3):
                    if (s, t) != (0, 0):
                        el.add(H.canonical(tuple((s * A[k] + t * B[k]) % 3 for k in range(9))))
            planes[frozenset(el)] = min(rank_of(m) for m in nz if H.canonical(m) in el)
    elem_E = max([1 + 3 * min(r) - 1 for r in lines.values()] + [2 + 3 * mr - 1 for mr in planes.values()] + [elem_direct])
    return dist, sz, low, bad, bad_neg, bad_noa, fb, ncomb, nlow, base, elem_direct, elem_E

# ---- 庚: 两片叶子的精确秩（M44）----
# (系数, 行 u, 列 v, 所属基矩阵): 基矩阵 t = Σ 系数·e_u·e_vᵀ
PIECES20 = ((1, 1, 2, 0), (2, 2, 0, 0), (1, 2, 1, 1), (1, 2, 2, 2))   # E₁₂ + 2·E₂₀,  E₂₁,  E₂₂
PIECES5 = ((1, 1, 2, 0), (2, 2, 1, 0), (1, 2, 2, 1))                   # E₁₂ + 2·E₂₁,  E₂₂


def terms_from_pieces(pieces, dim):
    """(块 p, 列 k) 上的项: 第一因子 = 系数·c_t, 第二因子 = E(v, k), 第三因子 = E(u, k)（与 Agda 的 DiagBlock.fa / fb / fc 同一公式）"""
    out = []
    for (sg, u, v, t) in pieces:
        a = [0] * dim
        a[t] = sg
        for k in range(3):
            out.append((tuple(a), H.eye(v, k), H.eye(u, k)))
    return out


def eval_terms(terms, c, y, z, dim):
    return sum(sum(a[j] * c[j] for j in range(dim)) * H.ent(b, y[0], y[1]) * H.ent(g, z[0], z[1]) for a, b, g in terms) % 3


def check_exact(t, V, pieces):
    """庚: 返回 (项数, 逐点失配数, 抽掉某一项仍能拼出的项数, 秩 1 块按所属基矩阵加起来是否恰是 V 的基矩阵)"""
    dim = len(V)
    terms = terms_from_pieces(pieces, dim)
    val = lambda c, y, z: sum(c[j] * t(j, y, z) for j in range(dim)) % 3      # noqa: E731
    bad = 0
    for c in itertools.product(range(3), repeat=dim):
        for y in H.POS3:
            for z in H.POS3:
                bad += eval_terms(terms, c, y, z, dim) != val(c, y, z)
    probe_cs = [tuple(1 if j == i else 0 for j in range(dim)) for i in range(dim)] + [tuple([1] * dim), tuple([2] * dim)]
    dead = 0
    for i in range(len(terms)):
        rest = terms[:i] + terms[i + 1:]
        dead += all(eval_terms(rest, c, y, z, dim) == val(c, y, z) for c in probe_cs for y in H.POS3 for z in H.POS3)
    span_ok = True
    for tb in range(dim):
        acc = [0] * 9
        for (sg, u, v, t) in pieces:
            if t == tb:
                m = H.as_mat9(H.eye(u, v))
                acc = [(acc[k] + sg * m[k]) % 3 for k in range(9)]
        span_ok = span_ok and tuple(acc) == tuple(V[tb])
    return len(terms), bad, dead, span_ok


# ---- 辛: degenerate 与 backtracking 两类叶子的形状（M45–M48; 立项书 F-T8）----
# 约定: 证书条目的行是约束, V 是它们的零空间, 界是 ⟨3,3,3⟩ 限制到 V 之后的张量秩的下界;
#       首因子的数字下标是 3·行 + 列（独立核对器的 build_mul_tensor 也是这个读法）; 9 元组一律行优先。
CERT_V1 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "wang_f3ext", "certs", "matrix_q03_n333_v1")
B5_TAB = PIECES5                                   # V₅ 的基 = 秩 1 块之和（与 M41 / M44 的 B₅ 同一张表）


def ip3(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


def rref3(rows, n):
    """GF(3) 上的行约化: 返回 (RREF, 主元列)"""
    R = [list(r) for r in rows]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(R)) if R[i][c]), None)
        if p is None:
            continue
        R[r], R[p] = R[p], R[r]
        s = 1 if R[r][c] == 1 else 2
        R[r] = [(x * s) % 3 for x in R[r]]
        for i in range(len(R)):
            if i != r and R[i][c]:
                f = R[i][c]
                R[i] = [(x - f * y) % 3 for x, y in zip(R[i], R[r])]
        piv.append(c)
        r += 1
        if r == len(R):
            break
    return R, piv


def nullspace3(rows, n):
    """约束行的零空间的一组基（每个自由变量一个向量）"""
    R, piv = rref3(rows, n)
    out = []
    for f in [c for c in range(n) if c not in piv]:
        v = [0] * n
        v[f] = 1
        for r, p in enumerate(piv):
            v[p] = (-R[r][f]) % 3
        out.append(tuple(v))
    return out


def rank3(rows, n):
    return len(rref3(rows, n)[1])


def canonical3(w):
    """非零向量的规范代表: 第一个非零分量为 1"""
    fz = next(k for k in range(len(w)) if w[k])
    s = 1 if w[fz] == 1 else 2
    return tuple((x * s) % 3 for x in w)


def same_line(v, w):
    return canonical3(v) == canonical3(w)


def coords3(B, target):
    """Σ cₘ·B[m] = target 的系数向量（直接枚举 3^dim 组）"""
    sol = [c for c in itertools.product(range(3), repeat=len(B))
           if tuple(sum(c[m] * B[m][k] for m in range(len(B))) % 3 for k in range(9)) == target]
    assert len(sol) == 1, "坐标不唯一或不存在"
    return sol[0]


def basis_from_pieces(pieces, dim):
    """秩 1 块按所属基矩阵相加 = V 的基矩阵"""
    out = []
    for t in range(dim):
        acc = [0] * 9
        for (sg, u, v, tb) in pieces:
            if tb == t:
                m = H.as_mat9(H.eye(u, v))
                acc = [(acc[k] + sg * m[k]) % 3 for k in range(9)]
        out.append(tuple(acc))
    return out


def rows9_of(F, rows):
    return [tuple(F.digit(v, k) for k in range(9)) for v in rows]


def load_certificate():
    """读 v1 证书与回溯轨迹: 返回 (orbits, archive, wang_cert_check, wang_cert_check_fq)"""
    import wang_cert_check as base
    import wang_cert_check_fq as F
    F.P = 3
    orbits = base.parse_certificate(CERT_V1 + ".pb.txt")["orbits"]
    for o in orbits:                                     # 与核对器 main 相同的预处理
        o["rows"] = F.rows_from_bytes_fq(b"".join(o["raw_rows"]), 9)
        o["dim"] = len(o["rows"])
        if o["rank_lower_bound"] is None:
            o["rank_lower_bound"] = 0
    archive = base.load_btp(CERT_V1 + ".btp")
    return orbits, archive, base, F


def leaf_shape_stats(orbits, archive, base, F):
    """辛(1): 各类条数、degenerate 的目标、backtracking 的深度与 mask 形状、叶子总数"""
    kinds = {}
    for o in orbits:
        kinds[o["kind"]] = kinds.get(o["kind"], 0) + 1
    index_of = {tuple(o["rows"]): o for o in orbits}
    dtargets = {}
    inherit = 0
    for o in orbits:
        if o["kind"] != "degenerate":
            continue
        t = index_of[tuple(F.canonical_from_witness_fq(o["rows"] + [o["extra_constraint"]], o["query_elem"], o["store_elem"]))]
        key = (t["kind"], t["rank_lower_bound"])
        dtargets[key] = dtargets.get(key, 0) + 1
        inherit += t["rank_lower_bound"] == o["rank_lower_bound"]
    depth = {}
    full = full_deep = leaves = 0
    for o in orbits:
        if o["kind"] != "backtracking":
            continue
        pr = base.decode_proof(archive[o["index"]])
        sizes, masks = pr["sizes"], pr["masks"]
        assert all((m >> (s - 1)) & 1 for s, m in zip(sizes, masks)), "mask 必须选最新一项"
        depth[max(sizes)] = depth.get(max(sizes), 0) + 1
        leaves += len(sizes)
        if all(m == (1 << s) - 1 for s, m in zip(sizes, masks)):
            full += 1
            full_deep += max(sizes) >= 2
    return (tuple(sorted(kinds.items())), tuple(sorted(dtargets.items())), inherit, tuple(sorted(depth.items())),
            full, full_deep, leaves)


def check_degenerate_leaves(orbits, F):
    """辛(2): 轨道 19 / 22 的退化继承。
    返回 (19 的结果, 22 的结果, 负对照 = V₂₀ 的生成元里不在轨道 19 那个超平面里的个数);
    每个结果 = (约束行数, V 的维数, V₅ 在 V 的基上的坐标, V₅ ⊆ V, 证书的超平面包含 V₅, 目标轨道, 目标的技术, 目标的界, 本条的界)"""
    index_of = {tuple(o["rows"]): o for o in orbits}
    V5 = basis_from_pieces(B5_TAB, 2)
    V20 = basis_from_pieces(PIECES20, 3)

    def hyperplane(idx):
        o = [q for q in orbits if q["index"] == idx][0]
        ext9 = rows9_of(F, o["rows"] + [o["extra_constraint"]])
        tgt = index_of[tuple(F.canonical_from_witness_fq(o["rows"] + [o["extra_constraint"]], o["query_elem"], o["store_elem"]))]
        return o, ext9, tgt

    def one(idx, basis):
        o, ext9, tgt = hyperplane(idx)
        rows9 = rows9_of(F, o["rows"])
        B = nullspace3(rows9, 9)
        inside = all(ip3(b, r) == 0 for b in basis for r in rows9)
        s = [coords3(B, b) for b in basis] if inside else None
        contains = all(ip3(b, r) == 0 for b in basis for r in ext9)
        return (len(rows9), len(B), s, inside, contains, tgt["index"], tgt["kind"], tgt["rank_lower_bound"], o["rank_lower_bound"])

    neg = sum(not all(ip3(b, r) == 0 for r in hyperplane(19)[1]) for b in V20)
    return one(19, V5), one(22, V5), neg


def replay_tree(orbits, archive, base, F, idx):
    """按核对器的 DFS 重放一条 backtracking 条目的全部叶子: (路径, mask, 目标轨道, 目标的技术, 目标的界)"""
    index_of = {tuple(o["rows"]): o for o in orbits}
    o = [q for q in orbits if q["index"] == idx][0]
    rows = list(o["rows"])
    minimal = F.build_minimal_fq(rows)
    pr = base.decode_proof(archive[idx])
    out = []
    pi = [0]

    def dfs(max_idx, path):
        p = pi[0]
        size = pr["sizes"][p]
        if len(path) == size:
            mask = pr["masks"][p]
            ext = rows + [minimal[path[i]] for i in range(len(path)) if (mask >> i) & 1]
            t = index_of[tuple(F.canonical_from_witness_fq(ext, pr["queries"][p], pr["stores"][p]))]
            out.append((tuple(path), mask, t["index"], t["kind"], t["rank_lower_bound"]))
            pi[0] += 1
            return
        assert len(path) < o["rank_lower_bound"] - 1
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(len(minimal) - 1, [])
    assert pi[0] == len(pr["sizes"])
    return o, rows, minimal, out


def check_bt_depth1(orbits, archive, base, F, idx):
    """辛(3): 一级回溯的轨道。
    返回 (约束行数, V 的维数, 候选数, 这些泛函在 V 里的类数, 每个超平面 2 维且堆叠秩 3, 叶子数, 全是深度 1, 全是 popcount 1,
            目标界的集合, 最小闭合值, 本条的界, 负对照 = 声明 11 时不闭合的叶子数)"""
    o, rows, minimal, leaves = replay_tree(orbits, archive, base, F, idx)
    rows9 = rows9_of(F, rows)
    B = nullspace3(rows9, 9)
    M9 = rows9_of(F, minimal)
    W = [tuple(ip3(b, m) for b in B) for m in M9]            # 候选限制到 V 上的泛函
    stacked_ok = True
    for w in W:
        A = nullspace3([list(w)], len(B))                    # 超平面在 V 的基上的坐标（2 行）
        rowsH = [[sum(A[x][m] * B[m][3 * kp + a] for m in range(len(B))) % 3 for a in range(3)]
                 for x in range(2) for kp in range(3)]      # 6 行 (x, k′), 每行是矩阵的第 k′ 行
        stacked_ok = stacked_ok and len(A) == 2 and rank3(rowsH, 3) == 3
    best = min(bin(m).count("1") + b for (_, m, _, _, b) in leaves)
    return (len(rows), len(B), len(minimal), len({canonical3(w) for w in W}), stacked_ok, len(leaves),
            all(d == 1 for (p, m, _, _, _) in leaves for d in [len(p)]),
            all(bin(m).count("1") == 1 for (_, m, _, _, _) in leaves),
            tuple(sorted({b for (_, _, _, _, b) in leaves})), best, o["rank_lower_bound"],
            sum(bin(m).count("1") + b < 11 for (_, m, _, _, b) in leaves))


def check_bt_orbit11(orbits, archive, base, F):
    """辛(4): 轨道 11 的深度 7 的树。
    返回 (约束行数, V 的维数, 候选的泛函, 直线的坐标, 四个矩阵的秩, 四条直线上的循环展平界, 证书的叶子, 最小闭合值, 本条的界,
            负对照 = 把候选的数字直接当成 V 里坐标时与证书叶子不同的直线数, 负对照 = 链截到深度 6 的闭合值)"""
    o, rows, minimal, leaves = replay_tree(orbits, archive, base, F, 11)
    rows9 = rows9_of(F, rows)
    B = nullspace3(rows9, 9)
    M9 = rows9_of(F, minimal)
    W = [tuple(ip3(b, m) for b in B) for m in M9]
    Hs, ranks, flats, wrong = [], [], [], 0
    base_tensor = base.build_mul_tensor(3, 3, 3)
    for i, w in enumerate(W):
        hs = nullspace3([list(w)], len(B))
        assert len(hs) == 1
        Hs.append(hs[0])
        vec9 = tuple(sum(hs[0][k] * B[k][j] for k in range(len(B))) % 3 for j in range(9))
        assert same_line(vec9, nullspace3(rows9 + [M9[i]], 9)[0]), "直线 ≠ (约束行 ∪ {m_i}) 的零空间"
        ranks.append(rank3([[vec9[3 * r + c] for c in range(3)] for r in range(3)], 3))
        t = F.apply_constraints_fq(base_tensor, rows + [minimal[i]], 9, 9, 9)
        flats.append(F.rank_lower_bound_flatten_fq(t, 9, 9, 9, 9))
        # 负对照的读法: 取候选的前 dim 个数字当坐标
        trunc = tuple(M9[i][k] for k in range(len(B)))
        hs2 = nullspace3([list(trunc)], len(B))
        vec2 = tuple(sum(hs2[0][k] * B[k][j] for k in range(len(B))) % 3 for j in range(9)) if len(hs2) == 1 else None
        wrong += vec2 is None or not same_line(vec2, vec9)
    best = min(bin(m).count("1") + b for (_, m, _, _, b) in leaves)
    return (len(rows), len(B), tuple(W), tuple(Hs), tuple(ranks), tuple(flats), tuple(leaves), best, o["rank_lower_bound"],
            wrong, min(6 + leaves[0][4], best))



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


# ---- 壬: d = 2 的六棵回溯树（M49–M51）----
D2_TREES = (8, 11, 13, 14, 16, 17)


def replay_tree_full(orbits, archive, base, F, idx):
    """壬: 重放轨道 idx 的回溯树, 数出内部节点, 并按内核的读法（path-nth 从最新的一格数起）整理每片叶子。
    返回 (界, 约束行数, V 的基, 候选泛函, 叶子数, 内部节点数, 部分 mask 的叶子数, 叶子表);
    叶子表的每项 = (路径, 证书 mask 位置（从最早数起）, 内核 M 的值（从最新数起）, 直线坐标 h, 3·rk(M), 目标轨道, 目标界)"""
    o = [q for q in orbits if q["index"] == idx][0]
    rows = list(o["rows"])
    rows9 = rows9_of(F, rows)
    B = nullspace3(rows9, 9)
    minimal = F.build_minimal_fq(rows)
    M9 = rows9_of(F, minimal)
    W = [tuple(ip3(b, m) for b in B) for m in M9]                # 候选限制到 V 上的泛函
    index_of = {tuple(q["rows"]): q for q in orbits}
    pr = base.decode_proof(archive[idx])
    leaves = []
    nodes = [0]
    pi = [0]

    def dfs(max_idx, path):
        p = pi[0]
        size = pr["sizes"][p]
        n = len(path)
        if n == size:
            mask = pr["masks"][p]
            pos = [q for q in range(n) if (mask >> q) & 1]
            assert pos and pos[-1] == n - 1                         # 验证端: mask 必含最新一项
            hs = nullspace3([list(W[path[q]]) for q in pos], len(B))
            assert len(hs) == 1, (idx, path, pos)
            h = hs[0]
            vec9 = tuple(sum(h[j] * B[j][t] for j in range(len(B))) % 3 for t in range(9))
            rk = rank3([[vec9[3 * r + c] for c in range(3)] for r in range(3)], 3)
            ext = rows + [minimal[path[q]] for q in pos]
            tgt = index_of[tuple(F.canonical_from_witness_fq(ext, pr["queries"][p], pr["stores"][p]))]
            assert same_line(vec9, nullspace3(rows9 + [M9[path[q]] for q in pos], 9)[0])
            assert 3 * rk == tgt["rank_lower_bound"], (idx, path, rk, tgt["rank_lower_bound"])
            leaves.append((tuple(path), tuple(pos), tuple(n - 1 - q for q in pos), tuple(h), 3 * rk,
                           tgt["index"], tgt["rank_lower_bound"]))
            pi[0] += 1
            return
        nodes[0] += 1
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(len(minimal) - 1, [])
    assert pi[0] == len(pr["sizes"])
    partial = sum(1 for (path, pos, _, _, _, _, _) in leaves if len(pos) != len(path))
    return (o["rank_lower_bound"], len(rows), B, tuple(W), len(leaves), nodes[0], partial, tuple(leaves))


def check_bt_tree_negatives(orbits, archive, base, F, idx):
    """壬的负对照。返回 (负对照 1, 负对照 2):
    负对照 1 = M 的值照抄证书方向（从最早数起）而 path-nth 仍从最新数起时, 内核读出的 mask 候选与证书不同的叶子数
    （我第一版就是这样写的, 内核在第一片这样的叶子上报 orth 不成立）;
    负对照 2 = 候选向量直接取证书候选的前两个数字（不取泛函 ⟨B_k, m_i⟩）时, 与证书叶子不同的直线数"""
    o = [q for q in orbits if q["index"] == idx][0]
    rows = list(o["rows"])
    rows9 = rows9_of(F, rows)
    B = nullspace3(rows9, 9)
    minimal = F.build_minimal_fq(rows)
    M9 = rows9_of(F, minimal)
    W = [tuple(ip3(b, m) for b in B) for m in M9]
    W_raw = [(m[0], m[1]) for m in M9]
    pr = base.decode_proof(archive[idx])
    neg1 = neg2 = 0
    pi = [0]

    def dfs(max_idx, path):
        nonlocal neg1, neg2
        p = pi[0]
        n = len(path)
        if n == pr["sizes"][p]:
            mask = pr["masks"][p]
            pos = [q for q in range(n) if (mask >> q) & 1]
            cert_cands = [path[q] for q in pos]
            kernel_cands = [path[n - 1 - q] for q in pos]            # 内核读法（M 取证书方向时）
            neg1 += kernel_cands != cert_cands
            hs = nullspace3([list(W_raw[path[q]]) for q in pos], len(B))
            wrong = (len(hs) == 1 and same_line(
                tuple(sum(hs[0][j] * B[j][t] for j in range(len(B))) % 3 for t in range(9)),
                nullspace3(rows9 + [M9[path[q]] for q in pos], 9)[0]))
            neg2 += (not wrong)
            pi[0] += 1
            return
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(len(minimal) - 1, [])
    assert pi[0] == len(pr["sizes"])
    return neg1, neg2


# ---- 癸: d = 1、2 的 flatten 条目（M52 / M53）----
FLAT_ENTRIES = ((1, 3), (2, 6), (3, 9), (4, 6), (6, 6), (7, 9), (9, 9), (10, 9), (12, 9), (15, 9))


def inv_gf3(G):
    """GF(3) 上方阵的逆（Gauss–Jordan）; 不可逆返回 None"""
    b = len(G)
    A = [list(G[j]) + [1 if i == j else 0 for i in range(b)] for j in range(b)]
    for c in range(b):
        p = next((i for i in range(c, b) if A[i][c]), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        s = 1 if A[c][c] == 1 else 2
        A[c] = [(x * s) % 3 for x in A[c]]
        for i in range(b):
            if i != c and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % 3 for x, y in zip(A[i], A[c])]
    return [row[b:] for row in A]


def flat_y(B):
    """y-展平 F[y][(x, k′, k)] = [b = k]·B[x](k′, a), y = 3a + b"""
    d = len(B)
    return {(3 * a + b, (x, kp, k)): (B[x][3 * kp + a] if b == k else 0)
            for x in range(d) for a in range(3) for b in range(3) for kp in range(3) for k in range(3)}


def submatrix(Fm, rows, cols):
    return [[Fm[(y, c)] for c in cols] for y in rows]


def choose_flat(B, bound):
    """M53 的选法: b = 9 时行全取; 否则按字典序贪心取无关的行; 列按字典序贪心取使子矩阵满秩; C = 子矩阵的逆。
    返回 (行, 列, C)"""
    d = len(B)
    Fm = flat_y(B)
    cols_all = [(x, kp, k) for x in range(d) for kp in range(3) for k in range(3)]
    rows = list(range(9))
    if bound < 9:
        rows, cur = [], []
        for y in range(9):
            if rank3(submatrix(Fm, cur + [y], cols_all), len(cols_all)) > len(cur):
                cur = cur + [y]
                rows.append(y)
        rows = rows[:bound]
    cols, G = [], []
    for c in cols_all:
        Gt = submatrix(Fm, rows, cols + [c])
        if rank3(Gt, len(cols) + 1) > len(cols):
            cols.append(c)
            G = Gt
        if len(cols) == bound:
            break
    assert len(cols) == bound, (len(cols), bound)
    C = inv_gf3(G)
    assert C is not None
    return rows, cols, C, G


def check_flat_entry(orbits, F, idx):
    """癸: 一条 flatten 条目的数据。
    返回 (约束行数, 维数, 基矩阵的秩, 三个循环展平秩, 选中的行, 选中的列, G·C = I 是否成立,
          负对照 1: 行改取字典序前 b 行时子矩阵的秩, 负对照 2: 列改取字典序前 b 列时子矩阵的秩)"""
    o = [q for q in orbits if q["index"] == idx][0]
    bound = o["rank_lower_bound"]
    B = nullspace3(rows9_of(F, o["rows"]), 9)
    d = len(B)
    assert 9 - len(o["rows"]) == d
    rks = [rank3([[B[k][3 * r + c] for c in range(3)] for r in range(3)], 3) for k in range(d)]
    cs = list(itertools.product(range(3), repeat=d))
    P3 = list(itertools.product(range(3), repeat=2))

    def T(c, y, z):
        return sum(c[k] * (1 if y[1] == z[1] else 0) * B[k][3 * z[0] + y[0]] for k in range(d)) % 3

    Tt = [[[T(c, y, z) for z in P3] for y in P3] for c in cs]
    cyc = (rank3([[Tt[i][j][k] for j in range(9) for k in range(9)] for i in range(3 ** d)], 81),
           rank3([[Tt[i][j][k] for i in range(3 ** d) for k in range(9)] for j in range(9)], 9 * 3 ** d),
           rank3([[Tt[i][j][k] for i in range(3 ** d) for j in range(9)] for k in range(9)], 9 * 3 ** d))
    if d == 1:
        assert cyc == (1, 3 * rks[0], 3 * rks[0]) and bound == 3 * rks[0], (idx, cyc, rks)
        return (len(o["rows"]), d, rks, cyc, None, None, None, None, None)
    rows, cols, C, G = choose_flat(B, bound)
    assert cyc[1] == bound and max(cyc) == bound, (idx, cyc, bound)
    ok = [[sum(G[j][q] * C[q][jp] for q in range(bound)) % 3 for jp in range(bound)] for j in range(bound)] == [
        [1 if j == jp else 0 for jp in range(bound)] for j in range(bound)]
    Fm = flat_y(B)
    cols_all = [(x, kp, k) for x in range(d) for kp in range(3) for k in range(3)]
    naive_rows = list(range(bound)) if bound < 9 else rows
    neg1 = rank3(submatrix(Fm, naive_rows, cols), bound)
    neg2 = rank3(submatrix(Fm, rows, cols_all[:bound]), bound)
    return (len(o["rows"]), d, rks, cyc, rows, cols, C, ok, (neg1, neg2))


# ---- 子: d = 3 的回溯轻条目（M49 增补 / M54 / M55）----
D3_LIGHT_TREES = (23, 24, 25, 27, 29, 30, 31, 33, 37, 38, 51, 64, 67, 71, 73, 79, 100, 101)   # 叶子数 ≤ 61、不在 M46 的 18 条
D3_HEAVY_TREES = (32, 35, 36, 39, 40, 41, 43, 44, 45, 49, 50, 55, 58, 60, 65, 69, 70, 88)        # 其余 18 条, 一条一个分册
# 更正 2026-11-29: 第一版把轻条目列成 15 条, 凭印象漏了轨道 31 / 64 / 67（各 13 片叶子）。「轻 / 重」的分界由程序数出:
# d = 3 的 38 条 backtracking 里叶子数 ≤ 61 的 20 条, 其中 28、63 在 M46。
assert len(set(D3_LIGHT_TREES)) == 18 and len(set(D3_HEAVY_TREES)) == 18     and not (set(D3_LIGHT_TREES) & set(D3_HEAVY_TREES)) and not ((set(D3_LIGHT_TREES) | set(D3_HEAVY_TREES)) & {28, 63})     and len(set(D3_LIGHT_TREES) | set(D3_HEAVY_TREES) | {28, 63}) == 38
# M41 的 B₅ = span{E₁₂ + 2E₂₁, E₂₂}（按 Agda 的子句逐项求值读出）; 证书规范基是 span{2E₁₂ + E₂₁, E₂₂}。
# 规范基左乘、右乘 X5 = Y5 = diag(1, 2, 1) 就得到 B₅（同一个平面的两组基, 基向量差一个倍数）
LIB5 = (((0, 0, 0), (0, 0, 1), (0, 2, 0)), ((0, 0, 0), (0, 0, 0), (0, 0, 1)))
X5 = ((1, 0, 0), (0, 2, 0), (0, 0, 1))
Y5 = X5


def mul3(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % 3 for j in range(3)] for i in range(3)]


def tr3(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


def mat3(v9):
    """9 元组（3i + j）→ 3×3 表"""
    return [[v9[3 * r + c] for c in range(3)] for r in range(3)]


def vec9(M):
    return tuple(M[r][c] for r in range(3) for c in range(3))


def read_sl(M, y, z):
    """Agda 的读法: SL M (a, b) (k′, k) = [b = k]·M(k′, a)"""
    (a, b), (kp, k) = y, z
    return M[kp][a] if b == k else 0


def tab_alpha(kind, M):
    """9×9 的数值表, 第一指标是原点（3a + b）, 第二指标是像的基元素。
    kind = "αR": y ↦ R·y; "βT": v ↦ Ê_v·L（Agda 里 M54 的两张表）; "αT" / "βL": 第一版的读法（第三因子按 E_k′k 读, 错的）"""
    T = [[0] * 9 for _ in range(9)]
    for i in range(9):
        a, b = divmod(i, 3)
        for ip in range(9):
            r, c = divmod(ip, 3)
            if kind == "αR":
                T[i][ip] = M[r][a] if c == b else 0
            elif kind == "αT":
                T[i][ip] = M[c][a] if r == b else 0
            elif kind == "βT":
                T[i][ip] = M[a][r] if c == b else 0
            else:
                T[i][ip] = M[b][c] if r == a else 0
    return T


def transport_bad(al, be, C, Bm, sw):
    """逐点等式 SL(B′_k) y z = Σ_i α y i ⊗ Σ_j β z j ⊗ SL(C_k) (…) 的不成立点数（sw: 两个变元交叉）"""
    bad = 0
    for kk in range(2):
        for y in range(9):
            for z in range(9):
                rhs = 0
                for i in range(9):
                    if al[y][i] == 0:
                        continue
                    for j in range(9):
                        if be[z][j]:
                            rhs += al[y][i] * be[z][j] * (read_sl(C[kk], divmod(j, 3), divmod(i, 3)) if sw
                                                           else read_sl(C[kk], divmod(i, 3), divmod(j, 3)))
                bad += rhs % 3 != read_sl(Bm[kk], divmod(y, 3), divmod(z, 3))
    return bad


def d3_tree_transport(orbits, archive, base, F, idx):
    """子: 一条 d = 3 回溯条目。重放树, 按叶子子空间把平面叶子分块（每块取第一片叶子的见证）, 核对搬运的数据:
    eqA（坐标）、eqB（L̂·C_k(ᵀ)·R̂ = B′_k）、修正后公式的逐点等式; 并数出第一版公式不成立的点。
    返回 (界, 叶子数, 内部节点数, 直线叶子数, 平面叶子数, 平面块数, 有转置的块数, 落到轨道 5 的块数,
          eqA 失配, eqB 失配, 修正公式不成立的点, 第一版公式被否的块数, 第一版公式不成立的点, 块表);
    块表按编号排列, 每项 = (目标轨道, 有转置, C 的两个矩阵, B′ 的两个矩阵, L̂, R̂, 第一版公式不成立的点)"""
    o = [q for q in orbits if q["index"] == idx][0]
    rows = list(o["rows"])
    rows9 = rows9_of(F, rows)
    B = nullspace3(rows9, 9)
    assert len(B) == 3
    minimal = F.build_minimal_fq(rows)
    min9 = rows9_of(F, minimal)
    W = [tuple(ip3(b, m) for b in B) for m in min9]
    index_of = {tuple(q["rows"]): q for q in orbits}
    pr = base.decode_proof(archive[idx])
    leaves = []
    nodes = [0]
    pi = [0]

    def dfs(max_idx, path):
        p = pi[0]
        n = len(path)
        if n == pr["sizes"][p]:
            mask = pr["masks"][p]
            pos = [q for q in range(n) if (mask >> q) & 1]
            assert pos and pos[-1] == n - 1
            ext = rows + [minimal[path[q]] for q in pos]
            tgt = index_of[tuple(F.canonical_from_witness_fq(ext, pr["queries"][p], pr["stores"][p]))]
            hs = nullspace3([list(W[path[q]]) for q in pos], 3)
            assert len(hs) in (1, 2) and 3 - len(hs) == rank3([list(W[path[q]]) for q in pos], 3)
            ns9 = nullspace3(rows9_of(F, ext), 9)
            assert len(ns9) == len(hs)
            leaves.append((tuple(path), tuple(pos), hs, ns9, tuple(rows9_of(F, ext)), tgt["index"], tgt["rank_lower_bound"],
                           pr["queries"][p], pr["stores"][p]))
            pi[0] += 1
            return
        nodes[0] += 1
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(len(minimal) - 1, [])
    assert pi[0] == len(pr["sizes"])
    blocks = {}
    blklist = []
    nline = nplane = badA = badB = badNew = nOldBlk = badOld = n5 = 0
    for (path, pos, hs, ns9, ext9, tgt, hb, q_raw, s_raw) in leaves:
        span = [tuple(sum(h[j] * B[j][t] for j in range(3)) % 3 for t in range(9)) for h in hs]
        assert rank3(span, 9) == rank3(span + list(ns9), 9) == len(hs)
        if len(hs) == 1:                                     # 直线叶子: 界 = 3·rk
            nline += 1
            rk = rank3(mat3(span[0]), 3)
            assert 3 * rk == hb, (idx, path, rk, hb)
            continue
        nplane += 1
        key = tuple(tuple(r) for r in rref3(ext9, 9)[0][:rank3(ext9, 9)])
        if key in blocks:
            continue
        q_l, q_t, s_r = q_raw & 0xFFFF, (q_raw >> 16) & 0xFFFF, s_raw
        L = tr3([[F.mdigit(q_l, i, j) for j in range(3)] for i in range(3)])
        R = tr3([[F.mdigit(F.mat_inv_fq(s_r), i, j) for j in range(3)] for i in range(3)])
        Li = tr3([[F.mdigit(F.mat_inv_fq(q_l), i, j) for j in range(3)] for i in range(3)])
        Ri = tr3([[F.mdigit(s_r, i, j) for j in range(3)] for i in range(3)])
        Bp = nullspace3(rows9_of(F, [q for q in orbits if q["index"] == tgt][0]["rows"]), 9)
        assert len(Bp) == 2
        Bm = [mat3(Bp[k]) for k in range(2)]
        C = []
        for kk in range(2):                                  # C_k = L·B′_k·R, 有转置时取转置
            Ck = mul3(mul3(L, Bm[kk]), R)
            C.append(tr3(Ck) if q_t else Ck)
        # eqA: C_k 在 V 的基上的坐标存在且唯一
        for kk in range(2):
            sol = [a for a in itertools.product(range(3), repeat=3)
                   if tuple(sum(a[l] * B[l][t] for l in range(3)) % 3 for t in range(9)) == vec9(C[kk])]
            badA += len(sol) != 1
        # eqB: L̂·C_k(ᵀ)·R̂ = B′_k
        for kk in range(2):
            badB += mul3(mul3(Li, tr3(C[kk]) if q_t else C[kk]), Ri) != Bm[kk]
        # 修正后的公式: α = αR R̂, β = βT L̂（有转置时两个变元交叉）
        badNew += transport_bad(tab_alpha("αR", Ri), tab_alpha("βT", Li), C, Bm, bool(q_t))
        # 第一版公式: βL / αT, 不交叉
        old = transport_bad(*( (tab_alpha("αT", Li), tab_alpha("βL", Ri)) if q_t else (tab_alpha("αR", Ri), tab_alpha("βL", Li))),
                            C, Bm, False)
        nOldBlk += old > 0
        badOld += old
        assert rank3([vec9(c) for c in C] + list(ns9), 9) == 2
        if tgt == 5:                                         # 落到规范基之后再搬一次才得到 M41 的 B₅
            n5 += 1
            for kk in range(2):
                badB += [list(r) for r in mul3(mul3(list(X5), Bm[kk]), list(Y5))] != [list(r) for r in LIB5[kk]]
        blocks[key] = bool(q_t)
        blklist.append((tgt, bool(q_t), tuple(tuple(tuple(r) for r in c) for c in C), tuple(tuple(tuple(r) for r in b) for b in Bm),
                       tuple(tuple(r) for r in Li), tuple(tuple(r) for r in Ri), old))
    return (o["rank_lower_bound"], len(leaves), nodes[0], nline, nplane, len(blocks), sum(blocks.values()), n5,
            badA, badB, badNew, nOldBlk, badOld, tuple(blklist))


# ---- 丑: d = 3 的 degenerate 与 flatten 条目（M56 / M57）----
D3_DEGENERATE = (34, 46, 47, 48, 52, 53, 54, 56, 57, 59, 61, 62, 66, 68, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87,
                 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99)          # 轨道 19、22 已在 M46
D3_FLAT = (18, 21, 26, 42)


def d3_degenerate(orbits, F, idx):
    """丑: 一条 d = 3 的 degenerate 条目（不在 M46 里的 39 条之一）。
    返回 (界, 目标轨道, 目标界, 有转置, 加的约束独立, 搬来的基张成超平面, eqA 失配, eqB 失配)"""
    o = [q for q in orbits if q["index"] == idx][0]
    index_of = {tuple(q["rows"]): q for q in orbits}
    B = nullspace3(rows9_of(F, o["rows"]), 9)
    assert len(B) == 3
    ext = list(o["rows"]) + [o["extra_constraint"]]
    ext9 = rows9_of(F, ext)
    tgt = index_of[tuple(F.canonical_from_witness_fq(ext, o["query_elem"], o["store_elem"]))]
    q_raw, s_raw = o["query_elem"], o["store_elem"]
    q_l, q_t, s_r = q_raw & 0xFFFF, (q_raw >> 16) & 0xFFFF, s_raw
    L = tr3([[F.mdigit(q_l, i, j) for j in range(3)] for i in range(3)])
    R = tr3([[F.mdigit(F.mat_inv_fq(s_r), i, j) for j in range(3)] for i in range(3)])
    Li = tr3([[F.mdigit(F.mat_inv_fq(q_l), i, j) for j in range(3)] for i in range(3)])
    Ri = tr3([[F.mdigit(s_r, i, j) for j in range(3)] for i in range(3)])
    Bm = [mat3(b) for b in nullspace3(rows9_of(F, tgt["rows"]), 9)]
    assert len(Bm) == 2 and 9 - len(tgt["rows"]) == 2
    C = []
    for kk in range(2):
        Ck = mul3(mul3(L, Bm[kk]), R)
        C.append(tr3(Ck) if q_t else Ck)
    ns9 = nullspace3(ext9, 9)
    badA = badB = 0
    for kk in range(2):
        sol = [a for a in itertools.product(range(3), repeat=3)
               if tuple(sum(a[l] * B[l][t] for l in range(3)) % 3 for t in range(9)) == vec9(C[kk])]
        badA += len(sol) != 1
        badB += mul3(mul3(Li, tr3(C[kk]) if q_t else C[kk]), Ri) != Bm[kk]
    return (o["rank_lower_bound"], tgt["index"], tgt["rank_lower_bound"], bool(q_t), rank3(ext9, 9) == 7,
            len(ns9) == 2 and rank3([vec9(c) for c in C] + list(ns9), 9) == 2, badA, badB)


# ---- 寅: d ≥ 6 的依赖盘点（F-T8c 的前置事实; 2026-11-29）----
D6_TOP = 9                                                   # 证书里子空间的最大维度 d = 9（全空间）
D6_TOP_ENTRY = 735                                           # d = 9 的那一条（全空间, 界 17）
D8_ENTRIES = (732, 733, 734)                                  # d = 8 的三条（界 16）: 全空间那条的 9,841 片叶子指向它们


_TARGETS_CACHE = {}                                            # entry_targets_full 的缓存（证书不变, 同一条目重放一次就够）


def entry_targets_full(orbits, archive, base, F, idx):
    """寅: 一条条目的全部目标轨道与树的规模。返回 (目标轨道号 → 块数, 回溯叶子数, 不同叶子子空间数, 内部节点数)。
    backtracking 条目: 重放树; 每片叶子只在 V 的坐标里算它子空间的规范形（d ≤ 9 列的小 RREF）,
    每个不同的叶子子空间只做一次见证规范化（第一版每片叶子都规范化, 6,400 片/秒; 这样快 20 倍以上）;
    degenerate 条目: 加一条约束后的目标轨道, 叶子 0、子空间 1、节点 0。目标的维度严格小于本条的维度。"""
    if idx in _TARGETS_CACHE:
        return _TARGETS_CACHE[idx]
    o = [q for q in orbits if q["index"] == idx][0]
    index_of = {tuple(q["rows"]): q for q in orbits}
    rows = list(o["rows"])
    if o["kind"] == "degenerate":
        t = index_of[tuple(F.canonical_from_witness_fq(rows + [o["extra_constraint"]], o["query_elem"], o["store_elem"]))]
        _TARGETS_CACHE[idx] = ({t["index"]: 1}, 0, 1, 0)
        return _TARGETS_CACHE[idx]
    assert o["kind"] == "backtracking", (idx, o["kind"])
    rows9 = rows9_of(F, rows)
    B = nullspace3(rows9, 9)
    d = len(B)
    minimal = F.build_minimal_fq(rows)
    min9 = rows9_of(F, minimal)
    Wf = [tuple(ip3(b, m) for b in B) for m in min9]                    # 候选限制到 V 上的泛函
    pr = base.decode_proof(archive[idx])
    subs = {}                                                           # 叶子子空间（V 的坐标里的规范形）→ 一个代表（约束行、见证）
    pi = [0]
    nodes = [0]

    def dfs(max_idx, path):
        p = pi[0]
        n = len(path)
        if n == pr["sizes"][p]:
            mask = pr["masks"][p]
            pos = [q for q in range(n) if (mask >> q) & 1]
            rn = [list(Wf[path[q]]) for q in pos]
            key = tuple(tuple(r) for r in rref3(rn, d)[0][:rank3(rn, d)])
            if key not in subs:
                subs[key] = (rows + [minimal[path[q]] for q in pos], pr["queries"][p], pr["stores"][p])
            pi[0] += 1
            return
        nodes[0] += 1
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(len(minimal) - 1, [])
    assert pi[0] == len(pr["sizes"])
    tg = {}
    for (ext, q, s) in subs.values():
        t = index_of[tuple(F.canonical_from_witness_fq(ext, q, s))]["index"]
        tg[t] = tg.get(t, 0) + 1
    _TARGETS_CACHE[idx] = (tg, pi[0], len(subs), nodes[0])
    return _TARGETS_CACHE[idx]


def entry_targets(orbits, archive, base, F, idx):
    """寅: entry_targets_full 的前两项: (目标轨道号 → 块数, 回溯叶子数)"""
    tg, nl, _, _ = entry_targets_full(orbits, archive, base, F, idx)
    return tg, nl


def d6_inventory(orbits, archive, base, F):
    """寅: d ≥ 6 的条目盘点。返回 (按 d 的回溯汇总, degenerate 的 (d, 目标维度, 目标界) 计数, 被挡的条目数, 条目总数, 候选数)。
    「被挡」= 至少有一个目标轨道的维度 ≥ 4（d = 4、5 的条目还没有进内核; d ≤ 3 的都进了）。
    回溯汇总的每项 = (条目数, 叶子, 内部节点, 块, Σ块用到的候选数, 有转置的块, 目标维度 ≥ 4 的块, 被挡的条目数)。"""
    dim = {o["index"]: 9 - len(o["rows"]) for o in orbits}
    kind = {o["index"]: o["kind"] for o in orbits}
    bound = {o["index"]: o["rank_lower_bound"] for o in orbits}
    agg = {}
    dtgt = {}
    blocked = 0
    nent = 0
    ncand = {}
    for o in orbits:
        idx, d = o["index"], dim[o["index"]]
        if d < 6:
            continue
        nent += 1
        tg, nl = entry_targets(orbits, archive, base, F, idx)
        if kind[idx] == "degenerate":
            assert len(tg) == 1
            t = next(iter(tg))
            dtgt[(d, dim[t], kind[t], bound[t])] = dtgt.get((d, dim[t], kind[t], bound[t]), 0) + 1
            blocked += dim[t] >= 4
            continue
        assert len(F.build_minimal_fq(list(o["rows"]))) == (3 ** d - 1) // 2, (idx, "候选数")
        ncand[d] = (3 ** d - 1) // 2
        # 逐块的明细要再走一遍树（entry_targets 只返回目标计数）: 这里只要被挡与否与块数
        a = agg.setdefault(d, [0] * 8)
        a[0] += 1
        a[1] += nl
        a[3] += sum(tg.values())
        a[6] += sum(v for t, v in tg.items() if dim[t] >= 4)
        bad = any(dim[t] >= 4 for t in tg)
        a[7] += bad
        blocked += bad
    return ({d: tuple(a) for d, a in sorted(agg.items())}, tuple(sorted(dtgt.items())), blocked, nent, ncand)


def dependency_closure(orbits, archive, base, F, dmin=6):
    """寅: 要闭合 d ≥ dmin 的全部条目, 传递地需要 d = 4、5 的哪些条目（它们的界还没进内核; d ≤ 3 的都进了）。
    依赖: backtracking 条目 → 它每个不同叶子子空间的目标轨道; degenerate 条目 → 加一条约束后的目标轨道。
    目标的维度严格更小, 依赖无环, 所以从 dmin 出发按维度往下走即可。
    **不在 oracle 的 main 里调用**: 要重放 d = 4、5 的 141 棵回溯树、636 万片叶子, 约 40 秒; 测试 test_d6_dependency_closure 跑它。
    返回 {轨道号: (维度, 技术, 界, 回溯叶子数, 不同叶子子空间数, 内部节点数)}（只含 d ≥ 4 的）。"""
    dim = {o["index"]: 9 - len(o["rows"]) for o in orbits}
    need = {}
    frontier = sorted(o["index"] for o in orbits if dim[o["index"]] >= dmin)
    while frontier:
        nxt = []
        for idx in frontier:
            if idx in need:
                continue
            o = [q for q in orbits if q["index"] == idx][0]
            tg, nl, ns, nn = entry_targets_full(orbits, archive, base, F, idx)
            need[idx] = (dim[idx], o["kind"], o["rank_lower_bound"], nl, ns, nn)
            nxt += [t for t in tg if dim[t] >= 4 and t not in need]
        frontier = nxt
    return {i: v for i, v in need.items() if v[0] >= 4}


def closure_summary(need):
    """寅: 把 dependency_closure 的结果汇总成 {(d, kind): (条目数, 回溯叶子, 不同叶子子空间, 内部节点)}"""
    out = {}
    for (d, kind, _, nl, ns, nn) in need.values():
        a = out.setdefault((d, kind), [0, 0, 0, 0])
        a[0] += 1
        a[1] += nl
        a[2] += ns
        a[3] += nn
    return {k: tuple(v) for k, v in sorted(out.items())}


def main():
    m, b1, b2, b3, b4, neg = check_row_wit()
    print("M39 甲 行无关见证的搜索: 全部 %d 个 A 上, 见证行不独立 %d 个, n ≠ rk(A) %d 个, "
          "嵌入切片后的 3n 行不独立 %d 个, 3n ≠ rank(切片) %d 个; 负对照（见证取在 A 的行上）嵌入后线性相关的矩阵 %d 个"
          % (m, b1, b2, b3, b4, neg))
    assert m == 3 ** 9 and b1 == 0 and b2 == 0 and b3 == 0 and b4 == 0 and neg > 0
    bd, bx, nx, br, inv = check_transpose()
    print("M39 乙 转置: det(Aᵀ) = det(A) 失配 %d 个; xminor(Aᵀ; r,c,p,q) = xminor(A; c,r,q,p) 在 %d 组上失配 %d 个; "
          "rk(Aᵀ) = rk(A) 失配 %d 个; det ≠ 0 的 A 有 %d 个（= |GL(3,3)| = 11232）"
          % (bd, nx, bx, br, inv))
    assert bd == 0 and bx == 0 and nx == 3 ** 9 * 3 ** 4 and br == 0 and inv == 26 * 18 * 24
    orth, rk, ntr, n0, tot = check_traceless()
    print("M38 丙 无迹超平面: 八个生成元里与 I₃ 正交的 %d 个, 生成元的秩 %d（无迹矩阵共 %d 个 = 3⁸）; "
          "Laderman %d 项里迹为零的首因子 N = %d, N + 9 = %d ≤ 23"
          % (orth, rk, ntr, tot, n0, n0 + 9))
    assert orth == 8 and rk == 8 and ntr == 3 ** 8 and tot == 23 and n0 == 12 and n0 + 9 <= 23
    el, bad, ok_eq, rk, orth, nws, notorth, dep_bad, n0, broke, two_eq = check_f27()
    print("M40 丁 F27: %d 个元素里非零且不可逆 %d 个; W 的六个生成元里满足三条方程 %d 个, 秩 %d, 与 I/N/N² 正交的对数 %d / 18; "
          "三条方程定义的集合 %d 个（= 3⁶）, 其中与 F27 不正交 %d 个, 第 2 行因变量公式不成立 %d 个; "
          "Laderman 里落在集合里的首因子 N = %d, N + 11 = %d ≤ 23; 负对照: 去掉 w₀ 的修正项后 ⟨w₀, I⟩ = %d, 少一条方程后集合 %d 个"
          % (el, bad, ok_eq, rk, orth, nws, notorth, dep_bad, n0, n0 + 11, broke, two_eq))
    assert el == 27 and bad == 0 and ok_eq == 6 and rk == 6 and orth == 18
    assert nws == 3 ** 6 and notorth == 0 and dep_bad == 0 and n0 == 1 and n0 + 11 <= 23
    assert broke != 0 and two_eq != 3 ** 6
    dist, sr, low, bad, bad_wrong, fb, ncomb, base, elem_direct, elem_E = check_forced_v5(full=os.environ.get('FORCED_FULL') == '1')
    print("M41 戊 轨道 5 的 forced product: 非零元的秩分布 %s; 沿 y 的 9 个切片的秩 %s; 有效未知量 3⁹ 种取值里 z-展平秩低于 6 的个数 %d; "
          "闭式与直接计算在 30 组随机未知量上失配 %d 处, 负对照（错误模型）失配 %d 处; 框架式枚举 %d 组的最小界 %d（证书 9）; "
          "不加强制切片时的最优展平秩 %d; 初等机制在 V₅ 上直接给出 %d, E 表值 %d"
          % (dist, sr, low, bad, bad_wrong, ncomb, fb, base, elem_direct, elem_E))
    assert dist == [1, 1, 2, 2, 2, 2, 2, 2] and sr == [0, 0, 0, 1, 1, 1, 2, 2, 2]
    assert low == 0 and bad == 0 and bad_wrong > 0 and fb == 9 and ncomb in (27, 3 ** 9)
    assert elem_direct == 4 and elem_E == 6
    d20, sz20, low20, bad20, badneg20, badnoa20, fb20, ncomb20, nlow20, base20, ed20, ee20 = check_forced_v20()
    print("M43 己 轨道 20 的 forced product: 非零元的秩分布 %s; 沿 z 的 9 个切片的秩 %s; 有效未知量 3⁹ 种取值里 y-展平秩低于 9 的个数 %d; "
          "闭式与直接计算在 40 组随机未知量上失配 %d 处, 负对照（E 变号）失配 %d 处, 负对照（去掉 [a = 2]）失配 %d 处; "
          "框架式枚举 %d 组的最小界 %d（证书 12）, 其中最优展平秩低于 9 的组数 %d; "
          "不加强制切片时的最优展平秩 %d; 初等机制在 V₂₀ 上直接给出 %d, E 表值 %d"
          % (d20, sz20, low20, bad20, badneg20, badnoa20, ncomb20, fb20, nlow20, base20, ed20, ee20))
    assert d20 == [1] * 8 + [2] * 18 and sz20 == [0, 0, 0, 1, 1, 1, 3, 3, 3]
    assert low20 == 0 and bad20 == 0 and badneg20 > 0 and badnoa20 > 0 and fb20 == 12
    assert ncomb20 == 3 ** 9 and nlow20 == 0 and base20 == 9 and ed20 == 5 and ee20 == 6
    e20 = check_exact(t20, V20, PIECES20)
    e5 = check_exact(t5, V5, PIECES5)
    print("M44 庚 两片叶子的精确秩: T₂₀ 的显式分解 %d 项, 逐点失配 %d, 抽掉某一项仍能拼出的项数 %d, 秩 1 块张成 V₂₀ 的基矩阵 %s; "
          "T₅ 的显式分解 %d 项, 逐点失配 %d, 抽掉某一项仍能拼出的项数 %d, 秩 1 块张成 V₅ 的基矩阵 %s"
          % (e20[0], e20[1], e20[2], e20[3], e5[0], e5[1], e5[2], e5[3]))
    assert e20 == (12, 0, 0, True) and e5 == (9, 0, 0, True)
    orbits, archive, wbase, wF = load_certificate()
    kinds, dtargets, inherit, depth, full, full_deep, leaves = leaf_shape_stats(orbits, archive, wbase, wF)
    print("M45–M48 辛(1) 证书条目 %s; degenerate 加一条约束后的目标 (技术, 界) %s, 其中目标界 = 本条界的 %d 条; "
          "backtracking 最大深度分布 %s, 叶子 mask 恰为整条路径的 %d 条（其中深度 ≥ 2 的 %d 条）, 叶子总数 %d"
          % (dict(kinds), dict(dtargets), inherit, dict(depth), full, full_deep, leaves))
    assert dict(kinds) == {"flatten": 15, "forced": 2, "degenerate": 380, "backtracking": 339}
    assert dict(dtargets) == {("backtracking", 11): 19, ("backtracking", 12): 85, ("backtracking", 13): 152, ("backtracking", 14): 74,
                             ("backtracking", 15): 4, ("degenerate", 12): 17, ("degenerate", 13): 19, ("forced", 9): 2, ("forced", 12): 8}
    assert sum(v for ((k, _), v) in dtargets) == 380 and sum(v for ((k, _), v) in dtargets if k == "backtracking") == 334 \
        and sum(v for ((k, _), v) in dtargets if k == "degenerate") == 36 and sum(v for ((k, _), v) in dtargets if k == "forced") == 10
    assert inherit == 380 and full == 52 and full_deep == 20 and leaves == 18822872
    assert sum(v for (_, v) in depth) == 339 and dict(depth)[1] == 32
    d19, d22, dneg = check_degenerate_leaves(orbits, wF)
    print("M46 辛(2) degenerate 轨道 19: 约束 %d 条, V 是 %d 维, V₅ 的坐标 %s, V₅ ⊆ V %s, 证书的超平面包含 V₅ %s, 目标轨道 %d（%s, 界 %d）, 本条的界 %d; "
          "轨道 22: V₅ 的坐标 %s, 超平面包含 V₅ %s, 目标轨道 %d, 界 %d; 负对照: V₂₀ 的生成元里不在轨道 19 那个超平面里的 %d 个"
          % (d19[0], d19[1], d19[2], d19[3], d19[4], d19[5], d19[6], d19[7], d19[8], d22[2], d22[4], d22[5], d22[7], dneg))
    assert d19[:4] == (6, 3, [(1, 2, 0), (0, 0, 1)], True) and d22[:4] == (6, 3, [(0, 2, 0), (0, 0, 1)], True)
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
    for idx, want in ((19, (6, 3, (3, 6, 6), 162, 20)), (22, (6, 3, (3, 6, 6), 216, 20)), (28, (6, 3, (3, 9, 6), 324, 23)),
                      (63, (6, 3, (3, 9, 9), 324, 23)), (11, (7, 2, (2, 9, 9), 72, 22))):
        st = restricted_tensor_stats(orbits, wF, idx)
        print("M45–M48 辛(5) 轨道 %d 上的限制张量: (约束行数, 维数, 三个循环展平秩, 非零表值, Laderman 限制后首因子非零) = %s; 展平只到 %d, 内核的界见 Agda 件"
              % (idx, st, max(st[2])))
        assert st == want, (idx, st)
    want_trees = {8: (8, 15, 16), 11: (10, 4, 7), 13: (11, 15, 40), 14: (10, 7, 16), 16: (11, 15, 40), 17: (12, 40, 81)}
    tot_lv = tot_nd = tot_part = tot_n1 = tot_n2 = 0
    for idx in D2_TREES:
        tr = replay_tree_full(orbits, archive, wbase, wF, idx)
        n1, n2 = check_bt_tree_negatives(orbits, archive, wbase, wF, idx)
        partial_examples = [(path, pos) for (path, pos, _, _, _, _, _) in tr[7] if len(pos) != len(path)][:2]
        print("壬 轨道 %d: 界 %d, 约束 %d 条, 候选泛函 %s, 叶子 %d, 内部节点 %d, 部分 mask 的叶子 %d; 叶子 (路径, 证书 mask, 内核 M, h, 3·rk, 目标) 的前两片 %s; "
              "部分 mask 的例子 %s; 负对照: mask 方向读错时候选不同的叶子 %d, 候选错读时直线不同 %d"
              % (idx, tr[0], tr[1], tr[3], tr[4], tr[5], tr[6], tr[7][:2], partial_examples, n1, n2))
        assert (tr[0], tr[4], tr[5]) == want_trees[idx], (idx, tr[0], tr[4], tr[5])
        # 读数: 方向读错只影响「部分 mask」的叶子（全选时倒过来还是同一组格子）; 候选错读时几乎每片叶子的直线都不同（轨道 17 有 1 片碰巧相同）
        assert n1 == tr[6] and n2 >= tr[4] - 1, (idx, n1, n2)
        tot_lv += tr[4]; tot_nd += tr[5]; tot_part += tr[6]; tot_n1 += n1; tot_n2 += n2
    print("壬 合计: 叶子 %d, 内部节点 %d, 部分 mask 的叶子 %d; 负对照合计 %d / %d" % (tot_lv, tot_nd, tot_part, tot_n1, tot_n2))
    assert (tot_lv, tot_nd, tot_part, tot_n1, tot_n2) == (96, 200, 72, 72, 95), (tot_lv, tot_nd, tot_part, tot_n1, tot_n2)
    flat_bad = [0, 0]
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
    d3_want = {23: (10, 13, 4), 24: (10, 13, 1), 25: (10, 13, 4), 27: (10, 17, 2), 29: (10, 13, 1), 30: (10, 13, 4),
               31: (11, 13, 5), 33: (12, 24, 24), 37: (11, 39, 80), 38: (11, 39, 80), 51: (12, 24, 24),
               64: (12, 13, 3), 67: (12, 13, 3), 71: (12, 61, 48), 73: (12, 61, 48), 79: (13, 24, 16), 100: (13, 13, 1), 101: (13, 13, 1)}
    assert sorted(d3_want) == list(D3_LIGHT_TREES)
    d3_tot = [0] * 7
    d3_bad = [0] * 3
    d3_old = [0, 0]
    for idx in D3_LIGHT_TREES:
        r = d3_tree_transport(orbits, archive, wbase, wF, idx)
        print("子 轨道 %d: 界 %d, 叶子 %d（直线 %d、平面 %d）, 内部节点 %d, 平面块 %d（有转置 %d, 落到轨道 5 的 %d）; "
              "搬运数据失配: eqA %d, eqB %d, 修正公式的逐点等式 %d; 第一版公式: 被否的块 %d, 不成立的点 %d"
              % ((idx,) + r[:2] + r[3:5] + (r[2],) + r[5:13]))
        assert (r[0], r[1], r[2]) == d3_want[idx] and r[3] + r[4] == r[1], (idx, r)
        assert r[5] == 13, (idx, r)
        d3_tot = [a + b for a, b in zip(d3_tot, (r[1], r[2], r[3], r[4], r[5], r[6], r[7]))]
        d3_bad = [a + b for a, b in zip(d3_bad, r[8:11])]
        d3_old = [a + b for a, b in zip(d3_old, r[11:13])]
    print("子 合计: 叶子 %d, 内部节点 %d, 直线 %d, 平面 %d, 平面块 %d（有转置 %d, 落到轨道 5 的 %d）; "
          "搬运数据失配合计 (eqA, eqB, 修正公式的逐点等式) = %s; 第一版公式被否的块 %d, 不成立的点 %d"
          % tuple(d3_tot + [tuple(d3_bad)] + d3_old))
    assert d3_tot == [419, 349, 0, 419, 234, 5, 8] and d3_bad == [0, 0, 0], (d3_tot, d3_bad)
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
    print("子 续 重条目: 18 条合计 叶子 %d, 内部节点 %d, 直线 %d, 平面 %d, 平面块 %d（有转置 %d, 落到轨道 5 的 %d）; "
          "搬运数据失配合计 (eqA, eqB, 修正公式的逐点等式) = %s; 第一版公式被否的块 %d, 不成立的点 %d"
          % tuple(d3h_tot + [tuple(d3h_bad)] + d3h_old))
    assert d3h_tot == [17623, 20837, 3262, 14361, 234, 10, 3] and d3h_bad == [0, 0, 0], (d3h_tot, d3h_bad)
    assert d3h_old == [188, 6434], d3h_old
    d3d_tot = [0, 0]
    d3d_tgt = {}
    for idx in D3_DEGENERATE:
        r = d3_degenerate(orbits, wF, idx)
        assert r[0] == r[2] and r[4] and r[5] and r[6] == 0 and r[7] == 0, (idx, r)
        d3d_tot[0] += 1
        d3d_tot[1] += r[3]
        d3d_tgt[(r[1], r[2])] = d3d_tgt.get((r[1], r[2]), 0) + 1
    print("丑 degenerate: d = 3 的 39 条（另 2 条已在 M46）: 界继承目标 %d 条, 有转置 %d 条; 目标 (轨道, 界) 计数 %s; "
          "eqA / eqB 失配合计 0" % (d3d_tot[0], d3d_tot[1], sorted(d3d_tgt.items())))
    assert d3d_tot == [39, 0] and sorted(d3d_tgt.items()) == [((13, 11), 6), ((16, 11), 13), ((17, 12), 20)], (d3d_tot, d3d_tgt)
    want_cyc = {18: (3, 9, 3), 21: (3, 9, 6), 26: (3, 9, 6), 42: (3, 9, 9)}
    for idx in D3_FLAT:
        fe = check_flat_entry(orbits, wF, idx)
        print("丑 flatten: 轨道 %d（3 维, 界 %d）: 约束 %d 条, 基矩阵的秩 %s, 三个循环展平秩 %s; 行 %s, 列 %s, G·C = I %s"
              % (idx, fe[3][1], fe[0], fe[2], fe[3], fe[4], fe[5], fe[7]))
        assert fe[1] == 3 and fe[2] == [1, 1, 1] and fe[3] == want_cyc[idx] and fe[7], (idx, fe[:4], fe[7])
        assert fe[4] == list(range(9)) and len(fe[5]) == 9
    d6_agg, d6_dtgt, d6_blocked, d6_nent, d6_ncand = d6_inventory(orbits, archive, wbase, wF)
    for d, a in d6_agg.items():
        print("寅 d = %d 的 backtracking: 条目 %d, 叶子 %d, 块 %d, 目标维度 ≥ 4 的块 %d, 被挡的条目 %d（候选 %d = (3^d − 1) / 2）"
              % ((d,) + (a[0], a[1], a[3], a[6], a[7]) + (d6_ncand[d],)))
    print("寅 d ≥ 6 的 degenerate: (d, 目标维度, 目标技术, 目标界) 计数 %s" % (d6_dtgt,))
    print("寅 d ≥ 6 共 %d 条, 目标全部落在 d = 4、5（还没进内核）而被挡的 %d 条: **F-T8c 不能在 d = 4、5 之前做**" % (d6_nent, d6_blocked))
    assert d6_nent == 102 and d6_blocked == 102, (d6_nent, d6_blocked)
    assert d6_ncand == {6: 364, 7: 1093, 8: 3280, 9: 9841}
    assert {d: (a[0], a[1], a[3], a[6], a[7]) for d, a in d6_agg.items()} == {
        6: (10, 66281, 3720, 3648, 10), 7: (10, 10930, 10930, 10930, 10), 8: (3, 9840, 9840, 9840, 3), 9: (1, 9841, 9841, 9841, 1)}, d6_agg
    assert d6_dtgt == (((6, 5, "backtracking", 14), 74), ((7, 6, "backtracking", 15), 4)), d6_dtgt
    print("Matrix3 subspace oracle: ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
