#!/usr/bin/env python3
"""双射与计数的核对（只读、零外部依赖）——定义与整条链复用 surj_precheck.py。

只取 surj_precheck.py 的定义部分（到 S1 之前），不重跑 S1–S5。矩阵写成 9 元组，按行读。

对应 Logic.PlaneBij27 的三件事在定义层面的展开：
  B1 良定义（image-good）：表里的代表元 R 使 span{I , R} 全可逆（144 个全查）；
     归一化可逆的 Y 左乘保持全可逆（GoodPair (Y·I) (Y·R)）——5,616 个 Y 只配了 4 个 R，是抽查不是全查
  B2 分离（像两两不同）。K = Y·P_k = Y′·P_{k′}（P_k = span{I , R_k}）按定义展开成两步：
     (i)  同一个 k：Y、Y′ 都是 K 里归一化的可逆元，所以 Y′ = Y·q、q 是 P_k 里归一化的元；要 Y′⁻¹·K = P_k
          就要 q⁻¹·P_k = P_k。核：144 个 R × P_k 里除 I 外 3 个归一化元 q，q⁻¹ 都不在 P_k 里 ⇒ 每个平面至多一个原像
     (ii) 不同的 k：P_{k′} = Z·P_k ⇒ Z = Z·I ∈ P_{k′} 且 Z·R_k ∈ P_{k′}。核：144 × 143 对 (R , R′)、
          8 个非零的 Z = a·I + b·R′，Z·R 都不在 P_{k′} 里
     两步都是全查（Python 的 reps 是排序后的顺序，不是内核 repOf 的顺序；这里只用集合，不用序号）
  B3 计数：sumConst 按定义递归；copies 的读数取 S4 那条路线（len(reps)）、nrmCount 取 S3 那个判据的个数；
     与 Logic.OrbitCount27.badPlanes 的算术式数值相同（11232 × 3456 = 48 × 808704）
  B4 检查件实例：A、A′（同一平面，生成元整体乘 2）走整条链给出同一组规范坐标；
     像 image (k , Y) = span{Y·I , Y·R_k} 与原平面相同

盖住（每个全可逆平面都是某个像）的抽查在 surj_precheck.py 的 S5，定理在内核（PlaneSurj27.orbit-surj）。
"""
import os
import sys
import time

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))

src = open(os.path.join(HERE, "surj_precheck.py"), encoding="utf-8").read()
MARK = "# ---------- S1"
assert src.count(MARK) == 1, "surj_precheck.py 的结构变了，先核对定义部分再截取"
ns = {"__name__": "surj_precheck_defs"}
exec(compile(src[:src.index(MARK)], "surj_precheck_defs", "exec"), ns)

add, smul, mul, inv = ns["add"], ns["smul"], ns["mul"], ns["inv"]
lin2, plane, det, good_pair = ns["lin2"], ns["plane"], ns["det"], ns["good_pair"]
no_root, span_par, rep_param = ns["no_root"], ns["span_par"], ns["rep_param"]
nrm = ns["nrm"]
MAT, I9 = ns["MAT"], ns["I9"]

# ---------- 公共数据 ----------
IRR = [m for m in MAT if no_root(m)]
NRM = [m for m in MAT if det(m) != 0 and nrm(m)]
reps = sorted({span_par(n, mul(n, n), rep_param(n, mul(n, n))) for n in IRR})
assert len(IRR) == 3456 and len(NRM) == 5616 and len(reps) == 144, (len(IRR), len(NRM), len(reps))

# ---------- B1：良定义 ----------
for r in reps:
    assert good_pair(I9, r), r
for r in (reps[0], reps[1], reps[72], reps[143]):
    for y in NRM:
        assert good_pair(mul(y, I9), mul(y, r)), (y, r)
print(f"B1 OK：144 个代表元 R 都使 span{{I , R}} 全可逆；5,616 个归一化可逆的 Y 配 4 个 R，"
      f"GoodPair (Y·I) (Y·R) 都成立（{4 * len(NRM)} 组；4 个 R 是抽查）")

# ---------- B2：分离 ----------
c1 = 0
for r in reps:
    p = plane(I9, r)
    nq = [z for z in p if z != ns["Z9"] and nrm(z)]
    assert len(nq) == 4 and I9 in nq, (r, nq)       # 8 个非零元分成 4 个纯量陪集，每个陪集恰一个归一化
    for q in nq:
        if q == I9:
            continue
        assert mul(q, inv(q)) == I9
        assert inv(q) not in p, (r, q)              # q⁻¹·P_k ≠ P_k
        c1 += 1
assert c1 == 144 * 3
c2 = 0
for r in reps:
    for rp in reps:
        if rp == r:
            continue
        pp = plane(I9, rp)
        for a in range(3):
            for b in range(3):
                if (a, b) == (0, 0):
                    continue
                z = lin2(a, b, I9, rp)
                assert det(z) != 0
                assert mul(z, r) not in pp, (r, rp, a, b)
                c2 += 1
assert c2 == 144 * 143 * 8
print(f"B2 OK：同一个 k 里，除 I 外 {c1} 个归一化元的逆都不在 P_k 里（每个平面至多一个原像）；"
      f"不同的 k 之间，{c2} 组 (R , R′ , a , b) 的 Z·R 都不在 P_{{k′}} 里（两份的像不相交）")

# ---------- B3：计数 ----------


def sum_const(n, c):
    """PlaneBij27.sumConst。"""
    if n == 0:
        return 0
    return c + sum_const(n - 1, c)


copies = len(reps)
nrm_count = len(NRM)
total = sum_const(copies, nrm_count)
assert total == copies * nrm_count == 808704, total
assert 11232 * 3456 == 48 * 808704
assert sum_const(144, 2) == 288                     # 负控制 NegBijSumConst 把它写成 289
print(f"B3 OK：sumConst {copies} {nrm_count} = {total} = {copies} × {nrm_count}；"
      f"OrbitCount27.badPlanes 的算术式 11232 × 3456 / 48 = {11232 * 3456 // 48}（数值相同）")

# ---------- B4：检查件实例 ----------
chain_src = src[src.index("def chain(u, v):"):src.index("for k0, R in enumerate(reps):")]
ns["reps"] = reps                                     # chain 里的断言 R ∈ reps
exec(compile(chain_src, "surj_precheck_chain", "exec"), ns)
chain = ns["chain"]

R0 = (0, 0, 1, 0, 1, 1, 1, 1, 0)                    # 内核里 repOf fzero 的 9 个坐标（CheckState27 §26 起用过）
assert R0 in reps and span_par(R0, mul(R0, R0), rep_param(R0, mul(R0, R0))) == R0
y0 = (2, 0, 0, 0, 1, 0, 0, 0, 1)                    # CheckState27 §27 的 surj-Y₀
u, v = y0, mul(y0, R0)
RA, sA, zA, wA, yA = chain(u, v)
u2, v2 = smul(2, u), smul(2, v)
RB, sB, zB, wB, yB = chain(u2, v2)
assert plane(u2, v2) == plane(u, v)
assert (RA, sA, yA) == (RB, sB, yB) == (R0, sA, yA)
assert nrm(yA) and det(yA) != 0
assert plane(yA, mul(yA, R0)) == plane(u, v)
print("实例 A（U = Y₀ = (2 , 0 , 0 , 0 , 1 , 0 , 0 , 0 , 1)，V = Y₀·R₀）：")
print("   V =", v, " 参数 =", sA, " Z =", zA, " f =", ns["first_nonzero"](list(wA)), " Y =", yA)
print("实例 A′（生成元整体乘 2）：U′ =", u2, " V′ =", v2)
print("   参数 =", sB, " Z =", zB, " Y =", yB, "——规范坐标 (k , Y) 与实例 A 相同；k = 0（内核 repOf fzero = R₀）")
assert yA[0] == 1 and yA[4] == 2
print(f"ALL_OK  用时 {time.time() - T0:.1f} 秒")
