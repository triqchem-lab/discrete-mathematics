#!/usr/bin/env python3
"""d 通用的「不存树」条目生成器（校准计划 §1; 步骤 2）。

输入: Wang 框架的 F₃ 证书（engineering/wang_f3ext/certs/matrix_q03_n333_v1.{pb.txt,btp}）里的一条 backtracking 条目,
      以及库里的目标基 B<n> / 定理 V<n>-bound（agdaparse.scan_library 解析 LinearAlgebra 目录）。
输出: Entry<K>Data.agda（数据与对账 R1–R7）+ CheckEntry<K>.agda（树、定理、stats 对账 R8）。

数学（与轨道 35 的校准件相同, 推广到任意 d）
  · 条目 = 约束行 R（9−d 条）的零空间 V, 基 B（d 个 3×3 张量）; 候选 ω = V* 的 (3^d − 1)/2 个射影方向（V 的坐标）。
  · 型 = 证书叶子拾起的候选方向张成的子空间 U（秩 rk）; 叶子的泛函 A 是 U 的零化子的基（e = d − rk 行）;
    Sel = 落在 U 里的候选（= 被 A 零化的候选）; 界 hb。闭叶规则: 路径上候选落在 Sel 里的格数 m 满足 m + hb ≥ L。
  · 目标的维数 td = d − rk = e:  td = 1 → 库里的 line-bound≡（内核自己算矩阵的秩, 界 3·秩）;
    td = 2 / 3 → 与 M55 的平面块同构: 证书见证 (q_l, q_t, s_r) 给 L、R 与逆 L̂、R̂, C_k = L·B<目标>_k·R, A 是 C 在 B 的坐标,
    两条闭项矩阵等式 eqA / eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V<目标>-bound。td = 3 是新的一类（e = 3）。

内核里对账的东西（每条都是「表 ≡ 定义式在全部输入上的取值」, 由 refl 子句让内核归约核对）
  R1 rows-orth   每条约束行与每个基张量的缩合 ≡ T₀
  R2 basis-full  mm M Minv ≡ δc, M = [R; B] 的 9×9 堆叠矩阵 ⟹ R 的秩是 9−d、B 线性无关、B ⊂ null(R) ⟹ B 张成 null(R)
  R3 cov         每个非零向量都是某条候选的倍数（3^d 条子句）
  R4 eqA / eqB   每个块的坐标与逆（对着库里的 B<目标>）
  R5+R6 sel-ok   Sel 恰等于被 A 零化的候选（tabEq: 每个型一条闭项, 内核把全部 N 格求值）
  R7 hyp         库定理的界原样带进来
  R8 stats       内核自己求出的树的节点 / 叶 / 最深 = expected_readings.py 里登记的值
诚实边界: 「R 就是证书里这条轨道的约束行」是外部事实, 由 Python 独立核对器 wang_cert_check 对证书核对, 内核管不到。

Python 侧先做的检查（不是自证, 只是不让显然错的东西进内核; 最终裁决在内核）:
  覆盖表、R·B = 0、[R; B] 可逆、每个型的见证数值义务（库基维数、同子空间、eqB、坐标唯一、A 满秩、Sel、U⊥、库定理的界与维数、
  该型所有叶子界足、直线界 = 3·秩）、模拟读数 = 登记的期望读数 = 独立审计脚本 audit_types_d4 的读数。

用法: python3 -I gen_entry_notree.py [--orbit K …] [--check]
  不给 --orbit 时生成 35、151、286 三条。--check 只核对已生成的文件与重新生成的结果逐字节相同。
"""
from __future__ import annotations

import hashlib
import itertools
import json
import os
import sys
import time
from collections import Counter

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
O35 = os.path.join(ROOT, "engineering/kernel_checks/probe-no-tree-orbit35")
sys.path.insert(0, HERE)
sys.path.insert(0, O35)
import agdaparse as ap            # noqa: E402
import audit_types_d4 as audit    # noqa: E402  证书装载 + 独立的分类审计（对表用）
import expected_readings as exp   # noqa: E402  跑前登记的期望读数

lin3, F, base = audit.lin3, audit.F, audit.base
BY, INDEX_OF, ARCHIVE = audit.BY, audit.INDEX_OF, audit.ARCHIVE
LIB_B, LIB_THM = ap.scan_library(os.path.join(ROOT, "src/Sovereign/Algebra/LinearAlgebra"))
assert len(LIB_B) == 101 and sorted(LIB_B) == sorted(LIB_THM), ap.scan_library_report(LIB_B, LIB_THM)
LIBMOD = "Sovereign.Algebra.LinearAlgebra."
FORCED_BRIDGE = {5: (LIBMOD + "TensorRankLeaves3TreeGF3", ["Bc₅", "X₅", "Y₅", "eqBc₅"])}   # 5 号的库基与证书规范基不同（M55）
NOT_HANDLED = {20}                                                               # forced, 定理在 T₂₀ 上, 本轮的条目不经过它
DEFAULT_ORBITS = (35, 151, 286)

INV3 = (0, 1, 2)


# ---------------------------------------------------------------- GF(3) 小件
def ip(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % 3 for j in range(3)] for i in range(3)]


def tr(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


def mv(M):
    return tuple(M[i][j] for i in range(3) for j in range(3))


def md(m):
    return [[F.mdigit(m, i, j) for j in range(3)] for i in range(3)]


def muln(X, Y, n):
    return [[sum(X[i][k] * Y[k][j] for k in range(n)) % 3 for j in range(n)] for i in range(n)]


def inv_gf3(M, n):
    """n×n 矩阵在 GF(3) 上的逆（Gauss–Jordan）; 奇异则断言失败"""
    A = [list(M[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    row = 0
    for col in range(n):
        piv = next((r for r in range(row, n) if A[r][col] % 3), None)
        assert piv is not None, ("奇异矩阵", M)
        A[row], A[piv] = A[piv], A[row]
        f = INV3[A[row][col]]
        A[row] = [(x * f) % 3 for x in A[row]]
        for r in range(n):
            if r != row and A[r][col]:
                g = A[r][col]
                A[r] = [(x - g * y) % 3 for x, y in zip(A[r], A[row])]
        row += 1
    return [r[n:] for r in A]


def trit(v):
    return ("T₀", "T₁", "T₂")[v]


def mat_lit(digits):
    """9 元组（行主序）→ δc 多项式写法（与 gen_m55 相同）"""
    terms = []
    for r in range(3):
        for c in range(3):
            v = digits[3 * r + c]
            if v:
                terms.append("(%s ⊗ ((δc i %s) ⊗ (δc j %s)))" % (trit(v), ap.fin(r), ap.fin(c)))
    assert terms, digits
    out = terms[0]
    for t in terms[1:]:
        out = "(%s ⊕ %s)" % (out, t)
    return out


def lam(name, vals):
    """一行的模式 λ。短的一行写完, 长的（≥ 12 项）一项一行。"""
    alts = ["%s → %s" % (ap.fin(k), trit(v) if not isinstance(v, bool) else ("true" if v else "false")) for k, v in enumerate(vals)]
    if len(alts) < 12:
        return "%s = λ { %s }" % (name, " ; ".join(alts))
    return "%s = λ\n  { %s\n  }" % (name, "\n  ; ".join(alts))


nm_ = ap.sub                                                                    # noqa: E731  下标数字


# ---------------------------------------------------------------- 条目分析
def analyze(idx):
    o = BY[idx]
    assert o["kind"] == "backtracking", (idx, o["kind"])
    rows, rows9 = list(o["r"]), [tuple(F.digit(v, k) for k in range(9)) for v in o["r"]]
    B = lin3.nullspace(rows9, 9)
    d = len(B)
    L = o["rank_lower_bound"]
    minimal = F.build_minimal_fq(rows)
    N = len(minimal)
    assert N == (3 ** d - 1) // 2 and L >= 2, (idx, d, L, N)
    M9 = [tuple(F.digit(v, k) for k in range(9)) for v in minimal]
    W = [tuple(ip(b, m) for b in B) for m in M9]
    assert all(any(w) for w in W) and len({lin3.canonical(w) for w in W}) == N
    # 覆盖表
    cov = {}
    for a in itertools.product(range(3), repeat=d):
        if not any(a):
            continue
        hit = [i for i, w in enumerate(W) if lin3.canonical(w) == lin3.canonical(a)]
        assert len(hit) == 1, (idx, a, hit)
        fz = next(k for k in range(d) if a[k])
        mu = a[fz] * INV3[W[hit[0]][fz]] % 3
        assert tuple(mu * W[hit[0]][k] % 3 for k in range(d)) == a
        cov[a] = (hit[0], mu)
    # R1 / R2
    assert all(ip(r, b) == 0 for r in rows9 for b in B)
    stack = [list(r) for r in rows9] + [list(b) for b in B]
    assert len(stack) == 9
    minv = inv_gf3(stack, 9)
    eye = [[1 if i == j else 0 for j in range(9)] for i in range(9)]
    assert muln(stack, minv, 9) == eye and muln(minv, stack, 9) == eye
    # 证书叶子
    pr = base.decode_proof(ARCHIVE[idx])
    sizes, masks = pr["sizes"], pr["masks"]
    leaves, st = [], {"pi": 0}

    def dfs(mx, path):
        p = st["pi"]
        if len(path) == sizes[p]:
            pos = [q for q in range(len(path)) if (masks[p] >> q) & 1]
            q_raw, s_raw = pr["queries"][p], pr["stores"][p]
            tg = INDEX_OF[tuple(F.canonical_from_witness_fq(rows + [minimal[path[q]] for q in pos], q_raw, s_raw))]
            leaves.append(dict(tgt=tg["index"], kind=tg["kind"], hb=tg["rank_lower_bound"], q_raw=q_raw, s_raw=s_raw,
                               npos=len(pos), picked=tuple(sorted(path[q] for q in pos))))
            st["pi"] += 1
            return
        for i in range(mx + 1):
            dfs(i, path + [i])
    dfs(N - 1, [])
    assert st["pi"] == len(sizes) == len(leaves)
    # 按型归并（U 的 RREF 行空间是身份）, 次序 = 首次出现的次序
    order, by_key = [], {}
    for lf in leaves:
        rn = [W[i] for i in lf["picked"]]
        rk = lin3.rank(rn, d)
        key = tuple(tuple(r) for r in lin3.rref(rn, d)[0][:rk])
        if key not in by_key:
            by_key[key] = dict(U=[list(r) for r in key], rk=rk, lv=[])
            order.append(by_key[key])
        by_key[key]["lv"].append(lf)
    types = []
    for ty in order:
        U, rk = ty["U"], ty["rk"]
        e = d - rk
        assert e >= 1, (idx, "rk = d 的型（e = 0）本轮不支持", rk)
        ns = lin3.nullspace(U, d)
        assert len(ns) == e
        selU = tuple(i for i, w in enumerate(W) if lin3.rank(U + [list(w)], d) == rk)
        got = None
        for lf in ty["lv"]:
            tgt, hb = lf["tgt"], lf["hb"]
            q_l, q_t, s_r = lf["q_raw"] & 0xFFFF, (lf["q_raw"] >> 16) & 0xFFFF, lf["s_raw"]
            blk = None
            if e == 1:
                a = ns[0]
                fz = next(k for k, x in enumerate(a) if x)
                a = tuple((x * INV3[a[fz]]) % 3 for x in a)
                Mx = [[sum(a[k] * B[k][3 * r + c] for k in range(d)) % 3 for c in range(3)] for r in range(3)]
                if 3 * lin3.rank(Mx, 3) != hb:
                    continue
                A = [a]
            else:
                assert tgt not in NOT_HANDLED, (idx, "目标", tgt, NOT_HANDLED)
                if tgt not in LIB_B or len(LIB_B[tgt]) != e or len(Bp) != e:
                    continue
                # 搬运落点的基: 5 号用证书规范基 Bc₅（库基 B₅ 与它逐项不同, 之后经 X₅、Y₅ 再搬一次）; 其余用库基
                Bm = Bp if tgt in FORCED_BRIDGE else LIB_B[tgt]
                if not (lin3.rank([mv(m) for m in Bm] + Bp, 9) == e and all(ip(r, mv(m)) == 0 for r in t_rows9 for m in Bm)):
                    continue
                Lf, Rf = tr(md(q_l)), tr(md(F.mat_inv_fq(s_r)))
                Li, Ri = tr(md(F.mat_inv_fq(q_l))), tr(md(s_r))
                C, A = [], []
                for kk in range(e):
                    Ck = mul(mul(Lf, Bm[kk]), Rf)
                    if q_t:
                        Ck = tr(Ck)
                    Cc = tr(Ck) if q_t else Ck
                    if mul(mul(Li, Cc), Ri) != Bm[kk]:
                        break
                    hit = [a for a in itertools.product(range(3), repeat=d)
                           if tuple(sum(a[l] * B[l][t] for l in range(d)) % 3 for t in range(9)) == mv(Ck)]
                    if len(hit) != 1:
                        break
                    C.append(Ck)
                    A.append(hit[0])
                if len(A) != e or lin3.rank([tuple(a) for a in A], d) != e:
                    continue
                blk = dict(Lf=Lf, Rf=Rf, Li=Li, Ri=Ri, C=C, q_t=bool(q_t), q_l=q_l, qt=q_t, s_r=s_r, Bm=Bm)
            selA = tuple(i for i, w in enumerate(W) if all(ip(a, w) == 0 for a in A))
            th = LIB_THM.get(tgt)
            if selA != selU or lin3.rank([tuple(a) for a in A] + [tuple(x) for x in ns], d) != e:
                continue
            if e > 1 and (th is None or th["bound"] != hb or th["dim"] != e or th["idx"] != tgt):
                continue
            if any(x["npos"] + hb < L for x in ty["lv"]):
                continue
            got = dict(idx=len(types), rk=rk, e=e, U=U, A=[tuple(a) for a in A], sel=selU, hb=hb, need=L - hb,
                       tgt=tgt, kind=lf["kind"], nleaves=len(ty["lv"]), blk=blk)
            break
        assert got is not None, (idx, "型没有可用的见证", rk, U)
        types.append(got)
    # 模拟（与 audit_types_d4 同一算法）: 命中即闭叶, 否则展开全部不增下标的孩子
    sim = simulate(types, N, L)
    return dict(idx=idx, d=d, L=L, N=N, rows9=rows9, B=B, W=W, cov=cov, minv=minv, types=types,
                leaves=len(leaves), sim=sim, cert_leaves=len(leaves))


def simulate(types, N, L):
    types_with = [[k for k, ty in enumerate(types) if i in ty["sel"]] for i in range(N)]
    cnt = [0] * len(types)
    qual = [sum(1 for ty in types if ty["need"] <= 0)]          # 当前已命中的型数（列表: 闭包里可改）
    sim = dict(nodes=0, leaves=0, maxdepth=0, scan=0, scan_depth=0)

    def walk(mx, path):
        n = len(path)
        if qual[0] > 0:
            for k, ty in enumerate(types):
                if sum(1 for i in path if i in ty["sel"]) >= ty["need"]:
                    sim["scan"] += k + 1
                    sim["scan_depth"] += (k + 1) * n
                    break
            sim["leaves"] += 1
            sim["maxdepth"] = max(sim["maxdepth"], n)
            return
        sim["nodes"] += 1
        sim["scan"] += len(types)
        sim["scan_depth"] += len(types) * n
        for i in range(mx + 1):
            ups = types_with[i]
            for t in ups:
                cnt[t] += 1
                if cnt[t] == types[t]["need"]:
                    qual[0] += 1
            path.append(i)
            walk(i, path)
            path.pop()
            for t in ups:
                if cnt[t] == types[t]["need"]:
                    qual[0] -= 1
                cnt[t] -= 1
    walk(N - 1, [])
    return sim


def cross_check(E):
    """与独立的审计脚本、与登记的期望读数对表（三者必须逐项相同, 否则拒绝发射）"""
    idx = E["idx"]
    a = audit.analyze(idx)
    got = (len(E["types"]), E["sim"]["nodes"], E["sim"]["leaves"], E["sim"]["maxdepth"], E["sim"]["scan"], E["sim"]["scan_depth"])
    ref = (a["types"], a["sim_nodes"], a["sim_leaves"], a["maxdepth"], a["scan"], a["scan_depth"])
    assert got == ref, ("与 audit_types_d4 的读数不一致", got, ref)
    x = exp.EXPECTED[idx]
    assert (E["d"], E["L"], E["N"], len(E["types"])) == (x["d"], x["L"], x["N"], x["K"]), (idx, "d / L / N / K 与登记不符")
    want = (x["K"], x["nodes"], x["leaves"], x["depth"], x["scan"], x["scan_depth"])
    assert got == want, (idx, "模拟读数 ≠ 登记的期望读数", got, want)


# ---------------------------------------------------------------- 发射
def emit_data(E, mod=None):
    """数据模块的文本。mod 默认是 Entry<K>Data（负控制件放 neg/ 下, 用别的模块名）"""
    idx, d, L, N = E["idx"], E["d"], E["L"], E["N"]
    mod = mod or "Entry%dData" % idx
    n = nm_(idx)
    K = len(E["types"])
    tgts = sorted({ty["tgt"] for ty in E["types"] if ty["e"] > 1})
    tgts_all = sorted({ty["tgt"] for ty in E["types"]})
    nline = sum(1 for ty in E["types"] if ty["e"] == 1)
    nT = sum(1 for ty in E["types"] if ty["blk"] and ty["blk"]["q_t"])
    hbdist = Counter((ty["e"], ty["hb"]) for ty in E["types"])
    O = []
    a = O.append
    a("{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}")
    a("")
    a("-- | %s — 轨道 %d（d = %d, 界 %d）的「不存树」条目数据（库外检查件, 2026-12-17; 由 gen_entry_notree.py 发射）。" % (mod, idx, d, L))
    a("-- 校准计划 .zcode/plans/plan-calib-151-286.md 的步骤 2; 构造器是 NoTreeBuild.Build, 检查件是 CheckEntry%d。" % idx)
    E["_mod"] = mod
    a("--")
    a("-- 数学背景")
    a("--   证书里的一条 backtracking 条目: 约束行 R（%d 条）的零空间 V（d = %d）, 基 B, 候选 ω = V* 的 %d 个射影方向（V 的坐标）。" % (9 - d, d, N))
    a("--   型 = 证书叶子拾起的候选方向张成的子空间 U; 叶子的泛函 A 是 U 的零化子的基; Sel = 落在 U 里的候选; 界 hb。")
    a("--   这一条: 证书叶 %d 片, 压成 %d 个型（e = 1 的 %d 个; 界的分布 (e, hb) → 型数 %s）; 目标轨道 %s; 有转置的块 %d 个。" % (
        E["leaves"], K, nline, dict(sorted(hbdist.items())), tgts_all, nT))
    a("--   内核树应由构造器复原成 %d 个节点 / %d 片叶子 / 最深 %d（Python 模拟, 登记在 expected_readings.py; CheckEntry%d 对账）。" % (
        E["sim"]["nodes"], E["sim"]["leaves"], E["sim"]["maxdepth"], idx))
    a("--")
    a("-- 内核里对账的（R1–R7; 每条都是「表 ≡ 定义式在全部输入上的取值」, 由 refl 子句让内核归约核对）")
    a("--   R1 rows-orth    每条约束行与每个基张量的缩合 ≡ T₀")
    a("--   R2 basis-full   mm M Minv ≡ δc, M = [R; B] 的 9×9 堆叠矩阵 ⟹ B 张成 R 的零空间")
    a("--   R3 cov          每个非零向量都是某条候选的倍数")
    a("--   R4 eqA / eqB    每个块的坐标与逆, 对着库里的 B<目标>")
    a("--   R5+R6 sel-ok    Sel 恰等于被 A 零化的候选（多一个、少一个都拒）")
    a("--   R7 hyp          库定理 V<目标>-bound 的界原样带进来")
    a("--")
    a("-- 诚实边界")
    a("--   · 「R 就是证书里这条轨道的约束行」是外部事实, 由 Python 独立核对器对证书核对, 内核管不到。")
    a("--   · 只是 d = %d 的一条条目, 在库外; 不改进全空间的内核下界（仍是 11, M37）。" % d)
    a("--   · 这是生成的数据, 不打算手读; 要读的话从 CheckEntry%d 的定理往上走。" % idx)
    a("--")
    a("-- 0 postulate / 0 REWRITE 规则 / 0 洞")
    a("module %s where" % mod)
    a("")
    a("open import Data.Nat using (ℕ; zero; suc; _≤_)")
    a("open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)")
    a("open import Data.Bool.Base using (Bool; true; false)")
    a("open import Data.Product using (Σ; _,_)")
    a("open import Data.Empty using (⊥; ⊥-elim)")
    a("open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans)")
    a("open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)")
    a("open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)")
    a("open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)")
    a("open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3")
    for t in tgts:
        th = LIB_THM[t]
        a("open import %s%s using (B%s; %s)" % (LIBMOD, th["file"][:-5], nm_(t), th["name"]))
        if t in FORCED_BRIDGE:
            mod, names = FORCED_BRIDGE[t]
            a("open import %s using (%s)" % (mod, "; ".join(names)))
    a("open import MatN using (mmN)")
    a("open import NoTreeBuild using (orth?; tabEq)")
    a("")
    a("--------------------------------------------------------------------------------")
    a("-- §1 条目: 约束行、基、候选、覆盖; R1 / R2 / R3")
    a("--------------------------------------------------------------------------------")
    a("")
    a("-- 约束行（证书里这条轨道的 %d 条约束; 行主序 3i + j）" % (9 - d))
    a("R%s : Fin %d → Fin 9 → Trit" % (n, 9 - d))
    for t, r in enumerate(E["rows9"]):
        a(lam("R%s %s" % (n, ap.fin(t)), r))
    a("")
    a("-- V 的基（约束行的零空间; lin3.nullspace 的基）")
    a("B%s : Fin %d → Mat₃" % (n, d))
    for k, b in enumerate(E["B"]):
        a("B%s %s i j = %s" % (n, ap.fin(k), mat_lit(b)))
    a("")
    a("T%s : Fin %d → Pos 3 → Out 3 → Trit" % (n, d))
    a("T%s = ix B%s" % (n, n))
    a("")
    a("-- %d 条候选限制到 V 上的泛函（V 的坐标）" % N)
    a("ω%s : Fin %d → Fin %d → Trit" % (n, N, d))
    for i, w in enumerate(E["W"]):
        a(lam("ω%s %s" % (n, ap.fin(i)), w))
    a("")
    a("-- 基张量摊平成 9 维向量")
    a("flatB%s : Fin %d → Fin 9 → Trit" % (n, d))
    for k in range(d):
        for q in range(9):
            a("flatB%s %s %s = B%s %s %s %s" % (n, ap.fin(k), ap.fin(q), n, ap.fin(k), ap.fin(q // 3), ap.fin(q % 3)))
    a("")
    a("-- R1: 每条约束行与每个基张量正交（%d 条闭等式）" % ((9 - d) * d))
    a("rows-orth%s : ∀ t k → sumFin (λ q → R%s t q ⊗ flatB%s k q) ≡ T₀" % (n, n, n))
    for t in range(9 - d):
        for k in range(d):
            a("rows-orth%s %s %s = refl" % (n, ap.fin(t), ap.fin(k)))
    a("")
    a("-- 9×9 的堆叠矩阵 M = [R; B]（前 %d 行是约束行, 后 %d 行是基张量）与它的逆" % (9 - d, d))
    a("M%s : Fin 9 → Fin 9 → Trit" % n)
    for t in range(9 - d):
        a("M%s %s q = R%s %s q" % (n, ap.fin(t), n, ap.fin(t)))
    for k in range(d):
        a("M%s %s q = flatB%s %s q" % (n, ap.fin(9 - d + k), n, ap.fin(k)))
    a("")
    a("Minv%s : Fin 9 → Fin 9 → Trit" % n)
    for p in range(9):
        a(lam("Minv%s %s" % (n, ap.fin(p)), E["minv"][p]))
    a("")
    a("-- R2: M·Minv ≡ I（81 条闭等式）⟹ 约束行的秩是 %d、基张量线性无关、基张量落在零空间里 ⟹ 基张量张成零空间" % (9 - d))
    a("basis-full%s : ∀ p q → mmN 9 9 9 M%s Minv%s p q ≡ δc p q" % (n, n, n))
    for p in range(9):
        for q in range(9):
            a("basis-full%s %s %s = refl" % (n, ap.fin(p), ap.fin(q)))
    a("")
    a("-- R3: 覆盖表——%d 个非零向量各自与哪条候选成比例" % (3 ** d - 1))
    a("az%s : ∀ (a : Fin %d → Trit) → %s → ∀ k → (a k) ≡ T₀" % (n, d, " → ".join("(a %s) ≡ T₀" % ap.fin(k) for k in range(d))))
    for k in range(d):
        a("az%s a %s %s = e%s" % (n, " ".join("e%s" % nm_(j) for j in range(d)), ap.fin(k), nm_(k)))
    a("")
    a("go%s : %s → ∀ (a : Fin %d → Trit) → %s →" % (n, " ".join("(a%s : Trit)" % nm_(k) for k in range(d)), d, " → ".join("(a %s) ≡ a%s" % (ap.fin(k), nm_(k)) for k in range(d))))
    a("  Σ (Fin %d) (λ k → (a k) ≢ T₀) → Σ (Fin %d) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω%s i k))))" % (d, N, n))
    a("go%s %s a %s (k , hk) = ⊥-elim (hk (az%s a %s k))" % (
        n, " ".join(["T₀"] * d), " ".join("e%s" % nm_(j) for j in range(d)), n, " ".join("e%s" % nm_(j) for j in range(d))))
    for v in itertools.product(range(3), repeat=d):
        if not any(v):
            continue
        i, mu = E["cov"][v]
        alts = " ; ".join("%s → trans e%s refl" % (ap.fin(k), nm_(k)) for k in range(d))
        a("go%s %s a %s _ = (%s , %s , λ { %s })" % (
            n, " ".join(trit(x) for x in v), " ".join("e%s" % nm_(j) for j in range(d)), ap.fin(i), trit(mu), alts))
    a("")
    a("cov%s : ∀ (a : Fin %d → Trit) → Σ (Fin %d) (λ k → (a k) ≢ T₀) → Σ (Fin %d) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω%s i k))))" % (n, d, d, N, n))
    a("cov%s a (k , hk) = go%s %s a %s (k , hk)" % (
        n, n, " ".join("(a %s)" % ap.fin(kk) for kk in range(d)), " ".join(["refl"] * d)))
    a("")
    a("--------------------------------------------------------------------------------")
    a("-- §2 型（%d 个; 次序 = 证书里首次出现的次序, 搜索按这个次序试）: 泛函 A、Sel、界 hb、假设 hyp; R4–R7" % K)
    a("--------------------------------------------------------------------------------")
    for ty in E["types"]:
        t = ty["idx"]
        tn = "%st%d" % (n, t)
        e, hb, tgt = ty["e"], ty["hb"], ty["tgt"]
        a("")
        a("--   型 %d: rk = %d, e = %d, Sel = %s（%d 条）; 目标轨道 %d（%s, 界 %d）; 证书叶 %d 片" % (
            t, ty["rk"], e, list(ty["sel"]), len(ty["sel"]), tgt, ty["kind"], hb, ty["nleaves"]))
        a("A%s : Fin %d → Fin %d → Trit" % (tn, e, d))
        for k, row in enumerate(ty["A"]):
            a(lam("A%s %s" % (tn, ap.fin(k)), row))
        if ty["blk"] is None:
            a("-- R7（目标维数 1）: 不搬运, 库里的 line-bound≡——任何直线上张量至少 3·秩项, 矩阵的秩由内核算")
            a("hyp%s : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A%s c k) ⊗ (T%s k y z))) r → %d ≤ r" % (tn, tn, n, hb))
            a("hyp%s = line-bound≡ B%s A%s %d refl" % (tn, n, tn, hb))
            continue
        bk = ty["blk"]
        bp = "Bc₅" if tgt in FORCED_BRIDGE else "B%s" % nm_(tgt)
        th = LIB_THM[tgt]
        a("-- R4 / R7（目标维数 %d）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;" % e)
        a("--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 %s。" % th["name"])
        for nmX, M in (("L", bk["Lf"]), ("R", bk["Rf"]), ("L̂", bk["Li"]), ("R̂", bk["Ri"])):
            a("%s%s : Mat₃" % (nmX, tn))
            a("%s%s i j = %s" % (nmX, tn, mat_lit(mv(M))))
        a("C%s : Fin %d → Mat₃" % (tn, e))
        a("C%s k = %s" % (tn, ("(tr₃ (mm₃ L%s (mm₃ (%s k) R%s)))" if bk["q_t"] else "(mm₃ L%s (mm₃ (%s k) R%s))") % (tn, bp, tn)))
        a("eqA%s : ∀ k i j → sumFin (λ l → (A%s k l) ⊗ (B%s l i j)) ≡ (C%s k i j)" % (tn, tn, n, tn))
        for k in range(e):
            for i in range(3):
                for j in range(3):
                    a("eqA%s %s %s %s = refl" % (tn, ap.fin(k), ap.fin(i), ap.fin(j)))
        inner = "(tr₃ (C%s k))" % tn if bk["q_t"] else "(C%s k)" % tn
        a("eqB%s : ∀ k i j → (mm₃ (mm₃ L̂%s %s) R̂%s) i j ≡ (%s k i j)" % (tn, tn, inner, tn, bp))
        for k in range(e):
            for i in range(3):
                for j in range(3):
                    a("eqB%s %s %s %s = refl" % (tn, ap.fin(k), ap.fin(i), ap.fin(j)))
        thm = "transport-matᵀ" if bk["q_t"] else "transport-mat"
        a("hyp%s : ∀ {r} → RankLE (Fin %d) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A%s c k) ⊗ (T%s k y z))) r → %d ≤ r" % (tn, e, tn, n, hb))
        src = "(to-basis C%s (leaf-coef B%s A%s C%s eqA%s ρ))" % (tn, n, tn, tn, tn)
        src = "(%s C%s L̂%s R̂%s %s eqB%s %s)" % (thm, tn, tn, tn, bp, tn, src)
        if tgt in FORCED_BRIDGE:
            src = "(transport-mat Bc₅ X₅ Y₅ B₅ eqBc₅ (to-basis Bc₅ %s))" % src
        a("hyp%s {r} ρ = %s r %s" % (tn, th["name"], src))
    a("")
    a("--------------------------------------------------------------------------------")
    a("-- §3 型表（NoTreeBuild.Build 的参数）; R5 + R6")
    a("--------------------------------------------------------------------------------")
    a("")
    a("tyE : Fin %d → ℕ" % K)
    for ty in E["types"]:
        a("tyE %s = %d" % (ap.fin(ty["idx"]), ty["e"]))
    a("")
    a("tyA : ∀ t → Fin (tyE t) → Fin %d → Trit" % d)
    for ty in E["types"]:
        a("tyA %s = A%st%d" % (ap.fin(ty["idx"]), n, ty["idx"]))
    a("")
    a("-- Sel 表（布尔查表, 搜索热路径用）")
    a("sel%s : Fin %d → Fin %d → Bool" % (n, K, N))
    for ty in E["types"]:
        a(lam("sel%s %s" % (n, ap.fin(ty["idx"])), [q in ty["sel"] for q in range(N)]))
    a("")
    a("-- R5 + R6: Sel 恰等于被 A 零化的候选。每个型一条闭项: 内核把全部 %d 格求值再比较。" % N)
    a("sel-ok%s : ∀ t q → sel%s t q ≡ orth? (tyE t) %d (tyA t) (ω%s q)" % (n, n, d, n))
    for ty in E["types"]:
        t = ap.fin(ty["idx"])
        a("sel-ok%s %s = tabEq %d (sel%s %s) (λ q → orth? (tyE %s) %d (tyA %s) (ω%s q)) refl" % (n, t, N, n, t, t, d, t, n))
    a("")
    a("tyHB : Fin %d → ℕ" % K)
    for ty in E["types"]:
        a("tyHB %s = %d" % (ap.fin(ty["idx"]), ty["hb"]))
    a("")
    a("tyHyp : ∀ t {r} → RankLE (Fin (tyE t)) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → tyA t c k ⊗ T%s k y z)) r → tyHB t ≤ r" % n)
    for ty in E["types"]:
        a("tyHyp %s = hyp%st%d" % (ap.fin(ty["idx"]), n, ty["idx"]))
    a("")
    return "\n".join(O) + "\n"


def emit_check(E, mod=None, chk_mod=None):
    """检查件的文本。mod 是数据模块名（默认 Entry<K>Data）, chk_mod 是本件的名字（默认 CheckEntry<K>）"""
    idx, d, L, N = E["idx"], E["d"], E["L"], E["N"]
    mod = mod or E.get("_mod") or "Entry%dData" % idx
    chk_mod = chk_mod or "CheckEntry%d" % idx
    n = nm_(idx)
    K = len(E["types"])
    x = exp.EXPECTED[idx]
    L2 = L - 2
    O = []
    a = O.append
    a("{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}")
    a("")
    a("-- | %s — 轨道 %d（d = %d, 界 %d）经通用构造器 NoTreeBuild.Build 进内核（库外检查件, 2026-12-17; 由 gen_entry_notree.py 发射）。" % (chk_mod, idx, d, L))
    a("-- 数据在 %s; 这里的树不存, 由内核把搜索重放出来。读数对账 R8: statsOf tree ≡ 登记的 Python 读数。" % mod)
    a("-- 与轨道 35 的手写件同一条搜索规则; 35 / 151 / 286 共用同一个构造器模块。")
    a("-- 0 postulate / 0 REWRITE 规则 / 0 洞")
    a("module %s where" % chk_mod)
    a("")
    a("open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s)")
    a("open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)")
    a("open import Data.Maybe using (nothing)")
    a("open import Data.Product using (Σ; _,_)")
    a("open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)")
    a("open import Sovereign.Base.Trit using (Trit)")
    a("open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3 using (rank-ix)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3 using (BT; ε)")
    a("open import NoTreeBuild")
    a("open import %s" % mod)
    a("")
    a("module B%d = NoTreeBuild.Build %d %d %d ω%s (Pos 3) (Out 3) T%s %d tyE tyA sel%s sel-ok%s tyHB tyHyp" % (
        idx, N - 1, L2, d, n, n, K, n, n))
    a("open B%d" % idx)
    a("")
    a("-- rootBuild 先落成 root, 之后只用 root 与 tree。实测（截段探针）: 每一处需要求值的提及都让内核重算一遍搜索（零参闭定义与")
    a("-- 模块参数化的应用都一样）; 「tree / 定理」这段用 boundOf tree 代替 bound rootHasTree 后从 19.2 秒降到 0.5 秒——机理没有查。")
    a("root%s : Maybe (BT %d %d %d ω%s (Pos 3) (Out 3) T%s zero ε %d)" % (n, N, L, d, n, n, N))
    a("root%s = rootBuild" % n)
    a("")
    a("rootHasTree : root%s ≢ nothing" % n)
    a("rootHasTree ()")
    a("")
    a("tree%s : BT %d %d %d ω%s (Pos 3) (Out 3) T%s zero ε %d" % (n, N, L, d, n, n, N))
    a("tree%s = getTree root%s rootHasTree" % (n, n))
    a("")
    a("-- ★★ 轨道 %d 上的张量至少 %d 项（不存树; 通用构造器 + 型表 + bt-sound）" % (idx, L))
    a("V%s-bound-no-tree : ∀ r → RankLE (Fin %d → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r" % (n, d, n, L))
    a("V%s-bound-no-tree r ρ = boundOf tree%s cov%s r (rank-ix B%s ρ)" % (n, n, n, n))
    a("")
    a("-- R8: 内核自己求出来的树 = 登记的 Python 读数（expected_readings.py, 生成前写死）")
    a("stats%s : statsOf tree%s ≡ ⟨ %d , %d , %d ⟩" % (n, n, x["nodes"], x["leaves"], x["depth"]))
    a("stats%s = refl" % n)
    a("")
    return "\n".join(O) + "\n"


# ---------------------------------------------------------------- 入口
def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


def build(idx):
    t0 = time.time()
    E = analyze(idx)
    cross_check(E)
    E["sec"] = time.time() - t0
    return E


def main():
    args = sys.argv[1:]
    check = "--check" in args
    orbits = DEFAULT_ORBITS
    if "--orbit" in args:
        i = args.index("--orbit")
        orbits = tuple(sorted(int(x) for x in args[i + 1:] if not x.startswith("--")))
    man = dict(expected_sha256=sha(os.path.join(HERE, "expected_readings.py")),
               cert_sha256=sha(audit.CERT), inputs=dict(generator=sha(os.path.abspath(__file__)), agdaparse=sha(os.path.join(HERE, "agdaparse.py"))),
               entries={})
    for idx in orbits:
        E = build(idx)
        data, chk = emit_data(E), emit_check(E)
        f1, f2 = os.path.join(HERE, "Entry%dData.agda" % idx), os.path.join(HERE, "CheckEntry%d.agda" % idx)
        if check:
            assert open(f1, encoding="utf-8").read() == data, ("Entry%dData 与重新生成的结果不一致" % idx)
            assert open(f2, encoding="utf-8").read() == chk, ("CheckEntry%d 与重新生成的结果不一致" % idx)
            print("REPRODUCIBLE Entry%d: 数据 %d 字节 / 检查件 %d 字节" % (idx, len(data.encode()), len(chk.encode())))
        else:
            open(f1, "w", encoding="utf-8").write(data)
            open(f2, "w", encoding="utf-8").write(chk)
            assert open(f1, encoding="utf-8").read() == data and open(f2, encoding="utf-8").read() == chk
            print("WROTE Entry%d: 数据 %d 字节 / 检查件 %d 字节; 型 %d; 模拟 节点 %d / 叶 %d / 最深 %d; 用时 %.1f 秒" % (
                idx, len(data.encode()), len(chk.encode()), len(E["types"]), E["sim"]["nodes"], E["sim"]["leaves"], E["sim"]["maxdepth"], E["sec"]))
        man["entries"][str(idx)] = dict(d=E["d"], L=E["L"], N=E["N"], K=len(E["types"]), sim=E["sim"],
                                        data_sha256=hashlib.sha256(data.encode()).hexdigest(), check_sha256=hashlib.sha256(chk.encode()).hexdigest(),
                                        types_by_e=dict(Counter(ty["e"] for ty in E["types"])), targets=sorted({ty["tgt"] for ty in E["types"]}))
    if not check:
        os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
        json.dump(man, open(os.path.join(HERE, "logs", "gen-manifest.json"), "w"), indent=1, ensure_ascii=False)
        print("清单写到 logs/gen-manifest.json; expected_readings.py 的 sha256 =", man["expected_sha256"][:16])


if __name__ == "__main__":
    main()
