#!/usr/bin/env python3
"""d = 4（及任意 d）回溯条目的「不存树」分类审计（纯 Python，不跑 Agda）。

回答 F-T8d 的第二条前提：把轨道 35 上的做法推广到 d = 4 的重条目，行不行。
  1. 每条的叶子能压成多少个「型」？型 = 证书叶子拾起的候选方向在 V 里张成的子空间 U（存 RREF 行空间）+ 界 hb；
     叶子的泛函 A 是 U 的零化子的基（d − rk 条），Sel = 落在 U 里的候选（都与 A 正交）。
  2. 闭叶规则「有型使 m + hb ≥ L 就闭叶」能认出每片证书叶子吗？（证书叶：|pos| + hb ≥ L）
  3. 模拟树多大？证书树是全展开的完整树，模拟树 = 在命中处截断它——只要 2 成立，模拟树必然闭合。
     要量的是节点数，以及一个成本指数（型扫描次数 × 深度），用来与轨道 35 的内核读数对表。

枚举法沿用 archive/scratch-2026-11/hk2/probe-rank3/ft8/inv_d6_closure2.py：候选限制到 V 的坐标，
每片叶子按「拾起的候选集合」查缓存，只对新集合做一次小 RREF。

自检：先在轨道 35 上跑，必须复现 19 个型 / 3,789 个模拟节点 / 2,663 片模拟叶子（与 audit_masks.py 一致），
否则后面的数一律不算。

用法：python3 -I audit_types_d4.py [--d 4] [--orbit 35]
"""
from __future__ import annotations

import os
import sys
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "engineering", "gen_tensor_rank_leaves"))
sys.path.insert(0, os.path.join(ROOT, "engineering"))
import lin3  # noqa: E402
import wang_cert_check as base  # noqa: E402
import wang_cert_check_fq as F  # noqa: E402

F.P = 3
CERT = os.path.join(ROOT, "engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt")
ORBITS = base.parse_certificate(CERT)["orbits"]
ARCHIVE = base.load_btp(CERT[:-7] + ".btp")
for o in ORBITS:
    o["r"] = list(F.rows_from_bytes_fq(b"".join(o["raw_rows"]), 9))
    if o["rank_lower_bound"] is None:
        o["rank_lower_bound"] = 0
    o["d"] = 9 - len(o["r"])
BY = {o["index"]: o for o in ORBITS}
INDEX_OF = {tuple(o["r"]): o for o in ORBITS}

SELF_CHECK = {35: (19, 3789, 2663, 11)}


def analyze(idx):
    """一条回溯条目：证书叶子 → 型表 → 在证书树上做截断模拟。"""
    o = BY[idx]
    assert o["kind"] == "backtracking", (idx, o["kind"])
    rows = list(o["r"])
    rows9 = [tuple(F.digit(v, k) for k in range(9)) for v in rows]
    B = lin3.nullspace(rows9, 9)
    d = len(B)
    L = o["rank_lower_bound"]
    minimal = F.build_minimal_fq(rows)
    c = len(minimal)
    Wf = [tuple(sum(b[t] * F.digit(m, t) for t in range(9)) % 3 for b in B) for m in minimal]
    pr = base.decode_proof(ARCHIVE[idx])
    sizes, masks = pr["sizes"], pr["masks"]

    # ---- 1. 证书叶子 → 型（按拾起的候选集合缓存，只对新集合做 RREF）----
    order = []            # 型，按首次出现的次序（= 扫描次序）
    by_set = {}           # 拾起的候选集合 → 型的下标
    pi = [0]
    cert_nodes = [0]
    st = Counter()
    bad_bound = [0]
    repeated = [0]

    def cert(max_idx, path):
        p = pi[0]
        n = len(path)
        if n == sizes[p]:
            mask = masks[p]
            pos = [q for q in range(n) if (mask >> q) & 1]
            picked = sorted(path[q] for q in pos)
            t = by_set.get(tuple(picked))
            if t is None:
                rn = [list(Wf[i]) for i in picked]
                rk = lin3.rank(rn, d)
                rref_rows = [list(r) for r in lin3.rref(rn, d)[0][:rk]]
                # 同一个行空间可能由不同候选集合张成：再按行空间去重
                key = tuple(tuple(r) for r in rref_rows)
                t = next((k for k, ty in enumerate(order) if ty["key"] == key), None)
                if t is None:
                    ext = rows + [minimal[i] for i in picked]
                    tg = INDEX_OF[tuple(F.canonical_from_witness_fq(ext, pr["queries"][p], pr["stores"][p]))]
                    hb = tg["rank_lower_bound"]
                    sel = tuple(i for i, w in enumerate(Wf) if lin3.rank(rref_rows + [list(w)], d) == rk)
                    t = len(order)
                    order.append(dict(key=key, rk=rk, sel=sel, hb=hb, need=L - hb,
                                      tgt=tg["index"], tkind=tg["kind"], td=tg["d"], leaves=0))
                by_set[tuple(picked)] = t
            ty = order[t]
            ty["leaves"] += 1
            if len(pos) + ty["hb"] < L:
                bad_bound[0] += 1
            if lin3.rank([list(Wf[path[q]]) for q in pos], d) != len(pos):
                # 位置数 > 秩：同一候选被重复拾起（如路径 (0,0,0)），是证书的常态——轨道 35 的 2,663 片叶子全部如此。
                # 界数的是位置不是秩：每个 mask 位置匹配分解里一个不同的项（leaf 的四条义务不要求线性无关）。
                repeated[0] += 1
            st[("rk", ty["rk"])] += 1
            st[("tgt", ty["td"], ty["tkind"], ty["hb"])] += 1
            pi[0] += 1
            return
        cert_nodes[0] += 1
        for i in range(max_idx + 1):
            path.append(i)
            cert(i, path)
            path.pop()

    cert(c - 1, [])
    assert pi[0] == len(sizes), (pi[0], len(sizes))

    # ---- 3. 截断模拟：命中即闭叶，否则展开全部不增下标的孩子 ----
    types_with = [[k for k, ty in enumerate(order) if i in ty["sel"]] for i in range(c)]
    cnt = [0] * len(order)
    qual = [sum(1 for ty in order if ty["need"] <= 0)]
    sim = dict(nodes=0, leaves=0, maxdepth=0, scan=0, scan_depth=0, by_rk=Counter())
    pi[0] = 0

    def skip(max_idx, n):
        """吃掉本节点之下的全部证书叶子（只用 sizes，不做任何线性代数）。"""
        p = pi[0]
        if n == sizes[p]:
            pi[0] += 1
            return
        for i in range(max_idx + 1):
            skip(i, n + 1)

    def walk(max_idx, path):
        n = len(path)
        if qual[0] > 0:
            for k, ty in enumerate(order):
                if sum(1 for i in path if i in ty["sel"]) >= ty["need"]:
                    sim["scan"] += k + 1
                    sim["scan_depth"] += (k + 1) * n
                    sim["by_rk"][ty["rk"]] += 1
                    break
            sim["leaves"] += 1
            sim["maxdepth"] = max(sim["maxdepth"], n)
            skip(max_idx, n)
            return
        sim["nodes"] += 1
        sim["scan"] += len(order)
        sim["scan_depth"] += len(order) * n
        for i in range(max_idx + 1):
            ups = types_with[i]
            for t in ups:
                cnt[t] += 1
                if cnt[t] == order[t]["need"]:
                    qual[0] += 1
            path.append(i)
            walk(i, path)
            path.pop()
            for t in ups:
                if cnt[t] == order[t]["need"]:
                    qual[0] -= 1
                cnt[t] -= 1

    walk(c - 1, [])
    assert pi[0] == len(sizes), (pi[0], len(sizes))
    return dict(idx=idx, d=d, L=L, c=c, cert_leaves=len(sizes), cert_nodes=cert_nodes[0],
                types=len(order), types_rk=dict(sorted(Counter(ty["rk"] for ty in order).items())),
                sim_nodes=sim["nodes"], sim_leaves=sim["leaves"], maxdepth=sim["maxdepth"],
                scan=sim["scan"], scan_depth=sim["scan_depth"],
                bad_bound=bad_bound[0], repeated=repeated[0],
                targets=sorted({ty["tgt"] for ty in order}),
                tgt_kinds=sorted(Counter((ty["td"], ty["tkind"]) for ty in order).items()),
                leaf_rk=sorted(v for k, v in st.items() if k[0] == "rk"))


def main():
    args = sys.argv[1:]
    want_d = int(args[args.index("--d") + 1]) if "--d" in args else 4
    single = int(args[args.index("--orbit") + 1]) if "--orbit" in args else None

    # ---- 自检：轨道 35 ----
    t0 = time.time()
    s = analyze(35)
    exp = SELF_CHECK[35]
    got = (s["types"], s["sim_nodes"], s["sim_leaves"], s["maxdepth"])
    print("自检 轨道 35: 型 %d（rk 分布 %s）, 证书叶 %d / 证书节点 %d, 模拟节点 %d / 模拟叶 %d / 最深 %d, "
          "扫描指数 %d（×深度 %d）; 用时 %.1f 秒"
          % (s["types"], s["types_rk"], s["cert_leaves"], s["cert_nodes"], s["sim_nodes"], s["sim_leaves"],
             s["maxdepth"], s["scan"], s["scan_depth"], time.time() - t0))
    assert got == exp, ("自检不过：与 audit_masks.py 的读数不一致", got, exp)
    assert s["bad_bound"] == 0, s
    print("自检通过（19 个型 / 3,789 / 2,663 / 深度 11，与 audit_masks.py 一致）")
    ref = s

    idxs = [single] if single is not None else sorted(
        o["index"] for o in ORBITS if o["d"] == want_d and o["kind"] == "backtracking")
    print("审计 d = %d 的回溯条目 %d 条" % (want_d, len(idxs)))
    rows = []
    for idx in idxs:
        t1 = time.time()
        r = analyze(idx)
        r["sec"] = time.time() - t1
        rows.append(r)
        if single is not None or r["sim_nodes"] >= 200000 or len(idxs) <= 12:
            print("  轨道 %3d: L=%2d 候选 %2d | 证书叶 %8d 节点 %8d | 型 %3d %s | 模拟节点 %8d 叶 %8d 最深 %2d | "
                  "扫描 %10d（×深度 %11d）| 界不足 %d 重复拾起 %d | %.1f 秒"
                  % (r["idx"], r["L"], r["c"], r["cert_leaves"], r["cert_nodes"], r["types"], r["types_rk"],
                     r["sim_nodes"], r["sim_leaves"], r["maxdepth"], r["scan"], r["scan_depth"],
                     r["bad_bound"], r["repeated"], r["sec"]), flush=True)

    tot = {k: sum(r[k] for r in rows) for k in
           ("cert_leaves", "cert_nodes", "types", "sim_nodes", "sim_leaves", "scan", "scan_depth",
            "bad_bound", "repeated")}
    print()
    print("合计 %d 条: 证书叶 %d / 证书节点 %d; 型 %d（每条 %d–%d, 中位 %d）; 模拟节点 %d / 模拟叶 %d（为证书节点的 %.1f%%）"
          % (len(rows), tot["cert_leaves"], tot["cert_nodes"], tot["types"],
             min(r["types"] for r in rows), max(r["types"] for r in rows),
             sorted(r["types"] for r in rows)[len(rows) // 2],
             tot["sim_nodes"], tot["sim_leaves"], 100.0 * tot["sim_nodes"] / tot["cert_nodes"]))
    print("界不足的证书叶 %d; mask 位置数大于秩的证书叶 %d（重复拾起同一候选，常态）; 最深 %d"
          % (tot["bad_bound"], tot["repeated"], max(r["maxdepth"] for r in rows)))
    # 与轨道 35 对表：它的搜索头求值约 7.3 秒（probe_cost_split.py）
    per_unit = 7.3 / ref["scan_depth"]
    print("成本指数合计 %d（轨道 35 为 %d）; 按轨道 35 的头求值 7.3 秒线性折算 ≈ %.1f 小时 [粗估·未验证：每单位成本会随 d 与型数变化]"
          % (tot["scan_depth"], ref["scan_depth"], tot["scan_depth"] * per_unit / 3600))
    heavy = sorted(rows, key=lambda r: -r["sim_nodes"])[:8]
    print("模拟节点最多的 8 条:", [(r["idx"], r["sim_nodes"], r["types"]) for r in heavy])
    kinds = Counter()
    for r in rows:
        for (td, kind), n in r["tgt_kinds"]:
            kinds[(td, kind)] += n
    print("型的目标（维数, 类别）计数:", sorted(kinds.items()))
    out = os.path.join(HERE, "logs", "audit-types-d%d.tsv" % want_d)
    with open(out, "w") as f:
        keys = ["idx", "d", "L", "c", "cert_leaves", "cert_nodes", "types", "sim_nodes", "sim_leaves",
                "maxdepth", "scan", "scan_depth", "bad_bound", "repeated", "sec"]
        f.write("\t".join(keys) + "\n")
        for r in sorted(rows, key=lambda r: r["idx"]):
            f.write("\t".join(str(r[k]) for k in keys) + "\n")
    print("逐条读数写到 %s" % os.path.relpath(out, ROOT))


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    main()
