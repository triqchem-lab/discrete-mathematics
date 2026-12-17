#!/usr/bin/env python3
"""闭合 d ≥ 6 / d ≥ 9 传递地需要哪些 d = 4、5 条目——并把需要的回溯条目与 audit_types_d{4,5}.tsv 对表。

闭包算法逐字取自 archive/scratch-2026-11/hk2/probe-rank3/ft8/inv_d6_closure2.py（快版：
每片叶子只做小 RREF，每个不同叶子子空间只做一次见证规范化），只改了 import 路径。
目的：d = 4 的成本指数 97.7% 在 6 条重条目上——它们是不是闭合真正需要的。

自检（与 PROVEN §四十 对表）：闭合 d ≥ 6 需要 141 棵回溯树、6,363,200 片叶子、12,250 个不同叶子子空间。

用法：python3 -I audit_closure.py
"""
from __future__ import annotations

import csv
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
T0 = time.time()


def targets(idx):
    """一条条目的全部目标轨道（去重）与叶子数、不同叶子子空间数、内部节点数（inv_d6_closure2.targets）。"""
    o = BY[idx]
    if o["kind"] == "degenerate":
        ext = o["r"] + [o["extra_constraint"]]
        return {INDEX_OF[tuple(F.canonical_from_witness_fq(ext, o["query_elem"], o["store_elem"]))]["index"]}, 0, 1, 0
    assert o["kind"] == "backtracking", (idx, o["kind"])
    rows = list(o["r"])
    rows9 = [tuple(F.digit(v, k) for k in range(9)) for v in rows]
    B = lin3.nullspace(rows9, 9)
    d = len(B)
    minimal = F.build_minimal_fq(rows)
    Wf = [tuple(sum(b[t] * F.digit(m, t) for t in range(9)) % 3 for b in B) for m in minimal]
    pr = base.decode_proof(ARCHIVE[idx])
    subs = {}
    pi = [0]
    nodes = [0]

    def dfs(max_idx, path):
        p = pi[0]
        n = len(path)
        if n == pr["sizes"][p]:
            mask = pr["masks"][p]
            pos = [q for q in range(n) if (mask >> q) & 1]
            rn = [list(Wf[path[q]]) for q in pos]
            rk = lin3.rank(rn, d)
            key = tuple(tuple(r) for r in lin3.rref(rn, d)[0][:rk])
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
    tg = {INDEX_OF[tuple(F.canonical_from_witness_fq(ext, q, s))]["index"] for (ext, q, s) in subs.values()}
    return tg, pi[0], len(subs), nodes[0]


CACHE = {}


def tc(idx):
    if idx not in CACHE:
        tg, nl, ns, nn = targets(idx)
        CACHE[idx] = (tg, nl, ns, nn)
    return CACHE[idx]


def closure(dmin):
    need = {}
    frontier = sorted(o["index"] for o in ORBITS if o["d"] >= dmin)
    while frontier:
        nxt = []
        for idx in frontier:
            if idx in need:
                continue
            o = BY[idx]
            tg, nl, ns, nn = tc(idx)
            need[idx] = (o["d"], o["kind"], o["rank_lower_bound"], nl, ns, nn)
            nxt += [t for t in tg if BY[t]["d"] >= 4 and t not in need]
        frontier = nxt
    return need


def load_tab(d):
    tab = {}
    p = os.path.join(HERE, "logs", "audit-types-d%d.tsv" % d)
    if os.path.exists(p):
        for r in csv.DictReader(open(p), delimiter="\t"):
            r = {k: (float(v) if k == "sec" else int(v)) for k, v in r.items()}
            tab[r["idx"]] = r
    return tab


def main():
    tabs = {d: load_tab(d) for d in (4, 5)}
    UNIT = 7.3 / 448441          # 轨道 35：搜索头求值 7.3 秒 / 成本指数
    grand = Counter()
    for dmin in (9, 6):
        need = closure(dmin)
        print("== 闭合 d ≥ %d（%d 条）: 需要 d = 4、5 的条目 %d 条（backtracking %d）, 回溯叶子 %d, 不同叶子子空间 %d; 用时 %d 秒"
              % (dmin, len([o for o in ORBITS if o["d"] >= dmin]),
                 len([1 for v in need.values() if v[0] in (4, 5)]),
                 len([1 for v in need.values() if v[0] in (4, 5) and v[1] == "backtracking"]),
                 sum(v[3] for v in need.values() if v[1] == "backtracking"),
                 sum(v[4] for v in need.values() if v[1] == "backtracking"), time.time() - T0))
        g_nodes = g_sd = 0
        for d in (5, 4):
            es = {i: v for i, v in need.items() if v[0] == d}
            bt = {i: v for i, v in es.items() if v[1] == "backtracking"}
            print("   d=%d: %d 条（backtracking %d, degenerate %d）; 回溯叶子 %d, 节点 %d; (类别, 界) %s"
                  % (d, len(es), len(bt), len(es) - len(bt), sum(v[3] for v in bt.values()),
                     sum(v[5] for v in bt.values()),
                     sorted(Counter((v[1], v[2]) for v in es.values()).items())))
            tab = tabs.get(d) or {}
            if not bt or not tab:
                continue
            assert set(bt) <= set(tab), sorted(set(bt) - set(tab))
            have = [tab[i] for i in bt]
            with open(os.path.join(HERE, "logs", "closure-needed-d%d-ge%d.txt" % (d, dmin)), "w") as f:
                f.write("\n".join(str(i) for i in sorted(bt)) + "\n")
            heavy = sorted(have, key=lambda r: -r["scan_depth"])[:6]
            light = [r for r in have if r not in heavy]
            sd = sum(r["scan_depth"] for r in have)
            g_nodes += sum(r["sim_nodes"] for r in have)
            g_sd += sd
            print("      对表 %d 条: 型 %d, 节点 %d, 成本指数 %d（按轨道 35 线性折算 %.2f 小时）"
                  % (len(have), sum(r["types"] for r in have), sum(r["sim_nodes"] for r in have), sd, sd * UNIT / 3600))
            print("      最重 6 条 (轨道, 节点, 型, 折算小时): %s"
                  % [(r["idx"], r["sim_nodes"], r["types"], round(r["scan_depth"] * UNIT / 3600, 2)) for r in heavy])
            lsd = sum(r["scan_depth"] for r in light)
            print("      其余 %d 条: 节点 %d, 成本指数 %d（%.2f 小时）"
                  % (len(light), sum(r["sim_nodes"] for r in light), lsd, lsd * UNIT / 3600))
        print("   合计（两维）: 节点 %d, 成本指数 %d, 按轨道 35 线性折算 %.2f 小时 [粗估·未验证]"
              % (g_nodes, g_sd, g_sd * UNIT / 3600))
        sys.stdout.flush()
    print("用时 %d 秒" % (time.time() - T0))


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    main()
