#!/usr/bin/env python3
# oracle: 加 d ≥ 6 的依赖盘点（F-T8c 的前置事实: 102 条的目标全部在 d = 4、5, 还没进内核）与不进 main 的传递闭包函数。
p = '/Users/zesheng/work/discrete-mathematics/engineering/oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()


def rep(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a[:80])
    s = s.replace(a, b)


rep("""\n\ndef main():
""", """\n\n# ---- 寅: d ≥ 6 的依赖盘点（F-T8c 的前置事实; 2026-11-29）----
D6_TOP = 9                                                   # 证书里子空间的最大维度 d = 9（全空间）


def entry_targets(orbits, archive, base, F, idx):
    \"\"\"寅: 一条条目的全部目标轨道（去重, 目标轨道号 → 块数）与它的回溯叶子数。
    backtracking 条目: 重放树, 每个不同叶子子空间的目标（同一个子空间的多片叶子只算一个块）;
    degenerate 条目: 加一条约束后的目标轨道, 叶子数 0。目标的维度严格小于本条的维度。\"\"\"
    o = [q for q in orbits if q["index"] == idx][0]
    index_of = {tuple(q["rows"]): q for q in orbits}
    rows = list(o["rows"])
    if o["kind"] == "degenerate":
        t = index_of[tuple(F.canonical_from_witness_fq(rows + [o["extra_constraint"]], o["query_elem"], o["store_elem"]))]
        return {t["index"]: 1}, 0
    assert o["kind"] == "backtracking", (idx, o["kind"])
    minimal = F.build_minimal_fq(rows)
    min9 = rows9_of(F, minimal)
    rows9 = rows9_of(F, rows)
    pr = base.decode_proof(archive[idx])
    blocks = {}
    pi = [0]

    def dfs(max_idx, path):
        p = pi[0]
        n = len(path)
        if n == pr["sizes"][p]:
            mask = pr["masks"][p]
            pos = [q for q in range(n) if (mask >> q) & 1]
            ext = rows + [minimal[path[q]] for q in pos]
            key = tuple(tuple(r) for r in rref3(rows9_of(F, ext), 9)[0][:rank3(rows9_of(F, ext), 9)])
            if key not in blocks:
                t = index_of[tuple(F.canonical_from_witness_fq(ext, pr["queries"][p], pr["stores"][p]))]
                blocks[key] = dict(tgt=t["index"], dim=9 - len(t["rows"]), kind=t["kind"], hb=t["rank_lower_bound"],
                                   cands={path[q] for q in pos}, qt=bool((pr["queries"][p] >> 16) & 0xFFFF))
            blocks[key]["n"] = blocks[key].get("n", 0) + 1
            pi[0] += 1
            return
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(len(minimal) - 1, [])
    assert pi[0] == len(pr["sizes"])
    tg = {}
    for bk in blocks.values():
        tg[bk["tgt"]] = tg.get(bk["tgt"], 0) + 1
    return tg, pi[0]


def d6_inventory(orbits, archive, base, F):
    \"\"\"寅: d ≥ 6 的条目盘点。返回 (按 d 的回溯汇总, degenerate 的 (d, 目标维度, 目标界) 计数, 被挡的条目数, 条目总数, 候选数)。
    「被挡」= 至少有一个目标轨道的维度 ≥ 4（d = 4、5 的条目还没有进内核; d ≤ 3 的都进了）。
    回溯汇总的每项 = (条目数, 叶子, 内部节点, 块, Σ块用到的候选数, 有转置的块, 目标维度 ≥ 4 的块, 被挡的条目数)。\"\"\"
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
    \"\"\"寅: 要闭合 d ≥ dmin 的全部条目, 传递地需要 d = 4、5 的哪些条目（它们的界还没进内核; d ≤ 3 的都进了）。
    **不在 main 里调用**: 每条 d = 4、5 的 backtracking 条目要重放整棵树, 全部跑完要十几分钟。
    返回 {轨道号: (维度, 技术, 界, 叶子数)}（只含 d ≥ 4 的）。\"\"\"
    dim = {o["index"]: 9 - len(o["rows"]) for o in orbits}
    need = {}
    frontier = sorted(o["index"] for o in orbits if dim[o["index"]] >= dmin)
    while frontier:
        nxt = []
        for idx in frontier:
            if idx in need:
                continue
            o = [q for q in orbits if q["index"] == idx][0]
            tg, nl = entry_targets(orbits, archive, base, F, idx)
            need[idx] = (dim[idx], o["kind"], o["rank_lower_bound"], nl)
            nxt += [t for t in tg if dim[t] >= 4 and t not in need]
        frontier = nxt
    return {i: v for i, v in need.items() if v[0] >= 4}


\n\ndef main():
""")
rep("""    print("Matrix3 subspace oracle: ALL_PASS")
    return 0
""", """    d6_agg, d6_dtgt, d6_blocked, d6_nent, d6_ncand = d6_inventory(orbits, archive, wbase, wF)
    for d, a in d6_agg.items():
        print("寅 d = %d 的 backtracking: 条目 %d, 叶子 %d, 块 %d, 目标维度 ≥ 4 的块 %d, 被挡的条目 %d（候选 %d = (3^d − 1) / 2）"
              % ((d,) + (a[0], a[1], a[3], a[6], a[7]) + (d6_ncand[d],)))
    print("寅 d ≥ 6 的 degenerate: (d, 目标维度, 目标技术, 目标界) 计数 %s" % (d6_dtgt,))
    print("寅 d ≥ 6 共 %d 条, 目标全部落在 d = 4、5（还没进内核）而被挡的 %d 条: **F-T8c 不能在 d = 4、5 之前做**" % (d6_nent, d6_blocked))
    assert d6_nent == 102 and d6_blocked == 102, (d6_nent, d6_blocked)
    assert d6_ncand == {6: 364, 7: 1093, 8: 3280, 9: 9841}
    assert {d: (a[0], a[1], a[3], a[6], a[7]) for d, a in d6_agg.items()} == {
        6: (10, 66281, 3720, 3648, 10), 7: (10, 10930, 10930, 10930, 10), 8: (3, 9840, 9840, 9840, 3), 9: (1, 9841, 9841, 9841, 1)}, d6_agg
    assert d6_dtgt == ((6, 5, "backtracking", 14, 74), (7, 6, "backtracking", 15, 4)), d6_dtgt
    print("Matrix3 subspace oracle: ALL_PASS")
    return 0
""")
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert s2 == s
print('oracle 已改, %d 字符' % len(s))
