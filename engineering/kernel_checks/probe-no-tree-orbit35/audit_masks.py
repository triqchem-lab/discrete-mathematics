#!/usr/bin/env python3
"""Orbit 35 B 路线的第一步：检验路径是否能从紧凑子空间表重建叶 mask。

不写 Agda，不修改仓库输入。复用正式 M55 生成器的证书重放与搬运核对，
再检查：每片叶子的 `pos` 是否恰好等于路径中属于某个共享平面块 / 直线类型的候选位置。
这只是「现有树可压成哪些数据」的 oracle，尚不证明 Agda 的总构造函数存在。
"""
from __future__ import annotations

import os
import runpy
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../.."))
GEN = os.path.join(ROOT, "engineering/gen_tensor_rank_leaves/gen_m55.py")
ORBIT = 35
BOUND = 12
NODE_CAP = 1_000_000


def load_entry():
    """导入现有生成器但不运行 emitter；重放轨道 35 的证书，供本探针核对。"""
    old_argv = sys.argv[:]
    sys.argv = [GEN, ROOT, "/unused/orbit35.agda", "UnusedOrbit35", str(ORBIT)]
    try:
        namespace = runpy.run_path(GEN, run_name="_orbit35_no_tree_audit")
        return namespace["entry"](ORBIT), namespace["lin3"]
    finally:
        sys.argv = old_argv


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


def check():
    e, lin3 = load_entry()
    leaves = e["leaves"]
    blocks = e["blocks"]
    candidates = e["W"]
    assert len(leaves) == 2663, len(leaves)
    assert e["nodes"] == 3789, e["nodes"]
    assert len(blocks) == 13, len(blocks)
    assert e["L"] == BOUND, e["L"]

    # 平面表由共享块数据决定；Sel 是正交于该块 A 的候选编号。
    plane_table = []
    for block in blocks:
        sel = tuple(i for i, w in enumerate(candidates)
                    if all(dot(a, w) == 0 for a in block["A"]))
        assert sel == (block["id"],), (block["id"], sel)
        plane_table.append({
            "kind": "plane",
            "id": block["id"],
            "A": tuple(tuple(a) for a in block["A"]),
            "hb": block["hb"],
            "Sel": sel,
        })

    # 直线表按非零系数向量的规范代表去重；其秩界取现有内核目标 hb。
    line_by_key = {}
    for leaf in leaves:
        if leaf["dim"] != 1:
            continue
        a = lin3.canonical(tuple(leaf["A"][0]))
        key = tuple(a)
        hb = leaf["hb"]
        sel = tuple(i for i, w in enumerate(candidates) if dot(a, w) == 0)
        assert sel, (key, leaf["path"])
        row = {"kind": "line", "A": key, "hb": hb, "Sel": sel}
        if key in line_by_key:
            assert line_by_key[key] == row, (key, line_by_key[key], row)
        line_by_key[key] = row
    line_table = [line_by_key[k] for k in sorted(line_by_key)]
    assert len(line_table) == 6, len(line_table)

    table = plane_table + line_table
    assert len(table) == 19
    # 全叶子核对：由 A 与候选表重建的位置必须逐片等于 BTP 的 mask 位置。
    checked = {"plane": 0, "line": 0}
    for n, leaf in enumerate(leaves):
        path = tuple(leaf["path"])
        if leaf["dim"] == 2:
            row = plane_table[leaf["blk"]]
        else:
            row = line_by_key[tuple(lin3.canonical(tuple(leaf["A"][0])))]
        pos = tuple(q for q, i in enumerate(path) if i in row["Sel"])
        assert pos == tuple(leaf["pos"]), (n, leaf["dim"], path, leaf["pos"], row["Sel"], pos)
        assert BOUND <= len(pos) + row["hb"], (n, len(pos), row["hb"])
        checked[row["kind"]] += 1
    assert checked == {"plane": 2104, "line": 559}, checked

    # 模拟规则：「若紧凑表中有一类使 m + hb ≥ L，就闭叶；否则 node 并展开所有合法孩子」。
    # 设 cap 防止一个候选规则不成立时意外展开到百万级组合。
    nodes = leaves_built = 0
    max_depth = 0
    built_paths = []

    def classify(path):
        for row in table:
            m = sum(i in row["Sel"] for i in path)
            if BOUND <= m + row["hb"]:
                return row
        return None

    def walk(max_idx, path):
        nonlocal nodes, leaves_built, max_depth
        row = classify(path)
        if row is not None:
            leaves_built += 1
            built_paths.append(tuple(path))
            max_depth = max(max_depth, len(path))
            return
        # BT.node 要求 suc j < L；在最后一层若无叶子，构造器无法继续。
        if len(path) + 1 >= BOUND:
            raise AssertionError(("无可用叶子", path, tuple(classify(path))))
        nodes += 1
        if nodes > NODE_CAP:
            raise AssertionError(("节点上限", NODE_CAP, len(path)))
        for i in range(max_idx + 1):
            walk(i, path + (i,))

    walk(12, ())
    assert nodes > 0 and leaves_built > 0, (nodes, leaves_built)
    cert_paths = {tuple(leaf["path"]) for leaf in leaves}
    assert len(cert_paths) == len(leaves), "certificate leaf paths are not unique"
    assert set(built_paths) == cert_paths, (len(set(built_paths) - cert_paths), len(cert_paths - set(built_paths)))

    baseline = [
        os.path.join(ROOT, "src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3Heavy35DataGF3.agda"),
        os.path.join(ROOT, "src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3Heavy35Part0GF3.agda"),
        os.path.join(ROOT, "src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3Heavy35Part1GF3.agda"),
        os.path.join(ROOT, "src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3Heavy35Part2GF3.agda"),
        os.path.join(ROOT, "src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3Heavy35GF3.agda"),
    ]
    baseline_bytes = sum(os.path.getsize(p) for p in baseline)
    # Canonical table size is data-only; this is not yet a generated Agda source-size estimate.
    table_bytes = len(repr(table).encode("utf-8"))

    print("ORBIT35_MASK_AUDIT_PASS")
    print("certificate leaves=%d nodes=%d bound=%d" % (len(leaves), e["nodes"], BOUND))
    print("compact table: plane types=%d, line types=%d, records=%d, repr=%d bytes" %
          (len(plane_table), len(line_table), len(table), table_bytes))
    print("old mask reconstructed exactly: plane=%d, line=%d, total=%d" %
          (checked["plane"], checked["line"], sum(checked.values())))
    print("simulated no-tree classifier: nodes=%d leaves=%d max_depth=%d" %
          (nodes, leaves_built, max_depth))
    print("reconstructed leaf paths match certificate: %d / %d" % (len(set(built_paths)), len(cert_paths)))
    print("existing orbit35 sources: %d bytes (%d files)" % (baseline_bytes, len(baseline)))
    print("LIMITATION: this is a Python simulation over certificate-derived data, not an Agda proof or kernel-cost result.")


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    check()
