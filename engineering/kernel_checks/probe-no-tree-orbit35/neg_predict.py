#!/usr/bin/env python3
"""负控制预测器（纯 Python，不跑 Agda）。

对 CheckOrbit35NoTree2 的搜索规则做「带篡改」的模拟，回答两个问题：
  1. 这份篡改下搜索还完备吗？不完备 ⟺ Agda 里 rootBuild 应当归约成 nothing ⟺ rootHasTree () 必须被拒。
  2. 不完备时要走多少节点？决定负控制在 Agda 里的耗时，避免超预算。

模拟规则与 audit_masks.py 第 93–123 行逐字相同（命中即闭叶；否则 node 并展开所有不增下标的孩子；
第 11 层还无叶即失败）。无篡改时必须复现 audit 的读数（3,789 节点 / 2,663 叶 / 深度 11 / 叶路径与证书逐条相同），
否则下面所有预测都不算数。

用法：python3 -I neg_predict.py
"""
from __future__ import annotations

import os
import runpy
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BOUND = 12
CAP = 300_000


def build_tables():
    """紧凑表：平面型按证书块序（= Agda 里的平面型编号），直线型按规范代表去重后排序。"""
    ns = runpy.run_path(os.path.join(HERE, "audit_masks.py"), run_name="_neg_predict")
    e, lin3 = ns["load_entry"]()
    dot = ns["dot"]
    candidates = e["W"]
    planes = []
    for block in e["blocks"]:
        sel = tuple(i for i, w in enumerate(candidates) if all(dot(a, w) == 0 for a in block["A"]))
        assert sel == (block["id"],), (block["id"], sel)
        planes.append((sel, block["hb"]))
    lines = {}
    for leaf in e["leaves"]:
        if leaf["dim"] != 1:
            continue
        a = lin3.canonical(tuple(leaf["A"][0]))
        key = tuple(a)
        sel = tuple(i for i, w in enumerate(candidates) if dot(a, w) == 0)
        row = (sel, leaf["hb"])
        assert lines.setdefault(key, row) == row, key
    line_rows = [lines[k] for k in sorted(lines)]
    assert len(planes) == 13 and len(line_rows) == 6, (len(planes), len(line_rows))
    return e, planes, line_rows


def simulate(rows, drop=frozenset()):
    """rows 是 (Sel, hb) 的有序表；drop 是被篡改掉的行号（该型永不产生叶子）。"""
    st = {"nodes": 0, "leaves": 0, "max_depth": 0, "fail": None, "cap": False}
    paths = []

    def classify(path):
        for k, (sel, hb) in enumerate(rows):
            if k in drop:
                continue
            m = sum(i in sel for i in path)
            if BOUND <= m + hb:
                return k
        return None

    def walk(max_idx, path):
        if st["fail"] is not None or st["cap"]:
            return
        if classify(path) is not None:
            st["leaves"] += 1
            st["max_depth"] = max(st["max_depth"], len(path))
            paths.append(path)
            return
        if len(path) + 1 >= BOUND:
            st["fail"] = path
            return
        st["nodes"] += 1
        if st["nodes"] > CAP:
            st["cap"] = True
            return
        for i in range(max_idx + 1):
            walk(i, path + (i,))

    walk(12, ())
    return st, paths


def main():
    e, planes, lines = build_tables()
    full = planes + lines
    st, paths = simulate(full)
    cert = {tuple(leaf["path"]) for leaf in e["leaves"]}
    print("无篡改: nodes=%d leaves=%d max_depth=%d fail=%s" % (st["nodes"], st["leaves"], st["max_depth"], st["fail"]))
    assert (st["nodes"], st["leaves"], st["max_depth"], st["fail"]) == (3789, 2663, 11, None), st
    assert set(paths) == cert, "无篡改的模拟没有复现证书叶路径——后面的预测不可信"
    print("无篡改模拟复现证书叶路径: %d / %d" % (len(cert & set(paths)), len(cert)))
    print()
    tampers = [("去掉全部 6 个直线型", planes, frozenset())]
    tampers += [("去掉第 %2d 号平面型" % k, full, frozenset({k})) for k in range(13)]
    tampers += [("去掉全部 13 个平面型（只留直线）", lines, frozenset())]
    print("%-28s %9s %8s %5s  %s" % ("篡改", "nodes", "leaves", "depth", "结论"))
    for name, rows, drop in tampers:
        st, _ = simulate(rows, drop)
        if st["cap"]:
            verdict = "超过 %d 节点上限（不完备，但太贵）" % CAP
        elif st["fail"] is not None:
            verdict = "不完备，卡在路径 %s" % (st["fail"],)
        else:
            verdict = "仍完备（不是有效篡改）"
        print("%-28s %9d %8d %5d  %s" % (name, st["nodes"], st["leaves"], st["max_depth"], verdict))


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    main()
