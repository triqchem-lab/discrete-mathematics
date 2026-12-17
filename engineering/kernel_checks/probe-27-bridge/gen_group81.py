#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""生成 Logic/Group81.agda 里的数值表（全枚举，不手打）：

    unit27        State27 的三个单位向量（第 j 个坐标为 1）

Fin 3 上的加法 / 取负不在这里生成：Group81 直接复用
Synthesis/Representation/Fin3Semiring 的 add3 / neg3 与已证的律。

    python3 -I engineering/kernel_checks/probe-27-bridge/gen_group81.py           # 打印标记块
    python3 -I engineering/kernel_checks/probe-27-bridge/gen_group81.py --check   # 与 Group81.agda 逐字对账
    python3 -I engineering/kernel_checks/probe-27-bridge/gen_group81.py --write   # 回写 Group81.agda 的标记块

带隐参的构造子（Fin.suc {n}）作为函数模式的参数时必须加括号（同 gen_diff3.py 的说明）。
表的正确性另由内核定理保证（step27-add，由内核对 3 × 27 个 (j, s) 逐个判定）：表写错会被内核拒绝。
"""

import os
import sys

NAMES = {0: "fzero", 1: "(fsuc fzero)", 2: "(fsuc (fsuc fzero))"}
BLOCKS = [("unit27", "unit27")]


def begin(tag):
    return "-- BEGIN %s (generated)" % tag


def end(tag):
    return "-- END %s (generated)" % tag


def emit(tag):
    out = [begin(tag)]
    if tag == "unit27":
        out.append("unit27 : Fin 3 → State27")
        for j in range(3):
            comps = [NAMES[1] if k == j else NAMES[0] for k in range(3)]
            out.append("unit27 %s = %s , %s , %s" % ((NAMES[j],) + tuple(comps)))
    else:
        raise SystemExit("unknown tag %s" % tag)
    out.append(end(tag))
    return out


def main():
    tags = [t for t, _ in BLOCKS]
    if "--check" not in sys.argv and "--write" not in sys.argv:
        for t in tags:
            print("\n".join(emit(t)))
            print()
        return 0
    here = os.path.dirname(os.path.abspath(__file__))
    root = os.path.dirname(os.path.dirname(os.path.dirname(here)))
    path = os.path.join(root, "src", "Sovereign", "Logic", "Group81.agda")
    with open(path, encoding="utf-8") as fh:
        src = fh.read().split("\n")
    changed = False
    bad = False
    # 从后往前处理，回写时前面的下标不失效
    for t in reversed(tags):
        try:
            i = src.index(begin(t))
            j = src.index(end(t))
        except ValueError:
            print("MARKERS_MISSING %s %s" % (t, path))
            return 1
        block = emit(t)
        got = src[i:j + 1]
        if got != block:
            if "--write" in sys.argv:
                src = src[:i] + block + src[j + 1:]
                changed = True
            else:
                bad = True
                print("MISMATCH %s" % t)
    if "--write" in sys.argv:
        if changed:
            with open(path, "w", encoding="utf-8") as fh:
                fh.write("\n".join(src))
        print("GROUP81_WRITTEN %s" % ("changed" if changed else "unchanged"))
        return 0
    print("GROUP81_REPRODUCIBLE %d blocks" % len(tags) if not bad else "GROUP81_MISMATCH")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
