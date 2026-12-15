#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""生成 Logic/Reach27.agda 里的 diff3 表（从 a 走到 a′ 所需的 +1 步数，mod 3）。

    python3 -I engineering/kernel_checks/probe-27-bridge/gen_diff3.py           # 打印标记块
    python3 -I engineering/kernel_checks/probe-27-bridge/gen_diff3.py --check   # 与 Reach27.agda 逐字对账
    python3 -I engineering/kernel_checks/probe-27-bridge/gen_diff3.py --write   # 回写 Reach27.agda 的标记块

带隐参的构造子（Fin.suc {n}）作为函数模式的参数时必须加括号：本机 Agda 2.9.0-nightly 对
不带括号的 `f fzero fsuc fzero` 报 WrongNumberOfConstructorArguments（2026-12-15 最小实验核对），
所以 1、2 两个取值写成 (fsuc fzero)、(fsuc (fsuc fzero))。
表的正确性另由内核定理 diff3-correct（9 条 refl，穷尽 Fin 3 × Fin 3）保证：表写错会被内核拒绝。
"""

import os
import sys

NAMES = {0: "fzero", 1: "(fsuc fzero)", 2: "(fsuc (fsuc fzero))"}
BEGIN = "-- BEGIN diff3 (generated)"
END = "-- END diff3 (generated)"


def emit():
    out = [BEGIN, "diff3 : Fin 3 → Fin 3 → ℕ"]
    for a in range(3):
        for b in range(3):
            k = next(k for k in range(3) if (a + k) % 3 == b)
            # 最小性：更少的步数到不了 b
            assert all((a + j) % 3 != b for j in range(k))
            out.append("diff3 %s %s = %d" % (NAMES[a], NAMES[b], k))
    out.append("")
    out.append("diff3-correct : ∀ a a′ → succN (diff3 a a′) a ≡ a′")
    for a in range(3):
        for b in range(3):
            out.append("diff3-correct %s %s = refl" % (NAMES[a], NAMES[b]))
    out.append(END)
    return out


def main():
    lines = emit()
    if "--check" not in sys.argv and "--write" not in sys.argv:
        print("\n".join(lines))
        return 0
    here = os.path.dirname(os.path.abspath(__file__))
    root = os.path.dirname(os.path.dirname(os.path.dirname(here)))
    path = os.path.join(root, "src", "Sovereign", "Logic", "Reach27.agda")
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    src = text.split("\n")
    try:
        i = src.index(BEGIN)
        j = src.index(END)
    except ValueError:
        print("DIFF3_MARKERS_MISSING %s" % path)
        return 1
    got = src[i:j + 1]
    if "--write" in sys.argv:
        if got != lines:
            new = "\n".join(src[:i] + lines + src[j + 1:])
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(new)
            print("DIFF3_WRITTEN %d lines -> %s" % (len(lines), path))
        else:
            print("DIFF3_UNCHANGED %d lines" % len(lines))
        return 0
    if got != lines:
        print("DIFF3_MISMATCH")
        for a, b in zip(got, lines):
            if a != b:
                print("  file: %s\n  gen:  %s" % (a, b))
        return 1
    print("DIFF3_REPRODUCIBLE %d lines" % len(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main())
