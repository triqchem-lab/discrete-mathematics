#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""逐文件数括号的自检（编译前跑）。只看代码：`--` 到行尾的注释、`{- … -}` 块注释（可嵌套）不算。

    python3 -I engineering/kernel_checks/probe-27-bridge/check_parens.py 文件.agda …
    python3 -I engineering/kernel_checks/probe-27-bridge/check_parens.py --selftest

报两类错：某一行括号深度变成负数（多了一个右括号）；文件末尾深度不回 0（少了一个右括号）。
平衡不等于能编译（它不查语法），只是把「手数括号数错」这一类在编译前拦下来。
全部平衡时退出码 0。
"""
import sys

PAIRS = {"(": ")", "[": "]", "{": "}"}
CLOSE = {v: k for k, v in PAIRS.items()}


def strip_block_comments(lines):
    """去掉 {- … -} 块注释（可嵌套）。返回等长的行列表。"""
    out = []
    depth = 0
    for raw in lines:
        res = []
        i = 0
        n = len(raw)
        while i < n:
            two = raw[i:i + 2]
            if depth == 0 and two == "--":
                break
            if two == "{-":
                depth += 1
                i += 2
                continue
            if depth > 0 and two == "-}":
                depth -= 1
                i += 2
                continue
            if depth == 0:
                res.append(raw[i])
            i += 1
        out.append("".join(res))
    return out


def check_text(text):
    lines = strip_block_comments(text.split("\n"))
    depth = 0
    lowest = 0
    bad = []
    for n, line in enumerate(lines, 1):
        for ch in line:
            if ch in PAIRS:
                depth += 1
            elif ch in CLOSE:
                depth -= 1
                # 计数不归零：归零之后后面的行就都不可信了；只在跌到新的最低点时报一次
                if depth < lowest:
                    lowest = depth
                    bad.append("负深度 行 %d: %s" % (n, lines[n - 1].strip()[:70]))
    if depth != 0:
        bad.append("文件末尾深度 %d（应回 0）" % depth)
    return bad


def check(path):
    bad = check_text(open(path, encoding="utf-8").read())
    for b in bad:
        print("%s: %s" % (path, b))
    if not bad:
        print("%s: 括号平衡" % path)
    return not bad


def selftest():
    ok = True

    def expect(name, cond):
        nonlocal ok
        print("%s  %s" % ("OK  " if cond else "FAIL", name))
        ok = ok and cond

    good = "f : (A : Set) → A → A\nf _ x = x\n\n-- 注释里的 ) 不算\ng : {A : Set} → A\ng = {-" + " (" + "-} λ {A} → undefined\n"
    expect("平衡的样例报平衡", check_text(good) == [])
    expect("多一个右括号报负深度", any("负深度" in b for b in check_text("f : (A : Set) → A\nf = λ x → x)\n")))
    expect("少一个右括号报末尾深度", any("末尾深度" in b for b in check_text("f : (A : Set) → A\nf = λ x → (x\n")))
    expect("块注释里没闭合的括号不算", check_text("f : Set\n{- ( ( -}\nf = Set\n") == [])
    two = check_text("f : (A : Set) → A\nf = λ x → x)\n\ng : (A : Set) → A\ng = λ x → x)\n")
    expect("两处各多一个右括号：各报一次，末尾深度 -2",
           len(two) == 3 and "负深度 行 2" in two[0] and "负深度 行 5" in two[1] and "-2" in two[2])
    return ok


if __name__ == "__main__":
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(0 if selftest() else 1)
    files = sys.argv[1:]
    if not files:
        print(__doc__)
        sys.exit(2)
    sys.exit(0 if all(check(p) for p in files) else 1)
