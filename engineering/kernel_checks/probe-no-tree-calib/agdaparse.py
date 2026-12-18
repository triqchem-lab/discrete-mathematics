#!/usr/bin/env python3
"""读 Agda 源里的字面量: Fin 字面量、δc 多项式写法的 3×3 矩阵、库里的 B<n> / V<n>-bound。

只读, 不写任何文件。给 gen_bridge35.py（桥接数据）与 gen_entry_notree.py（d 通用的条目生成器）共用。
库基有三种写法（2026-12-17 实测, 101 个 B<n>、283 条子句全部解析成功）:
  生成器的   (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))
  手写件的   ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))            —— 系数为 1 时省略 T₁ ⊗
  多包一层   (((T₂ ⊗ (…)) ⊕ (T₁ ⊗ (…))) ⊕ (T₁ ⊗ (…)))                     —— 整行外多一对括号
两条 forced 目标的定理陈述在 T<n> 上（V₅-bound / V₂₀-bound）, 其余在 TB B<n> 上。
"""
from __future__ import annotations

import os
import re
from collections import Counter

SUB = {c: str(i) for i, c in enumerate("₀₁₂₃₄₅₆₇₈₉")}
INV_SUB = {v: k for k, v in SUB.items()}
TRIT = "₀₁₂"

num = lambda s: int("".join(SUB[ch] for ch in s))            # noqa: E731  下标数字串 → 整数
sub = lambda n: str(n).translate(str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉"))   # noqa: E731


def fin(k: int) -> str:
    """Fin 字面量"""
    return "fzero" if k == 0 else "(fsuc " * k + "fzero" + ")" * k


def strip_outer(s: str) -> str:
    """去掉冗余的外层括号"""
    s = s.strip()
    while s.startswith("("):
        depth = 0
        for i, ch in enumerate(s):
            depth += (ch == "(") - (ch == ")")
            if depth == 0:
                if i == len(s) - 1:
                    s = s[1:-1].strip()
                else:
                    return s
                break
        else:
            return s
    return s


def split_op(s: str, op: str) -> list:
    out, depth, cur = [], 0, []
    i = 0
    while i < len(s):
        if s.startswith(op, i) and depth == 0:
            out.append("".join(cur))
            cur = []
            i += len(op)
            continue
        ch = s[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        cur.append(ch)
        i += 1
    out.append("".join(cur))
    return [x for x in out if x.strip()]


def split_args(s: str) -> list:
    """按括号深度把一串参数切开（`(fsuc fzero) fzero` → 两项）; 空串 → []"""
    return split_op(s.strip(), " ") if s.strip() else []


def terms(s: str) -> list:
    """δc 多项式拆到单项（递归剥外括号）"""
    s = strip_outer(s)
    parts = split_op(s, "⊕")
    if len(parts) == 1:
        return [s]
    out = []
    for p in parts:
        out += terms(p)
    return out


_atom = re.compile(r"\(\s*δc\s+([ij])\s+([^)]*)\)")


def unfin(tok: str) -> int:
    """Fin 字面量 → 整数（数 fsuc）。只许出现 fsuc / fzero / 空格 / 括号（δc 原子里捕到的文本可能缺最外层的右括号）"""
    t = tok.strip()
    assert re.fullmatch(r"[fsuczero ()]+", t) and "fzero" in t, tok
    return t.count("fsuc")


def parse_rhs(rhs: str, where: str = ""):
    """`i j = …` 右端 → 3×3 的整数表"""
    M = [[0] * 3 for _ in range(3)]
    parts = terms(rhs)
    assert parts, (where, "空右端")
    for p in parts:
        coef = re.findall(r"T([%s])" % TRIT, p)
        assert len(coef) <= 1, (where, p)
        at = _atom.findall(p)
        assert len(at) == 2 and sorted(v for v, _ in at) == ["i", "j"], (where, p)
        iv = [unfin(x) for v, x in at if v == "i"][0]
        jv = [unfin(x) for v, x in at if v == "j"][0]
        left = _atom.sub("", re.sub(r"T[%s]" % TRIT, "", p))
        assert set(left) <= set("() ⊗ "), (where, p, left)
        assert M[iv][jv] == 0, (where, "同一格出现两次", p)
        M[iv][jv] = TRIT.index(coef[0]) if coef else 1
    return M


_sig_re = re.compile(r"^B([₀-₉]+) : Fin (\d) → Mat₃\s*$")
_clause_re = re.compile(r"^B([₀-₉]+) (.+?) i j = (.*)$")
_thm_re = re.compile(r"^V([₀-₉]+)-bound(′)? : ∀ r → RankLE \(Fin (\d) → Trit\) \(Pos 3\) \(Out 3\) (?:\(TB B([₀-₉]+)\)|(T[₀-₉]+)) r → (\d+) ≤ r\s*$")


def scan_library(la_dir: str):
    """扫 LinearAlgebra 目录: 返回 (B, Thm)
       B[idx]   = [3×3 整数表, …]（按 k 排序）
       Thm[idx] = dict(bound=…, name='V<n>-bound[′]', file=…, dim=…, idx=…, form='TB-form' | 'T-form')"""
    raw, Thm, sig = {}, {}, {}
    for fn in sorted(os.listdir(la_dir)):
        if not fn.endswith(".agda"):
            continue
        for line in open(os.path.join(la_dir, fn), encoding="utf-8"):
            line = line.rstrip("\n")
            m = _sig_re.match(line)
            if m:
                sig[num(m.group(1))] = int(m.group(2))
                continue
            m = _clause_re.match(line)
            if m:
                raw.setdefault(num(m.group(1)), {})[unfin(m.group(2))] = parse_rhs(m.group(3), (fn, line[:70]))
                continue
            m = _thm_re.match(line)
            if m:
                Thm[num(m.group(1))] = dict(bound=int(m.group(6)), name="V%s-bound%s" % (m.group(1), "′" if m.group(2) else ""),
                                            file=fn, dim=int(m.group(3)), idx=num(m.group(4)) if m.group(4) else num(m.group(5)[1:]),
                                            form="T-form" if m.group(5) else "TB-form")
    B = {}
    for i, v in raw.items():
        assert sig.get(i) == len(v) and sorted(v) == list(range(len(v))), (i, sig.get(i), sorted(v))
        B[i] = [v[k] for k in sorted(v)]
    return B, Thm


def scan_library_report(B, Thm) -> str:
    return ("库基 %d 个（维数分布 %s, 子句 %d 条）; 定理 %d 个（陈述形式 %s）; 下标集合相同: %s" % (
        len(B), dict(Counter(len(v) for v in B.values())), sum(len(v) for v in B.values()), len(Thm),
        dict(Counter(t["form"] for t in Thm.values())), sorted(B) == sorted(Thm)))
