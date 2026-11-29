#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""MatrixExponent 子树盘点: 规模 / 模块标题 / 逃生口扫描 / 外部 import。
只读取文本, 不执行任何下载内容。用法: inventory.py <子树根目录>
"""
import os
import re
import sys
from collections import Counter, defaultdict

root = sys.argv[1]
files = []
for dp, _dn, fns in os.walk(root):
    for fn in fns:
        if fn.endswith(".lean"):
            files.append(os.path.join(dp, fn))
files.sort()

BANNED = [
    (r"\bsorry\b", "sorry"),
    (r"^axiom\s", "axiom"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\badmit\b", "admit(strategy)"),
    (r"\bsorryAx\b", "sorryAx"),
    (r"\bskipKernelTC\b", "skipKernelTC"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"@\[extern\]", "@[extern]"),
    (r"^\s*opaque\s", "opaque decl"),
    (r"\bset_option\s+maxHeartbeats", "maxHeartbeats"),
    (r"\bpartial\s+def\b", "partial def"),
    r"\bClassical\.choice\b",
]
BANNED = [b if isinstance(b, tuple) else (b, b) for b in BANNED]

per_dir = defaultdict(lambda: [0, 0])
total_lines = 0
hits = defaultdict(list)
ext_imports = Counter()
ext_files = defaultdict(set)
decl = Counter()
titles = {}
for f in files:
    rel = os.path.relpath(f, root)
    d = os.path.dirname(rel) or "(直属)"
    with open(f, encoding="utf-8", errors="replace") as fh:
        txt = fh.read()
    n = txt.count("\n") + 1
    total_lines += n
    per_dir[d][0] += 1
    per_dir[d][1] += n
    for pat, name in BANNED:
        for m in re.finditer(pat, txt, re.M):
            hits[name].append((rel, txt.count("\n", 0, m.start()) + 1))
    m = re.search(r"/-!\s*\n#\s*(.*?)\n", txt)
    titles[rel] = m.group(1).strip() if m else ""
    for m in re.finditer(r"^import\s+(\S+)", txt, re.M):
        mod = m.group(1)
        if mod.startswith("Mathlib") or mod == "Mathlib" or mod.startswith("OAI.LinearAlgebra.MatrixExponent"):
            continue
        if mod.startswith("OAI.LinearAlgebra.MatrixExponent"):
            continue
        ext_imports[mod] += 1
        ext_files[mod].add(rel)
    for m in re.finditer(r"^(?:private |protected |noncomputable |unsafe |@\[[^\]]*\] )*(theorem|lemma|def|structure|class|inductive|abbrev|instance)\s+([^\s:({\[]+)", txt, re.M):
        decl[m.group(1)] += 1

print(f"文件数 {len(files)}  总行数 {total_lines}")
print("\n== 各目录: 文件 / 行数 ==")
for d, (c, l) in sorted(per_dir.items(), key=lambda kv: -kv[1][1]):
    print(f"{l:7d}  {c:4d}  {d}")
print("\n== 声明计数 ==", dict(decl))
print("\n== 逃生口扫描 ==")
for _pat, name in BANNED:
    hs = hits.get(name, [])
    print(f"{name:16s} {len(hs)}")
    for rel, ln in hs[:12]:
        print(f"      {rel}:{ln}")
print("\n== 外部 (非 Mathlib, 非本子树) import: 模块 → 引用它的文件数 ==")
for mod, c in sorted(ext_imports.items()):
    print(f"{c:4d}  {mod}")
