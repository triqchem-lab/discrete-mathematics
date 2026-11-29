#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""挑战件的定义是否在库内有逐字相同的副本。

对挑战件 (只 import Mathlib 的自足陈述件) 里每个 def / inductive / structure / abbrev,
取其声明块正文 (去掉全部空白后), 在库内文本 (同样去空白) 里查找。
只读文本, 不执行任何下载内容。
用法: challenge_defs.py <挑战件> <库文本根目录>...
"""
import os
import re
import sys

challenge = sys.argv[1]
roots = sys.argv[2:]


def norm(s):
    return re.sub(r"\s+", "", s)


with open(challenge, encoding="utf-8") as fh:
    lines = fh.read().split("\n")

# 切块: 从声明行起到下一个顶层声明 / namespace / end / 注释块之前
starts = [i for i, l in enumerate(lines)
          if re.match(r"^(inductive|def|abbrev|structure|theorem|noncomputable def)\s", l)]
blocks = []
for k, i in enumerate(starts):
    j = i + 1
    while j < len(lines) and j not in starts and not re.match(r"^(namespace|end|open|section|noncomputable|import|/-|/--|\z)", lines[j]):
        j += 1
    body = "\n".join(lines[i:j]).rstrip()
    if not body.endswith("where") and re.match(r"^(theorem)\s", lines[i]):
        continue  # 挑战件的定理带 sorry, 不比较
    name = re.match(r"^(?:inductive|def|abbrev|structure|theorem|noncomputable def)\s+([^\s:({\[]+)", lines[i]).group(1)
    blocks.append((name, i + 1, body))

lib = []
for r in roots:
    for dp, _dn, fns in os.walk(r):
        for fn in fns:
            if fn.endswith(".lean") and os.path.abspath(os.path.join(dp, fn)) != os.path.abspath(challenge):
                with open(os.path.join(dp, fn), encoding="utf-8", errors="replace") as fh:
                    lib.append((os.path.join(dp, fn), norm(fh.read())))

print(f"挑战件 {challenge}: {len(blocks)} 个定义块; 库文本 {len(lib)} 个文件")
ok = 0
for name, ln, body in blocks:
    nb = norm(body)
    where = [f for f, t in lib if nb in t]
    status = "逐字相同" if where else "未找到逐字副本"
    if where:
        ok += 1
    print(f"  L{ln:<4d} {name:32s} {len(nb):5d}字符  {status}" + (f"  ×{len(where)}" if where else ""))
    if not where:
        print("        " + body[:300].replace("\n", "\n        "))
print(f"逐字相同 {ok}/{len(blocks)}")
