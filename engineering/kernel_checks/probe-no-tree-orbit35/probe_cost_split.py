#!/usr/bin/env python3
"""把 CheckOrbit35NoTree2 的编译时间拆开量：构造器检查 / 搜索的头求值 / 荒谬子句。

动机：通过的那次比闭包基线多约 22 秒，我把它读成「搜索求值」；但负控制「去掉直线型」访问了 1,151 个节点，
只比基线多 0.5 秒——与「每节点约 6 毫秒」矛盾。那 22 秒到底花在哪，要量，不能推。

三份探针都从 CheckOrbit35NoTree2.agda 机械截取（截到 rootBuild 的定义为止），再各接一段：
  A  ProbeNoTree2Build    什么也不接——只量「闭包 + 全部定义的类型检查」。
  B  ProbeNoTree2Head     接 headTag / rootHead / rootHead-≡ = refl——强制把 rootBuild 的头求出来，
                          不经过荒谬子句。B − A 才是「搜索的头求值」的代价。
  C  ProbeNoTree2Absurd   接 rootHasTree ()——量「头求值 + 荒谬子句的空性检查」。C − B 是空性检查的代价。
通过的那次（25.2 秒）再减去 C，剩的是 getTree / tree / 最终定理的代价。

用法：python3 -I probe_cost_split.py [AGDA 路径]
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
SRC = os.path.join(HERE, "CheckOrbit35NoTree2.agda")
PROBES = os.path.join(HERE, "probes")
LOGS = os.path.join(HERE, "logs")
AGDA = sys.argv[1] if len(sys.argv) > 1 else os.path.expanduser("~/.local/bin/agda")

CUT = "rootBuild = rootBuild-step rootKids"
MOD = "module CheckOrbit35NoTree2 where"

HEAD = """
--------------------------------------------------------------------------------
-- 【探针】强制把 rootBuild 的头求出来（不经荒谬子句）
--------------------------------------------------------------------------------

headTag : ∀ {A : Set} → Maybe A → ℕ
headTag (just _) = 1
headTag nothing = 0

rootHead : ℕ
rootHead = headTag rootBuild

rootHead-≡ : rootHead ≡ 1
rootHead-≡ = refl
"""

ABSURD = """
--------------------------------------------------------------------------------
-- 【探针】只到荒谬子句为止
--------------------------------------------------------------------------------

rootHasTree : rootBuild ≢ nothing
rootHasTree ()
"""

ALT = """
--------------------------------------------------------------------------------
-- 【探针】另一种写法：不在大项上写荒谬子句，先用 cong headTag 把矛盾化到小闭类型 1 ≡ 0 上
--------------------------------------------------------------------------------

headTag : ∀ {A : Set} → Maybe A → ℕ
headTag (just _) = 1
headTag nothing = 0

one≢zero : 1 ≡ 0 → ⊥
one≢zero ()

rootHasTree′ : rootBuild ≢ nothing
rootHasTree′ e = one≢zero (cong headTag e)
"""

PROBE_LIST = [
    ("A", "ProbeNoTree2Build", ""),
    ("B", "ProbeNoTree2Head", HEAD),
    ("C", "ProbeNoTree2Absurd", ABSURD),
    ("D", "ProbeNoTree2Alt", ALT),
]


def main():
    src = open(SRC, encoding="utf-8").read()
    assert src.count(CUT) == 1 and src.count(MOD) == 1
    base = src[: src.index(CUT) + len(CUT)] + "\n"
    os.makedirs(PROBES, exist_ok=True)
    rows = []
    for tag, name, tail in PROBE_LIST:
        f = os.path.join(PROBES, name + ".agda")
        open(f, "w", encoding="utf-8").write(base.replace(MOD, "module %s where" % name) + tail)
        cmd = ["/usr/bin/time", "-l", AGDA, "+RTS", "-M6g", "-RTS", "--no-write-interfaces",
               "-i", "src", "-i", HERE, "-i", PROBES, f]
        t0 = time.time()
        r = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT, timeout=900)
        wall = time.time() - t0
        open(os.path.join(LOGS, "probe-cost-%s.log" % name), "w").write(
            r.stdout + "\n--- stderr (time -l) ---\n" + r.stderr)
        m = re.search(r"(\d+)\s+maximum resident set size", r.stderr)
        rss = int(m.group(1)) / 2 ** 30 if m else float("nan")
        e = re.search(r"^.*: error: .*$", r.stdout, re.M)
        rows.append((tag, name, r.returncode, wall, rss))
        print("%s  %-20s rc=%d  墙钟 %5.1f s  峰值 %.2f GiB%s"
              % (tag, name, r.returncode, wall, rss, ("  | " + e.group(0)[-110:]) if e else ""))
    t = {tag: wall for tag, _, _, wall, _ in rows}
    ok = all(rc == 0 for _, _, rc, _, _ in rows)
    print()
    if ok:
        print("拆分（墙钟，秒）:")
        print("  A  闭包 + 全部定义的类型检查           %6.1f" % t["A"])
        print("  B − A  搜索的头求值（到 refl）          %6.1f" % (t["B"] - t["A"]))
        print("  C − B  荒谬子句的空性检查               %6.1f" % (t["C"] - t["B"]))
        print("  C  到荒谬子句为止的合计                 %6.1f" % t["C"])
        print("  D      另一种写法（化到小闭类型再写荒谬子句）%4.1f   D − B = %.1f" % (t["D"], t["D"] - t["B"]))
    else:
        print("有探针 rc≠0——上面的差值不是读数，先看日志")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.exit(main())
