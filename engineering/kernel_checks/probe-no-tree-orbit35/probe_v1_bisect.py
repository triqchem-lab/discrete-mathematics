#!/usr/bin/env python3
"""对 12-15 版（CheckOrbit35NoTree，with 重型）做与 probe_cost_split.py 相同的三段二分。

动机：v1 在 2 GB 堆上爆掉（累计分配 64.95 GB / 15 秒），我一直把原因归于「递归脊柱上的 with」，
但从没二分过它死在哪一段。今天在 v3 上量到：大头可以是荒谬子句的空性检查而不是搜索求值。
所以在 v1 上量：爆堆发生在 B（搜索的头求值）还是 C（空性检查）？

  VA  ProbeV1Build     v1 截到 rootBuild 的定义为止——只做类型检查
  VB  ProbeV1Head      接 headTag / rootHead / rootHead-≡ = refl——强制求 rootBuild 的头
  VC  ProbeV1Absurd    接 rootHasTree ()
堆上限沿用 12-15 的 2 GB（让失控的段自己死掉），每份 300 秒上限。

用法：python3 -I probe_v1_bisect.py [AGDA 路径]
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
SRC = os.path.join(HERE, "CheckOrbit35NoTree.agda")
PROBES = os.path.join(HERE, "probes")
LOGS = os.path.join(HERE, "logs")
# 可选：命令行里以 V 开头的参数是探针标签，只跑这些；其余第一个参数是 AGDA 路径
ONLY = [a for a in sys.argv[1:] if a.startswith("V")]
_ARGS = [a for a in sys.argv[1:] if a not in ONLY]
AGDA = _ARGS[0] if _ARGS else os.path.expanduser("~/.local/bin/agda")

CUT = "... | just ks = just (node (s≤s (s≤s z≤n)) (λ i h → kids-tab 12 rootP ks i))"
MOD = "module CheckOrbit35NoTree where"

HEAD = """
headTag : ∀ {A : Set} → Maybe A → ℕ
headTag (just _) = 1
headTag nothing = 0

rootHead : ℕ
rootHead = headTag rootBuild

rootHead-≡ : rootHead ≡ 1
rootHead-≡ = refl
"""

ABSURD = """
rootHasTree : rootBuild ≢ nothing
rootHasTree ()
"""

# 两道更早的切口：findLeaf 的末行（叶子分类层为止）、childBT 的末行（含 buildKids，不含 buildChild）
CUT_LEAVES = "... | nothing = firstJustWith (orbit35AllFin 6) (tryLine p b)"
CUT_KIDS = "  (suc j) (p ▷ (emb i q)) (suc (toℕ (emb i q)))"

CUT_CHILD = "| just ks = just (upto (node-height h) ks)"
CUT_ROOTKIDS = "rootKids = buildKids 12 rootP (λ i → buildChild 11 ε i refl)"

ROOT_NO_WITH = """
rootBuild-step : Maybe (kids 12 rootP) → Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13)
rootBuild-step nothing = nothing
rootBuild-step (just ks) = just (node (s≤s (s≤s z≤n)) (λ i h → kids-tab 12 rootP ks i))

rootBuild : Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13)
rootBuild = rootBuild-step rootKids
"""

ROOT_WITH = """
rootBuild : Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13)
rootBuild with rootKids
... | nothing = nothing
... | just ks = just (node (s≤s (s≤s z≤n)) (λ i h → kids-tab 12 rootP ks i))
"""

PROBE_LIST = [
    ("VA1", "ProbeV1Leaves", CUT_LEAVES, ""),
    ("VA2", "ProbeV1Kids", CUT_KIDS, ""),
    ("VA3", "ProbeV1Child", CUT_CHILD, ""),
    ("VA4", "ProbeV1RootKids", CUT_ROOTKIDS, ""),
    ("VA5", "ProbeV1RootNoWith", CUT_ROOTKIDS, ROOT_NO_WITH),
    ("VA6", "ProbeV1RootWith", CUT_ROOTKIDS, ROOT_WITH),
    # 只修根部、其余 with 全保留，再强制求头：v1 脊柱上的 with 对「求值」本身碍不碍事
    ("VA7", "ProbeV1RootNoWithHead", CUT_ROOTKIDS, ROOT_NO_WITH + HEAD),
    ("VA", "ProbeV1Build", CUT, ""),
    ("VB", "ProbeV1Head", CUT, HEAD),
    ("VC", "ProbeV1Absurd", CUT, ABSURD),
    # v1 全文、只把根部那四行 with 换掉，连荒谬子句与定理一起跑到底
    ("VA8", "ProbeV1RootFixFull", None, ""),
]

WITH_BLOCK = (
    "rootBuild : Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13)\n"
    "rootBuild with rootKids\n"
    "... | nothing = nothing\n"
    "... | just ks = just (node (s≤s (s≤s z≤n)) (λ i h → kids-tab 12 rootP ks i))\n"
)


def main():
    src = open(SRC, encoding="utf-8").read()
    assert src.count(CUT) == 1 and src.count(MOD) == 1
    os.makedirs(PROBES, exist_ok=True)
    for tag, name, cut, tail in PROBE_LIST:
        if ONLY and tag not in ONLY:
            continue
        if cut is None:
            assert src.count(WITH_BLOCK) == 1, src.count(WITH_BLOCK)
            base = src.replace(WITH_BLOCK, ROOT_NO_WITH.lstrip("\n"))
        else:
            assert src.count(cut) == 1, (name, src.count(cut))
            base = src[: src.index(cut) + len(cut)] + "\n"
        f = os.path.join(PROBES, name + ".agda")
        open(f, "w", encoding="utf-8").write(base.replace(MOD, "module %s where" % name) + tail)
        # VA7 / VA8 是与 v3 的对照，堆上限与 v3 的探针一致（6 GB）；其余沿用 12-15 的 2 GB
        cmd = ["/usr/bin/time", "-l", AGDA, "+RTS", "-M6G" if tag in ("VA7", "VA8") else "-M2G", "-RTS",
               "--no-write-interfaces", "-i", "src", "-i", HERE, "-i", PROBES, f]
        t0 = time.time()
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT, timeout=300)
            wall = time.time() - t0
            out, err = r.stdout, r.stderr
            open(os.path.join(LOGS, "probe-v1-%s.log" % name), "w").write(
                out + "\n--- stderr (time -l) ---\n" + err)
            m = re.search(r"(\d+)\s+maximum resident set size", err)
            rss = int(m.group(1)) / 2 ** 30 if m else float("nan")
            heap = "heap exhausted" if "Heap exhausted" in err or "heap overflow" in err else ""
            e = re.search(r"^.*: error: .*$", out, re.M)
            print("%s  %-16s rc=%d  墙钟 %6.1f s  峰值 %.2f GiB  %s%s"
                  % (tag, name, r.returncode, wall, rss, heap, ("  | " + e.group(0)[-90:]) if e else ""))
        except subprocess.TimeoutExpired:
            print("%s  %-16s 超过 300 秒上限（未在 2 GB 堆内结束）" % (tag, name))
    return 0


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.exit(main())
