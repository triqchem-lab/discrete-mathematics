#!/usr/bin/env python3
"""把 CheckEntry35Bridge 的编译时间拆开量（校准步骤 1b: 通用构造器比手写件慢 3 倍, 先定位到段）。

八份探针都从同一份前缀逐段加长（一次只加一段）:
  T0  闭包 + 数据模块的类型检查（含 247 条 tySelOk 对账）, 不实例化 Build
  A   + 模块实例 module B35 = NoTreeBuild.Build … / open B35, 以及零参闭定义 root = rootBuild（不强制求值）
  B   + headTag root ≡ 1（refl）              —— 搜索的头求值
  B2  + root 再提一次                          —— 查「零参闭定义的求值被缓存」
  B3  + 直接再提一次 rootBuild（不经 root）    —— 与 B2 成对: 模块参数化的函数应用是否每次重算
  C   + rootHasTree ()（对 root）              —— 荒谬子句的空性检查
  D   + tree / 定理
  E   + stats 对账（statsOf tree ≡ ⟨3789, 2663, 11⟩, refl）—— 一趟读数

对照: 手写件 CheckOrbit35NoTree2 的读数是 A 4.2 / B−A ≈ 7.3 / C−B ≈ 16 / 全文 26.2 秒, 峰值 1.05 GiB。

用法: python3 -I probe_cost_split.py [AGDA 路径] [table|mem|all]
  table = 正式桥接件（tySel 布尔查表）; mem = probes/Entry35BridgeDataMem（tySel 用 ≟ 判定）
探针与日志写在 probes/ 与 logs/ 下。一次只跑一个 Agda 进程。
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
O35 = os.path.join(ROOT, "engineering/kernel_checks/probe-no-tree-orbit35")
PROBES = os.path.join(HERE, "probes")
LOGS = os.path.join(HERE, "logs")
AGDA = sys.argv[1] if len(sys.argv) > 1 else os.path.expanduser("~/.local/bin/agda")
WHICH = sys.argv[2] if len(sys.argv) > 2 else "table"

HEAD = """
--------------------------------------------------------------------------------
-- 【探针 B】强制把 rootBuild 的头求出来（不经荒谬子句）
--------------------------------------------------------------------------------

headTag : ∀ {A : Set} → Maybe A → ℕ
headTag (just _) = 1
headTag nothing = 0

rootHead-≡ : headTag root ≡ 1
rootHead-≡ = refl
"""

SEGMENTS = [
    ("T0", "闭包 + 数据模块的类型检查", ""),
    ("A", "+ 模块实例与零参闭定义 root（不强制求值）", "module B35 = NoTreeBuild.Build 12 10 3 ω₃₅ (Pos 3) (Out 3) T₃₅ 19 tyE tyA tySel tySelOk tyHB tyHyp\nopen B35\n\nroot : Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13)\nroot = rootBuild\n"),
    ("B", "+ 搜索的头求值（经 root）", HEAD),
    ("B2", "+ root 再提一次（查缓存）", "\nrootHead-≡₂ : headTag root ≡ 1\nrootHead-≡₂ = refl\n"),
    ("B3", "+ 直接再提一次 rootBuild（查缓存）", "\nrootHead-≡₃ : headTag rootBuild ≡ 1\nrootHead-≡₃ = refl\n"),
    ("C", "+ 荒谬子句的空性检查", "\nrootHasTree : root ≢ nothing\nrootHasTree ()\n"),
    ("D", "+ tree / 定理", """
tree₃₅-gen : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13
tree₃₅-gen = getTree root rootHasTree

V₃₅-bound-gen : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₅) r → 12 ≤ r
V₃₅-bound-gen r ρ = boundOf tree₃₅-gen cov₃₅ r (rank-ix B₃₅ ρ)
"""),
    ("E", "+ stats 对账", "\nstats₃₅ : statsOf tree₃₅-gen ≡ ⟨ 3789 , 2663 , 11 ⟩\nstats₃₅ = refl\n"),
]

VARIANTS = {"table": "Entry35BridgeData", "mem": "Entry35BridgeDataMem"}


def probe_text(mod: str, data: str, k: int) -> str:
    L = ["{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}", "",
         "-- | 【探针】CheckEntry35Bridge 截到第 %d 段（%s）为止; 由 probe_cost_split.py 生成, 不入库。" % (k, SEGMENTS[k][1]),
         "module %s where" % mod,
         "open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s)",
         "open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)",
         "open import Data.Maybe using (Maybe; just; nothing)",
         "open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)",
         "open import Sovereign.Base.Trit using (Trit)",
         "open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)",
         "open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)",
         "open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)",
         "open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3 using (rank-ix)",
         "open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3 using (BT; ε)",
         "open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35DataGF3",
         "open import NoTreeBuild",
         "open import %s" % data, ""]
    for j in range(k + 1):
        L.append(SEGMENTS[j][2])
    return "\n".join(L) + "\n"


def run(variant: str) -> int:
    data = VARIANTS[variant]
    os.makedirs(PROBES, exist_ok=True)
    os.makedirs(LOGS, exist_ok=True)
    rows = []
    for k, (tag, _, _) in enumerate(SEGMENTS):
        name = "ProbeBridge35%s_%s" % (variant.capitalize(), tag)
        f = os.path.join(PROBES, name + ".agda")
        open(f, "w", encoding="utf-8").write(probe_text(name, data, k))
        cmd = ["/usr/bin/time", "-l", AGDA, "+RTS", "-M6g", "-RTS", "--no-write-interfaces",
               "-i", "src", "-i", HERE, "-i", PROBES, "-i", O35, f]
        t0 = time.time()
        r = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT, timeout=1800)
        wall = time.time() - t0
        open(os.path.join(LOGS, "probe-bridge35-%s-%s.log" % (variant, tag)), "w").write(
            r.stdout + "\n--- stderr (time -l) ---\n" + r.stderr)
        m = re.search(r"(\d+)\s+maximum resident set size", r.stderr)
        rss = int(m.group(1)) / 2 ** 30 if m else float("nan")
        e = re.search(r"^.*: error: .*$", r.stdout, re.M)
        rows.append((tag, r.returncode, wall, rss))
        print("%s  %s  rc=%d  墙钟 %6.1f s  峰值 %.2f GiB%s" % (
            tag, SEGMENTS[k][1], r.returncode, wall, rss, ("  | " + e.group(0)[-120:]) if e else ""), flush=True)
        if r.returncode != 0:
            print("  这一段 rc≠0: 后面的段不再跑（差值没有意义）", flush=True)
            break
    print()
    ok = all(rc == 0 for _, rc, _, _ in rows)
    if ok:
        w = [x[2] for x in rows]
        print("拆分（墙钟, 秒）—— 变体 %s（%s）:" % (variant, data))
        print("  T0  闭包 + 数据模块的类型检查        %6.1f" % w[0])
        print("  A − T0  模块实例与 root 定义         %6.1f" % (w[1] - w[0]))
        print("  B − A   搜索的头求值                 %6.1f   （手写件 ≈ 7.3）" % (w[2] - w[1]))
        print("  B2 − B  root 再提一次                %6.1f   （≈ 0 ⟹ 零参闭定义的求值被缓存）" % (w[3] - w[2]))
        print("  B3 − B2 直接再提一次 rootBuild       %6.1f   （≈ B − A ⟹ 模块参数化的应用每次重算）" % (w[4] - w[3]))
        print("  C − B3  荒谬子句的空性检查           %6.1f   （手写件 ≈ 16）" % (w[5] - w[4]))
        print("  D − C   tree / 定理                  %6.1f" % (w[6] - w[5]))
        print("  E − D   stats 对账                   %6.1f" % (w[7] - w[6]))
        print("  E       全长                         %6.1f   （手写件全文 26.2）" % w[7])
    else:
        print("有探针 rc≠0——上面的差值不是读数, 先看日志")
    return 0 if ok else 1


def main() -> int:
    rc = 0
    for v in (["table", "mem"] if WHICH == "all" else [WHICH]):
        assert v in VARIANTS, v
        rc |= run(v)
    return rc


if __name__ == "__main__":
    sys.exit(main())
