#!/usr/bin/env python3
"""measure_closure.py — 闭包实测: 在 `agda --dependency-graph` 给出的模块依赖图上, 量九个新模块的传递闭包。

## 为什么要量
验收项「依赖闭包须包含被桥接的对象」不能靠读 import 行（import 行只说直接依赖, 不说传递闭包,
也不说桥接对象在闭包里是不是真的经核心桥到达）。这里用 Agda 自己输出的依赖图来量。

## 判据（写在跑之前; 本文件只实现, 不改判据）
  R1–R7  WitnessViaFrobenius（M4, 核心桥）的传递闭包包含它桥接的全部对象:
           RH.BSD_L3（t-rec）、Foundation.Eisenstein（Z[ω]）、RH.Witness（wt / ws）、RH.WeilRigidity（alpha-E1）、
           RingTheory.NewtonIdentity（M2）、RingTheory.DiscriminantMatch（M3）、RH.NoNormT0Even（pow3 / dub）
  R8     M4 的闭包不含域元素层: FieldTower.FrobeniusIter（M1）、GF27、GF9 —— 两层之间没有桥（规范禁止）
  R9     BoundaryFrobenius（M5）的闭包含 RH.NoNormT0Even、Foundation.Eisenstein、RingTheory.DiscriminantMatch
  R10    M5 的闭包不含 WitnessViaFrobenius（两条独立路线）、GF27、GF9
  R11    FrobeniusIter（M1）的闭包含 GF27、GF9
  R12    M1 的闭包不含 WitnessViaFrobenius、Foundation.Eisenstein、RH.WeilRigidity、RH.BSD_L3
  R13    NewtonIdentity（M2）的依赖里没有任何 Sovereign 模块 —— 牛顿恒等式是真在抽象交换环上做的, 不借任何库内具体环
  R14    DiscriminantMatch（M3）依赖里的 Sovereign 模块只有 Foundation.Eisenstein
  R15    BoundarySquare（M6）的闭包含 WitnessViaFrobenius（M4）、BoundaryFrobenius（M5）、DiscriminantMatch（M3）、
           Foundation.Gaussian（Z[i]）、Foundation.Eisenstein（Z[ω]）、RH.NoNormT0Even（pow3 / dub）、
           RH.NoNormT0General（pow3-pos 非零形, M6 的 bsq-pow3-suc 从它推出）
  R16    M6 的闭包不含域元素层: FrobeniusIter（M1）、GF27、GF9
         （R15 / R16 写在跑之前: M6 import 的六个模块里没有一个带域元素层——R8 / R10 实测 M4 / M5 不带,
           M3 只带 Eisenstein, NoNormT0Even 自包含, Gaussian 只带 stdlib。）
  R17    EigenPowerNorm（M7）闭包里的 Sovereign 模块恰好是 M4 的闭包（加它自己）——推广不引入新的库内依赖
         （写在跑之前: M7 import 的 M2 / M3 / M4 / BSD_L3 / WeilRigidity / NoNormT0Even 都已在 M4 的闭包里。）
  R18    FrobIterC4（M8, GF(9) 桥）的闭包含 FrobeniusIter（M1）、GF9、Algebra.GF9FrobeniusC4;
         闭包里的 Sovereign 模块全部 0 postulate / 0 条 REWRITE 规则
  R19    FrobIterBridge27（M9, 状态层干净桥）的闭包含 FrobeniusIter（M1）、GF27、Logic.State27、Logic.Transition27、
         Logic.TransInv27（st27-toGF-inj）; 不含 Logic.Group81; 闭包里的 Sovereign 模块全部 0 postulate / 0 条 REWRITE 规则
         （R18 / R19 写在跑之前: 静态 import 走查给 M8 = 6 个、M9 = 23 个 Sovereign 模块, 都是 0 / 0。）
  R20    两座桥都不接本征值层, 且是单向的: M8 / M9 的闭包不含 WitnessViaFrobenius / EigenPowerNorm / WeilRigidity / BSD_L3;
         M1 / M4 / M7 的闭包不含 M8 / M9
  （「依赖」= 闭包去掉根模块自己。2026-12-20 第一次跑时这两条按「闭包」字面写, 把根本身数了进去, 报了 FAIL;
    改的是判据的措辞, 不是依赖集合。）

图是模块级的: 「闭包里有 RH.Witness」说明 M4 import 了它, 不说明用到了其中哪个定理; 后者由检查件
CheckMethodChain.agda 的闭包见证（类型层）给出。

用法: python3 -I measure_closure.py [AGDA 路径]
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
AGDA = sys.argv[1] if len(sys.argv) > 1 else os.path.expanduser("~/.local/bin/agda")

M1 = "Sovereign.Algebra.FieldTower.FrobeniusIter"
M2 = "Sovereign.Algebra.RingTheory.NewtonIdentity"
M3 = "Sovereign.Algebra.RingTheory.DiscriminantMatch"
M4 = "Sovereign.Application.Problems.RH.WitnessViaFrobenius"
M5 = "Sovereign.Application.Problems.RH.BoundaryFrobenius"
M6 = "Sovereign.Application.Problems.RH.BoundarySquare"
M7 = "Sovereign.Application.Problems.RH.EigenPowerNorm"
M8 = "Sovereign.Algebra.FieldTower.FrobIterC4"
M9 = "Sovereign.Logic.FrobIterBridge27"
GAUSS = "Sovereign.Foundation.Gaussian"
N0G = "Sovereign.Application.Problems.RH.NoNormT0General"
BSD = "Sovereign.Application.Problems.BSD.BSD_L3"
EIS = "Sovereign.Foundation.Eisenstein"
WIT = "Sovereign.Application.Problems.RH.Witness"
WEIL = "Sovereign.Application.Problems.RH.WeilRigidity"
NONORM = "Sovereign.Application.Problems.RH.NoNormT0Even"
GF27 = "Sovereign.Algebra.FieldTower.GF27"
GF9 = "Sovereign.Algebra.FieldTower.GF9"
C4MOD = "Sovereign.Algebra.GF9FrobeniusC4"
S27 = "Sovereign.Logic.State27"
T27 = "Sovereign.Logic.Transition27"
TI27 = "Sovereign.Logic.TransInv27"
G81 = "Sovereign.Logic.Group81"

NODE = re.compile(r'^\s*(m\d+)\[label="([^"]+)"\];')
EDGE = re.compile(r"^\s*(m\d+)\s*->\s*(m\d+)")


def graph(root_mod):
    """跑一次 Agda, 解析 dot: 返回 (label -> set(label) 的直接依赖, 节点数, 边数, 墙钟秒)。"""
    path = os.path.join(ROOT, "src", *root_mod.split(".")) + ".agda"
    with tempfile.TemporaryDirectory() as d:
        dot = os.path.join(d, "g.dot")
        cmd = [AGDA, "+RTS", "-M6g", "-RTS", "--no-write-interfaces", "--dependency-graph=" + dot, path]
        t0 = time.time()
        r = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT, timeout=900)
        wall = time.time() - t0
        if r.returncode != 0 or not os.path.exists(dot):
            sys.stderr.write("Agda 失败 rc=%d:\n%s\n" % (r.returncode, (r.stdout + r.stderr)[-2000:]))
            raise SystemExit(2)
        lines = open(dot, encoding="utf-8").read().split("\n")
    lab = {}
    edges = []
    for ln in lines:
        m = NODE.match(ln)
        if m:
            lab[m.group(1)] = m.group(2)
            continue
        m = EDGE.match(ln)
        if m:
            edges.append((m.group(1), m.group(2)))
    if root_mod not in lab.values():
        raise SystemExit("依赖图里没有根模块 %s" % root_mod)
    succ = {v: set() for v in lab.values()}
    # 方向: Agda 的边是「依赖者 -> 被依赖者」; 用根模块有没有出边校验一次, 反了就掉头
    forward = any(lab[a] == root_mod for a, _ in edges)
    for a, b in edges:
        x, y = (lab[a], lab[b]) if forward else (lab[b], lab[a])
        succ.setdefault(x, set()).add(y)
    return succ, len(lab), len(edges), wall


def closure(succ, root):
    seen, todo = {root}, [root]
    while todo:
        v = todo.pop()
        for w in succ.get(v, ()):
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return seen



def unclean(mods):
    """闭包里带 postulate 或 REWRITE 规则的 Sovereign 模块（读源文件; 注释行不算）。"""
    bad = []
    for m in sorted(mods):
        p = os.path.join(ROOT, "src", *m.split(".")) + ".agda"
        code = "\n".join(l for l in open(p, encoding="utf-8").read().split("\n")
                         if not l.lstrip().startswith("--"))
        if re.search(r"(?m)^\s*postulate\b", code) or re.search(r"(?m)^\s*\{-#\s*REWRITE\b", code):
            bad.append(m)
    return bad


def main():
    res = {}
    for mod in (M1, M2, M3, M4, M5, M6, M7, M8, M9):
        succ, n, e, wall = graph(mod)
        res[mod] = closure(succ, mod)
        sov = sorted(v for v in res[mod] if v.startswith("Sovereign."))
        print("%-62s 节点 %4d  边 %4d  闭包 %4d  其中 Sovereign %2d（含自己）  墙钟 %4.1f s"
              % (mod, n, e, len(res[mod]), len(sov), wall))
        for v in sov:
            print("      " + v)
    c = res
    checks = [
        ("R1  M4 闭包含 BSD_L3（t-rec）", BSD in c[M4]),
        ("R2  M4 闭包含 Foundation.Eisenstein（Z[ω]）", EIS in c[M4]),
        ("R3  M4 闭包含 RH.Witness（wt / ws）", WIT in c[M4]),
        ("R4  M4 闭包含 RH.WeilRigidity（alpha-E1）", WEIL in c[M4]),
        ("R5  M4 闭包含 NewtonIdentity（M2）", M2 in c[M4]),
        ("R6  M4 闭包含 DiscriminantMatch（M3）", M3 in c[M4]),
        ("R7  M4 闭包含 RH.NoNormT0Even（pow3 / dub）", NONORM in c[M4]),
        ("R8  M4 闭包不含 FrobeniusIter / GF27 / GF9", all(v not in c[M4] for v in (M1, GF27, GF9))),
        ("R9  M5 闭包含 NoNormT0Even / Eisenstein / DiscriminantMatch", all(v in c[M5] for v in (NONORM, EIS, M3))),
        ("R10 M5 闭包不含 WitnessViaFrobenius / GF27 / GF9", all(v not in c[M5] for v in (M4, GF27, GF9))),
        ("R11 M1 闭包含 GF27 / GF9", all(v in c[M1] for v in (GF27, GF9))),
        ("R12 M1 闭包不含 WitnessViaFrobenius / Eisenstein / WeilRigidity / BSD_L3",
         all(v not in c[M1] for v in (M4, EIS, WEIL, BSD))),
        ("R13 M2 的依赖里没有 Sovereign 模块（真在抽象环上）",
         not any(v.startswith("Sovereign.") for v in c[M2] - {M2})),
        ("R14 M3 的依赖里的 Sovereign 模块只有 Eisenstein",
         sorted(v for v in c[M3] - {M3} if v.startswith("Sovereign.")) == [EIS]),
        ("R15 M6 闭包含 WitnessViaFrobenius / BoundaryFrobenius / DiscriminantMatch / Gaussian / Eisenstein / NoNormT0Even"
         " / NoNormT0General",
         all(v in c[M6] for v in (M4, M5, M3, GAUSS, EIS, NONORM, N0G))),
        ("R16 M6 闭包不含 FrobeniusIter / GF27 / GF9", all(v not in c[M6] for v in (M1, GF27, GF9))),
        ("R17 M7 闭包里的 Sovereign 模块 = M4 的闭包 + 自己（推广不引入新的库内依赖）",
         c[M7] - {M7} == c[M4]),
        ("R18 M8（GF(9) 桥）闭包含 FrobeniusIter / GF9 / GF9FrobeniusC4; 闭包里的 Sovereign 模块全部 0 postulate / 0 条 REWRITE 规则",
         all(v in c[M8] for v in (M1, GF9, C4MOD))
         and not unclean(v for v in c[M8] if v.startswith("Sovereign."))),
        ("R19 M9（状态层干净桥）闭包含 FrobeniusIter / GF27 / State27 / Transition27 / TransInv27, 不含 Group81;"
         " 闭包里的 Sovereign 模块全部 0 postulate / 0 条 REWRITE 规则",
         all(v in c[M9] for v in (M1, GF27, S27, T27, TI27)) and G81 not in c[M9]
         and not unclean(v for v in c[M9] if v.startswith("Sovereign."))),
        ("R20 两座桥不接本征值层且是单向的: M8 / M9 闭包不含 M4 / M7 / WeilRigidity / BSD_L3; M1 / M4 / M7 闭包不含 M8 / M9",
         all(v not in c[x] for x in (M8, M9) for v in (M4, M7, WEIL, BSD))
         and all(v not in c[x] for x in (M1, M4, M7) for v in (M8, M9))),
    ]
    bad = [name for name, ok in checks if not ok]
    for name, ok in checks:
        print("%s  %s" % ("OK  " if ok else "FAIL", name))
    print("CLOSURE_%s %d / %d" % ("ALL_HOLD" if not bad else "NOT_CLEAN", len(checks) - len(bad), len(checks)))
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.exit(main())
