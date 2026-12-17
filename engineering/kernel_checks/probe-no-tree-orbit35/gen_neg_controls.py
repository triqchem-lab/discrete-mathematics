#!/usr/bin/env python3
"""从 CheckOrbit35NoTree2.agda 机械生成负控制件（neg/ 目录）。

每份控制件 = 原文件 + 恰好一处篡改；每处替换都断言旧串恰好出现一次。
篡改的选择与预期由 neg_predict.py 的 Python 模拟给出（见各控制的说明）。

四份控制件与「跑之前定死」的判据（判定的实现在 run_neg_controls.py）：
  NegNoTree2Bound13     定理的界 12 → 13。预期 rc=42、恰一个 [UnequalTerms]、位置在定理的证明行。
  NegNoTree2NoLines     去掉 6 个直线型。预测：不完备（1,151 节点 / 630 叶，卡在 (8,7,6,5,4,3,2,1,1,0,0)）。
                        预期 rc=42、恰一个 error、位置在 rootHasTree 的定义上、NotInScope=0。
  NegNoTree2DropPlane0  跳过 0 号平面型。预测：立刻不完备（11 节点 / 0 叶）。预期同上。
  NegNoTree2RootEmpty   根的 13 个孩子全部直接给 nothing。预测：平凡不完备。预期同上。

用法：python3 -I gen_neg_controls.py
"""
from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "CheckOrbit35NoTree2.agda")
NEG = os.path.join(HERE, "neg")

MOD = "module CheckOrbit35NoTree2 where"

THM = "V₃₅-bound-no-tree2 : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₅) r → 12 ≤ r"

FINDLEAF_STEP = "findLeaf-step p b nothing = firstJust (orbit35AllFin 6) (tryLine p b) nothing"

FINDLEAF_SIG = "findLeaf : ∀ {j} (p : BPath 13 (suc j)) (b : ℕ) →"
FINDLEAF = "findLeaf p b = findLeaf-step p b (firstJust (orbit35AllFin 13) (tryPlane p b) nothing)"
SKIP_DEF = (
    "-- 【负控制篡改】跳过某个平面型：该型永不产生叶子\n"
    "skipPlane : ∀ {A : Set} (k : Fin 13) (i : Fin 13) → Maybe A → Maybe A\n"
    "skipPlane k i r with k ≟ i\n"
    "... | yes _ = nothing\n"
    "... | no _ = r\n"
    "\n"
)

ROOTKIDS = "rootKids = buildKids 12 rootP (λ i → buildChild 11 ε i refl (findLeaf (ε ▷ i) (suc (toℕ i))))"

CONTROLS = [
    {
        "name": "NegNoTree2Bound13",
        "note": (
            "篡改：定理的界 12 → 13（证明体不动）。\n"
            "目的：核对检查件钉住的确实是界 12，不是随便一个 ≤。\n"
            "预期：rc=42、恰一个 [UnequalTerms]、位置在 V₃₅-bound-no-tree2 的证明行。\n"
        ),
        "subs": [(THM, THM.replace("→ 12 ≤ r", "→ 13 ≤ r"))],
    },
    {
        "name": "NegNoTree2NoLines",
        "note": (
            "篡改：findLeaf 的回退扫描不再查 6 个直线型（直接 nothing）。\n"
            "Python 预测（neg_predict.py）：搜索不完备——1,151 节点 / 630 叶，卡在 (8,7,6,5,4,3,2,1,1,0,0)。\n"
            "预期：rc=42、恰一个 error、位置在 rootHasTree 的定义上、NotInScope=0。\n"
        ),
        "subs": [(FINDLEAF_STEP, "findLeaf-step p b nothing = nothing")],
    },
    {
        "name": "NegNoTree2DropPlane0",
        "note": (
            "篡改：平面扫描跳过 0 号平面型（该型永不产生叶子）。\n"
            "Python 预测（neg_predict.py）：立刻不完备——11 节点 / 0 叶，卡在 (0,0,0,0,0,0,0,0,0,0,0)。\n"
            "预期：rc=42、恰一个 error、位置在 rootHasTree 的定义上、NotInScope=0。\n"
        ),
        "subs": [
            (FINDLEAF_SIG, SKIP_DEF + FINDLEAF_SIG),
            (
                FINDLEAF,
                "findLeaf p b = findLeaf-step p b (firstJust (orbit35AllFin 13) "
                "(λ i → skipPlane fzero i (tryPlane p b i)) nothing)",
            ),
        ],
    },
    {
        "name": "NegNoTree2RootEmpty",
        "note": (
            "篡改：根的 13 个孩子全部直接给 nothing（不进搜索）。\n"
            "目的：最小对照——rootHasTree () 不是无条件被接受的。\n"
            "预期：rc=42、恰一个 error、位置在 rootHasTree 的定义上、NotInScope=0。\n"
        ),
        "subs": [(ROOTKIDS, "rootKids = buildKids 12 rootP (λ i → nothing)")],
    },
]


def main():
    src = open(SRC, encoding="utf-8").read()
    os.makedirs(NEG, exist_ok=True)
    for c in CONTROLS:
        text = src
        for old, new in c["subs"]:
            assert old != new, c["name"]
            n = text.count(old)
            assert n == 1, (c["name"], "旧串出现次数", n, old)
            text = text.replace(old, new)
        assert text.count(MOD) == 1, c["name"]
        header = (
            "module %s where\n\n" % c["name"]
            + "".join("-- " + line + "\n" if line else "--\n" for line in c["note"].rstrip("\n").split("\n"))
        )
        text = text.replace(MOD, header.rstrip("\n"))
        out = os.path.join(NEG, c["name"] + ".agda")
        open(out, "w", encoding="utf-8").write(text)
        print("写出 %s  (%d 字节, %d 处替换)" % (os.path.relpath(out, HERE), len(text.encode("utf-8")), len(c["subs"])))
    # 自检：每份控制件与原文件的差异行数应很小
    base = src.splitlines()
    for c in CONTROLS:
        other = open(os.path.join(NEG, c["name"] + ".agda"), encoding="utf-8").read().splitlines()
        added = [l for l in other if l not in base]
        removed = [l for l in base if l not in other]
        print("  %-24s 新增 %2d 行, 去掉 %d 行" % (c["name"], len(added), len(removed)))
    print("NEG_CONTROLS_GENERATED", len(CONTROLS))


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    main()
