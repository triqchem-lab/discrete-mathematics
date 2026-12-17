#!/usr/bin/env python3
"""从 orbit35 的证书与现有 M55 数值重放生成 no-tree 原型的 6 条直线表。

生成的是按不同直线子空间去重的 A / candidate-selector 数据，不生成路径、mask、BT 节点或逐叶子证明。
`audit_masks.py` 先独立断言 2,663 片叶子的 mask / 路径都由共享 plane + line 表重建。
用法: python3 -I engineering/kernel_checks/probe-no-tree-orbit35/gen_no_tree_data.py [--check]
"""
from __future__ import annotations

import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "../../.."))
OUT = os.path.join(HERE, "Orbit35NoTreeLineData.agda")
sys.path.insert(0, HERE)
import audit_masks as audit  # noqa: E402


def fin(n: int) -> str:
    return "fzero" if n == 0 else "(fsuc " + fin(n - 1) + ")"


def line_ctor(n: int) -> str:
    if n == 0:
        return "fzero"
    return "(fsuc " + line_ctor(n - 1) + ")"


def trit(v: int) -> str:
    return ("T₀", "T₁", "T₂")[v]


def clause_line(l: int) -> str:
    return line_ctor(l)


def generate() -> str:
    # 先跑已核的 mask / 路径对照；失败则不发射 Agda 数据。
    audit.check()
    entry, _ = audit.load_entry()
    blocks = entry["blocks"]
    assert len(blocks) == 13 and [b["id"] for b in blocks] == list(range(13)), blocks
    line_by_key = {}
    for leaf in entry["leaves"]:
        if leaf["dim"] != 1:
            continue
        # 直线基向量只在整体非零标量下不同，使用 F₃ 规范代表合并。
        a = tuple(leaf["A"][0])
        first = next(i for i, x in enumerate(a) if x)
        scale = (0, 1, 2)[a[first]]
        inv = (0, 1, 2)[scale]
        key = tuple((x * inv) % 3 for x in a)
        W = entry["W"]
        sel = tuple(i for i, w in enumerate(W) if sum(x * y for x, y in zip(key, w)) % 3 == 0)
        row = {"A": key, "Sel": sel, "hb": leaf["hb"]}
        if key in line_by_key:
            assert line_by_key[key] == row, (key, line_by_key[key], row)
        line_by_key[key] = row
    lines = [line_by_key[k] for k in sorted(line_by_key)]
    assert len(lines) == 6, len(lines)
    assert all(x["hb"] == 9 for x in lines), [x["hb"] for x in lines]
    assert all(len(x["Sel"]) == 4 for x in lines), [x["Sel"] for x in lines]
    assert sum(leaf["dim"] == 1 for leaf in entry["leaves"]) == 559

    out = []
    a = out.append
    a("{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}")
    a("")
    a("-- | Orbit35 的直线叶子紧凑表（由 gen_no_tree_data.py 发射；不是叶子/树数据）。")
    a("-- 六个不同的一维子空间各存一个规范基向量与它正交的候选编号集合。")
    a("module Orbit35NoTreeLineData where")
    a("")
    a("open import Data.Nat using (ℕ; zero; suc; _≤_)")
    a("open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)")
    a("open import Relation.Binary.PropositionalEquality using (_≡_; refl)")
    a("open import Data.Product using (_×_; _,_)")
    a("open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊗_)")
    a("open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3 using (line-bound≡)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35DataGF3")
    a("")
    # Plane dispatch reuses the 13 block certificates from Data35; no per-leaf helper is emitted.
    a("planeA : Fin 13 → Fin 2 → Fin 3 → Trit")
    for block in blocks:
        a("planeA %s = A₃₅ₚ%d" % (fin(block["id"]), block["id"]))
    a("")
    a("planeHB : Fin 13 → ℕ")
    for block in blocks:
        a("planeHB %s = %s" % (fin(block["id"]), str(block["hb"])))
    a("")
    a("planeHyp : ∀ i {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (planeA i c k) ⊗ (T₃₅ k y z))) r → planeHB i ≤ r")
    for block in blocks:
        a("planeHyp %s = hyp₃₅ₚ%d" % (fin(block["id"]), block["id"]))
    a("")
    a("planeSel : Fin 13 → Fin 1 → Fin 13")
    a("planeSel i fzero = i")
    a("")
    a("planeOrth : ∀ i s c → sumFin (λ k → (planeA i c k) ⊗ (ω₃₅ (planeSel i s) k)) ≡ T₀")
    for block in blocks:
        i = block["id"]
        for c in range(2):
            if i < 10:
                c_lit = fin(c)
                a("planeOrth %s fzero %s = o₃₅ₚ%d %s %s (fzero , refl)" % (fin(i), c_lit, i, c_lit, fin(i)))
            else:
                a("planeOrth %s fzero %s = refl" % (fin(i), fin(c)))
    a("")
    a("lineA : Fin 6 → Fin 1 → Fin 3 → Trit")
    for l, row in enumerate(lines):
        a("lineA %s fzero = vec₃ %s" % (line_ctor(l), " ".join(trit(x) for x in row["A"])))
    a("")
    # lineA uses vec₃, which is intentionally imported directly from its defining module.
    a("lineSel : Fin 6 → Fin 4 → Fin 13")
    for l, row in enumerate(lines):
        for q, idx in enumerate(row["Sel"]):
            a("lineSel %s %s = %s" % (line_ctor(l), fin(q), fin(idx)))
    a("")
    a("lineHB : Fin 6 → ℕ")
    for l, row in enumerate(lines):
        a("lineHB %s = %s" % (line_ctor(l), str(row["hb"])))
    a("")
    a("lineOrth : ∀ l q → sumFin (λ k → (lineA l fzero k) ⊗ (ω₃₅ (lineSel l q) k)) ≡ T₀")
    for l in range(6):
        for q in range(4):
            a("lineOrth %s %s = refl" % (line_ctor(l), fin(q)))
    a("")
    a("lineHyp : ∀ l {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (lineA l c k) ⊗ (T₃₅ k y z))) r → lineHB l ≤ r")
    for l in range(6):
        a("lineHyp %s = line-bound≡ B₃₅ (lineA %s) 9 refl" % (line_ctor(l), line_ctor(l)))
    a("")
    return "\n".join(out) + "\n"


def main() -> None:
    text = generate()
    if "--check" in sys.argv:
        old = open(OUT, encoding="utf-8").read()
        assert old == text, "generated line table differs"
        print("GENERATED_FILE_REPRODUCIBLE", len(text.encode("utf-8")), "bytes")
        return
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(text)
    assert open(OUT, encoding="utf-8").read() == text
    print("WROTE", OUT, len(text.encode("utf-8")), "bytes")


if __name__ == "__main__":
    main()
