#!/usr/bin/env python3
"""轨道 35 的桥接数据（校准步骤 1b）：把已编过的 19 条紧凑记录接成 NoTreeBuild.Build 要的型表形状。

来源（不重算任何数学）:
  13 个平面型  TensorRankLeaves3Heavy35DataGF3  planeA / planeHB / planeHyp / planeSel（每型 Sel 恰 1 条: planeSel i fzero = i）
   6 个直线型  Orbit35NoTreeLineData             lineA / lineHB / lineHyp / lineSel（每型 Sel 4 条, 值从该文件的子句里读）
tySelOk 的 247 条子句逐格发射, 每条都是内核对账 tySel i q ≡ orth? (tyE i) 3 (tyA i) (ω₃₅ q)。

两种写法:
  Entry35BridgeData      tySel 是布尔查表（正式; 生成器也用这种写法）
  probes/…DataMem        tySel 用 ≟ 做成员判定（对照探针, 用来量「查表」与「判定」的差价）

用法: python3 -I gen_bridge35.py [--check]
"""
from __future__ import annotations

import os
import re
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
import agdaparse as ap  # noqa: E402  读 Fin 字面量（按括号深度切参数）

O35 = os.path.join(ROOT, "engineering/kernel_checks/probe-no-tree-orbit35/Orbit35NoTreeLineData.agda")
OUT = os.path.join(HERE, "Entry35BridgeData.agda")
OUT_MEM = os.path.join(HERE, "probes", "Entry35BridgeDataMem.agda")

fin = ap.fin


def line_sel() -> list:
    """从 Orbit35NoTreeLineData.agda 读 lineSel k q = i（按括号深度切参数）"""
    txt = open(O35, encoding="utf-8").read()
    rows = {}
    for m in re.finditer(r"^lineSel (.+?) = (.+?)\s*$", txt, re.M):
        args = ap.split_args(m.group(1))
        assert len(args) == 2, m.group(0)
        k, q, i = ap.unfin(args[0]), ap.unfin(args[1]), ap.unfin(m.group(2))
        rows.setdefault(k, {})[q] = i
    assert sorted(rows) == list(range(6)) and all(sorted(v) == list(range(4)) for v in rows.values()), rows
    return [[rows[k][q] for q in range(4)] for k in range(6)]


def emit(sel_style: str, mod: str) -> str:
    ls = line_sel()
    L = []
    a = L.append
    a("{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}")
    a("")
    a("-- | %s — 轨道 35 的桥接数据（校准步骤 1b, 2026-12-17; 由 gen_bridge35.py 发射）。" % mod)
    a("-- 把已编过的 19 条紧凑记录（13 个平面型在 TensorRankLeaves3Heavy35DataGF3, 6 个直线型在 Orbit35NoTreeLineData）")
    a("-- 接成 NoTreeBuild.Build 要的型表形状, 用来在写生成器之前先回归通用构造器。")
    a("-- 型的编号: 0–12 是平面型（2 行泛函, Sel 1 条）, 13–18 是直线型（1 行泛函, Sel 4 条）。")
    a("-- tySelOk 的 247 条子句逐格发射, 每一条都是内核对账 Sel ≡ orth?。")
    a("-- 0 postulate / 0 REWRITE 规则 / 0 洞")
    a("module %s where" % mod)
    a("")
    a("open import Data.Nat using (ℕ; zero; suc; _≤_)")
    a("open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)")
    a("open import Data.Bool.Base using (Bool; true; false)")
    a("open import Relation.Binary.PropositionalEquality using (_≡_; refl)")
    a("open import Sovereign.Base.Trit using (Trit; T₀; _⊗_)")
    a("open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)")
    a("open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35DataGF3")
    a("open import Orbit35NoTreeLineData")
    a("open import NoTreeBuild using (orth?)")
    a("")
    if sel_style == "mem":
        a("open import Data.Fin.Properties using (_≟_)")
        a("open import Relation.Nullary using (Dec; yes; no)")
        a("")
        a("infixr 5 _∨_")
        a("")
        a("_∨_ : Bool → Bool → Bool")
        a("false ∨ b = b")
        a("true ∨ b = true")
        a("")
        a("isYes : ∀ {A : Set} → Dec A → Bool")
        a("isYes (yes _) = true")
        a("isYes (no _) = false")
        a("")
        a("mem : ∀ {N} (n : ℕ) → (Fin n → Fin N) → Fin N → Bool")
        a("mem zero Sel q = false")
        a("mem (suc n) Sel q = isYes (Sel fzero ≟ q) ∨ mem n (λ t → Sel (fsuc t)) q")
        a("")
    a("tyE : Fin 19 → ℕ")
    for i in range(19):
        a("tyE %s = %d" % (fin(i), 2 if i < 13 else 1))
    a("")
    a("tyA : ∀ i → Fin (tyE i) → Fin 3 → Trit")
    for i in range(19):
        a("tyA %s = %s" % (fin(i), "planeA %s" % fin(i) if i < 13 else "lineA %s" % fin(i - 13)))
    a("")
    a("tySel : Fin 19 → Fin 13 → Bool")
    if sel_style == "mem":
        for i in range(19):
            a("tySel %s q = %s" % (fin(i), "mem 1 (planeSel %s) q" % fin(i) if i < 13 else "mem 4 (lineSel %s) q" % fin(i - 13)))
    else:
        for i in range(19):
            sel = {i} if i < 13 else set(ls[i - 13])
            assert len(sel) == (1 if i < 13 else 4)
            for q in range(13):
                a("tySel %s %s = %s" % (fin(i), fin(q), "true" if q in sel else "false"))
    a("")
    a("-- 逐格对账: Sel 恰等于被 A 零化的候选（247 条, 内核归约核对）")
    a("tySelOk : ∀ i q → tySel i q ≡ orth? (tyE i) 3 (tyA i) (ω₃₅ q)")
    for i in range(19):
        for q in range(13):
            a("tySelOk %s %s = refl" % (fin(i), fin(q)))
    a("")
    a("tyHB : Fin 19 → ℕ")
    for i in range(19):
        a("tyHB %s = %s" % (fin(i), "planeHB %s" % fin(i) if i < 13 else "lineHB %s" % fin(i - 13)))
    a("")
    a("tyHyp : ∀ i {r} → RankLE (Fin (tyE i)) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → tyA i c k ⊗ T₃₅ k y z)) r → tyHB i ≤ r")
    for i in range(19):
        a("tyHyp %s = %s" % (fin(i), "planeHyp %s" % fin(i) if i < 13 else "lineHyp %s" % fin(i - 13)))
    a("")
    return "\n".join(L)


def main() -> None:
    t, m = emit("table", "Entry35BridgeData"), emit("mem", "Entry35BridgeDataMem")
    if "--check" in sys.argv:
        assert open(OUT, encoding="utf-8").read() == t, "正式桥接件与生成结果不一致"
        assert open(OUT_MEM, encoding="utf-8").read() == m, "对照探针件与生成结果不一致"
        print("GENERATED_FILES_REPRODUCIBLE", len(t.encode()), len(m.encode()))
        return
    os.makedirs(os.path.dirname(OUT_MEM), exist_ok=True)
    open(OUT, "w", encoding="utf-8").write(t)
    open(OUT_MEM, "w", encoding="utf-8").write(m)
    assert open(OUT, encoding="utf-8").read() == t and open(OUT_MEM, encoding="utf-8").read() == m
    print("WROTE", len(t.encode()), len(m.encode()))


if __name__ == "__main__":
    main()
