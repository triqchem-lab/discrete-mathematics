#!/usr/bin/env python3
"""程序生成 Sovereign.Logic.TransTable27（27×27 转移判定表，729 项）。

表项 (i,j) 为 true ⇔ Trans27 (st27-decode i) (st27-decode j)，
索引 i = 9*a + 3*b + c 对应 State27 (a,b,c)。
用法：
  python3 -I engineering/kernel_checks/gen_trans_table27.py
  python3 -I engineering/kernel_checks/gen_trans_table27.py --check
"""
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "../.."))
OUT = os.path.join(ROOT, "src/Sovereign/Logic/TransTable27.agda")

STATES = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]


def fro(s):
    a, b, c = s
    return ((a + 2 * b + c) % 3, (b + c) % 3, c)


def step(s, j):
    v = list(s)
    v[j] = (v[j] + 1) % 3
    return tuple(v)


def trans(s, t):
    return t in {s, fro(s), step(s, 0), step(s, 1), step(s, 2)}


def finpat(n):
    return "fzero" if n == 0 else "(fsuc " + finpat(n - 1) + ")"


def emit():
    rows = []
    for s in STATES:
        row = [trans(s, t) for t in STATES]
        rows.append("    (" + " ∷ ".join("true" if x else "false" for x in row) + " ∷ [])")
    table = "  " + " ∷\n  ".join(rows[:-1]) + " ∷\n  " + rows[-1] + " ∷ []"
    clauses = []
    for i in range(27):
        for j in range(27):
            clauses.append(
                "transTable27-lookup-eq-chk %s %s = refl" % (finpat(i), finpat(j))
            )
    return TEMPLATE.replace("{table}", table).replace("{clauses}", "\n".join(clauses))


TEMPLATE = r'''{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.TransTable27
-- 27×27 判定表（由生成器发射，不手写 729 项）。
-- 行/列索引按 State27 的线性索引 Fin 27 排列：index = 9*x + 3*y + z。
-- 表项 true ⇔ Trans27 (st27-decode i) (st27-decode j)。
-- 生成器：engineering/kernel_checks/gen_trans_table27.py
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.TransTable27 where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool using (Bool; true; false; not)
open import Data.Vec using (Vec; []; _∷_; lookup; updateAt)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; contradiction)
open import Relation.Nullary.Decidable.Core using () renaming (isYes to isYesCore)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Sovereign.Logic.State27
  using (State27; st27-code; st27-decode)
open import Sovereign.Logic.Decidable27 using (lookupAt27)
open import Sovereign.Logic.Transition27 using (Trans27; decTrans27)

--------------------------------------------------------------------------------
-- 1. 729 项表（程序生成）
--------------------------------------------------------------------------------

transTable27 : Vec (Vec Bool 27) 27
transTable27 =
{table}

--------------------------------------------------------------------------------
-- 2. 表项与 decTrans27 一致（每个具体 i,j 由内核归约核对）
--------------------------------------------------------------------------------

transTable27-lookup-eq-chk : ∀ (i j : Fin 27) →
  lookup (lookup transTable27 i) j ≡
  isYesCore (decTrans27 (st27-decode i) (st27-decode j))
{clauses}

--------------------------------------------------------------------------------
-- 3. 面向 State27 的逐对判定与负控制接口
--------------------------------------------------------------------------------

bool-false-true : false ≡ true → ⊥
bool-false-true ()

bool-true-false : true ≡ false → ⊥
bool-true-false ()

isYes-true-rel : ∀ {s t : State27} →
  isYesCore (decTrans27 s t) ≡ true → Trans27 s t
isYes-true-rel {s} {t} h with decTrans27 s t
... | yes p = p
... | no ¬p = ⊥-elim (bool-false-true h)

isYes-false-nrel : ∀ {s t : State27} →
  isYesCore (decTrans27 s t) ≡ false → Trans27 s t → ⊥
isYes-false-nrel {s} {t} h rel with decTrans27 s t
... | yes p = ⊥-elim (bool-true-false h)
... | no ¬p = ¬p rel

-- 负控制：翻转 (0,0,0)→(0,0,0) 的表项后，该格不再与关系一致。
flippedTransTable27 : Vec (Vec Bool 27) 27
flippedTransTable27 =
  updateAt transTable27 fzero (λ row → updateAt row fzero not)

flipped-table-correctness-fails :
  lookupAt27 flippedTransTable27 (st27-decode fzero) (st27-decode fzero) ≡ false
flipped-table-correctness-fails = refl

flipped-table-not-relation :
  lookupAt27 flippedTransTable27 (st27-decode fzero) (st27-decode fzero) ≡ true → ⊥
flipped-table-not-relation e = bool-false-true e
'''


def main():
    text = emit()
    if "--check" in sys.argv:
        old = open(OUT, encoding="utf-8").read()
        assert old == text, "TransTable27.agda differs from generator output"
        print("TRANS_TABLE27_REPRODUCIBLE", len(text.encode("utf-8")), "bytes")
        return
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(text)
    assert open(OUT, encoding="utf-8").read() == text
    print("WROTE", OUT, len(text.encode("utf-8")), "bytes")


if __name__ == "__main__":
    main()
