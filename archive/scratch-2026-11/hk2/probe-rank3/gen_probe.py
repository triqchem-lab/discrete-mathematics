#!/usr/bin/env python3
# 生成探针 ProbeDet.agda: 检验 TritSolver 能否直接证 det₃(秩一 + 秩一) ≡ 0（12 变量）
import sys
out = sys.argv[1]
SUB = "₀₁₂₃₄₅₆₇₈₉"
def sub(k):
    return "".join(SUB[int(ch)] for ch in str(k))

def det_lhs(E):
    def t(a, b, c):
        # 每个项本身是乘积, 必须各自带括号: (a ⊗ e) ⊗ i
        return "((%s) :* (%s)) :* (%s)" % (E(*a), E(*b), E(*c))
    P = [t((0, 0), (1, 1), (2, 2)), t((0, 1), (1, 2), (2, 0)), t((0, 2), (1, 0), (2, 1))]
    Q = [t((0, 2), (1, 1), (2, 0)), t((0, 1), (1, 0), (2, 2)), t((0, 0), (1, 2), (2, 1))]
    return "((%s :+ %s) :+ %s) :+ :- ((%s :+ %s) :+ %s)" % tuple(P + Q)

def E_rank1(r, c):
    return "x%s :* x%s" % (sub(r + 1), sub(3 + c + 1))

def E_sum2(r, c):
    return "(x%s :* x%s) :+ (x%s :* x%s)" % (sub(r + 1), sub(7 + c), sub(4 + r), sub(10 + c))

I = ["i₀", "i₁", "i₂"]
src = r'''{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module ProbeDet where

open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (oneIf)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)

i₀ i₁ i₂ : Fin 3
i₀ = fzero
i₁ = fsuc fzero
i₂ = fsuc (fsuc fzero)

det₉ : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit
det₉ a b c d e f g h i =
  ((((a ⊗ e) ⊗ i) ⊕ ((b ⊗ f) ⊗ g)) ⊕ ((c ⊗ d) ⊗ h)) ⊕
  negate ((((c ⊗ e) ⊗ g) ⊕ ((b ⊗ d) ⊗ i)) ⊕ ((a ⊗ f) ⊗ h))

det₃ : (Fin 3 → Fin 3 → Trit) → Trit
det₃ A = det₉ (A i₀ i₀) (A i₀ i₁) (A i₀ i₂) (A i₁ i₀) (A i₁ i₁) (A i₁ i₂) (A i₂ i₀) (A i₂ i₁) (A i₂ i₂)

-- 冒烟: 单位阵的行列式为 T₁（内核计算）
det₃-oneIf : det₃ oneIf ≡ T₁
det₃-oneIf = refl

-- 秩一矩阵的行列式为零（6 变量）
det₃-rank₁ : ∀ (u v : Fin 3 → Trit) → det₃ (λ i j → u i ⊗ v j) ≡ T₀
det₃-rank₁ u v =
  TritSolver.solve 6 (λ x₁ x₂ x₃ x₄ x₅ x₆ → %s := conₜ T₀)
  refl (u i₀) (u i₁) (u i₂) (v i₀) (v i₁) (v i₂)

-- ★ 两个秩一矩阵之和: 行列式为零（12 变量）
det₃-sum₂ : ∀ (u₀ u₁ v₀ v₁ : Fin 3 → Trit) → det₃ (λ i j → (u₀ i ⊗ v₀ j) ⊕ (u₁ i ⊗ v₁ j)) ≡ T₀
det₃-sum₂ u₀ u₁ v₀ v₁ =
  TritSolver.solve 12 (λ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ → %s := conₜ T₀)
  refl (u₀ i₀) (u₀ i₁) (u₀ i₂) (u₁ i₀) (u₁ i₁) (u₁ i₂) (v₀ i₀) (v₀ i₁) (v₀ i₂) (v₁ i₀) (v₁ i₁) (v₁ i₂)
''' % (det_lhs(E_rank1), det_lhs(E_sum2))
open(out, "w", encoding="utf-8").write(src)
print("wrote", out, len(src.encode("utf-8")), "bytes")
