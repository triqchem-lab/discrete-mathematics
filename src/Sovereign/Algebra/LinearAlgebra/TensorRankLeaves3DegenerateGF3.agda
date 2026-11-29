{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3
-- M56: 证书里 d = 3 的 degenerate 条目进内核（2026-11-29 登记; 立项书 F-T8b 第二步）。
--
-- 数学背景
--   degenerate 条目: 在 V（6 条约束的零空间, 3 维）上再加一条独立的约束, 剩下一个超平面 H; 证书存下这条约束与一个见证 (q_l, q_t, s_r),
--   见证把 H 搬到目标轨道的规范平面上（目标都是 d = 2 的条目, 界直接继承）。d = 3 的 degenerate 条目共 41 条:
--   轨道 19、22 已在 M46, 本件做其余 39 条, 界分别是目标的界。
--   做法: 与 M55 的平面块相同 —— 记 L = q_lᵀ、R = s_r⁻ᵀ, C_k = L·B′_k·R（有转置的取转置, 0 条）, A 是 C 在 V 的基上的坐标（eqA）,
--   L̂、R̂ 是逆（eqB: L̂·C_k·R̂ ≡ B′_k, 内核归约核对）。
--   V 上的分解先用 M54 的 ★ restrict-basis 限制到 H（基指标形式, 基 C）, 再经 ★★ transport-mat（有转置: transport-matᵀ）搬到规范平面,
--   用目标轨道的界。目标: 轨道 13（backtracking, 11）; 轨道 16（backtracking, 11）; 轨道 17（backtracking, 12）。其中目标是轨道 5 的 0 条（规范基 Bc₅ 再搬一次, X₅、Y₅ 取自 M55）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   每条: B、L / R / L̂ / R̂ / C / A / eqA / eqB、★★ V-bound（至少 hb 项）。
--
-- 诚实边界
--   · 界都继承自目标轨道; 都是下界, 不是真实秩。
--   · 见证来自证书, 本件只做闭项核对。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: transport-mat·transport-matᵀ·restrict-basis(TensorRankTransportGF3, M54) /
--   ix·rank-ix(TensorRankLeafGF3, M45) / TB·par(Matrix3SubspaceGF3, M38) / RankLE(TensorRankIndexGF3, M22) / δc(GF3Dim) /
--   sumFin(GF3LaplacianN) / Mat₃(Matrix3DetGF3) / Pos·Out(TensorRankGF3) /
--   B₁₃·V₁₃-bound(TensorRankLeavesPlaneGF3) / B₁₆·V₁₆-bound(TensorRankLeavesPlaneGF3) / B₁₇·V₁₇-bound(TensorRankLeavesPlaneGF3)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 where

open import Data.Nat using (ℕ; _≤_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₃; V₁₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₆; V₁₆-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₇; V₁₇-bound)


--------------------------------------------------------------------------------
-- §1 轨道 34
--------------------------------------------------------------------------------
-- V = span{000001000; 002010100; 000000010}（6 条约束的零空间）, 界 11; 加一条约束 000001010 后的超平面是目标轨道 13（backtracking, 界 11）
-- 见证 q_l = 100010001, q_t = 000000000, s_r = 200020002（无转置）
B₃₄ : Fin 3 → Mat₃
B₃₄ fzero i j = (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))
B₃₄ (fsuc fzero) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₃₄ (fsuc (fsuc fzero)) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))

L₃₄ : Mat₃
L₃₄ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₄ : Mat₃
R₃₄ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₄ : Mat₃
L̂₃₄ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₄ : Mat₃
R̂₃₄ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₄ : Fin 2 → Mat₃
C₃₄ k = (mm₃ L₃₄ (mm₃ (B₁₃ k) R₃₄))
A₃₄ : Fin 2 → Fin 3 → Trit
A₃₄ fzero = vec₃ T₀ T₂ T₀
A₃₄ (fsuc fzero) = vec₃ T₁ T₀ T₂

eqA₃₄ : ∀ k i j → sumFin (λ l → (A₃₄ k l) ⊗ (B₃₄ l i j)) ≡ (C₃₄ k i j)
eqA₃₄ fzero fzero fzero = refl
eqA₃₄ fzero fzero (fsuc fzero) = refl
eqA₃₄ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₄ fzero (fsuc fzero) fzero = refl
eqA₃₄ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₄ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₄ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₄ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₄ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₄ (fsuc fzero) fzero fzero = refl
eqA₃₄ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₄ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₄ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₄ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₄ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₄ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₄ : ∀ k i j → (mm₃ (mm₃ L̂₃₄ (C₃₄ k)) R̂₃₄) i j ≡ (B₁₃ k i j)
eqB₃₄ fzero fzero fzero = refl
eqB₃₄ fzero fzero (fsuc fzero) = refl
eqB₃₄ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₄ fzero (fsuc fzero) fzero = refl
eqB₃₄ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₄ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₄ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₄ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₄ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₄ (fsuc fzero) fzero fzero = refl
eqB₃₄ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₄ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₄ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₄ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₄ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₄ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 34 上的张量至少 11 项
V₃₄-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₄) r → 11 ≤ r
V₃₄-bound r ρ = V₁₃-bound r (transport-mat C₃₄ L̂₃₄ R̂₃₄ B₁₃ eqB₃₄ (restrict-basis B₃₄ A₃₄ C₃₄ eqA₃₄ ρ))

--------------------------------------------------------------------------------
-- §2 轨道 46
--------------------------------------------------------------------------------
-- V = span{002000100; 000002010; 000020001}（6 条约束的零空间）, 界 11; 加一条约束 001010000 后的超平面是目标轨道 13（backtracking, 界 11）
-- 见证 q_l = 100010001, q_t = 000000000, s_r = 200020202（无转置）
B₄₆ : Fin 3 → Mat₃
B₄₆ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₄₆ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₄₆ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₄₆ : Mat₃
L₄₆ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₆ : Mat₃
R₄₆ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₆ : Mat₃
L̂₄₆ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₆ : Mat₃
R̂₄₆ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₆ : Fin 2 → Mat₃
C₄₆ k = (mm₃ L₄₆ (mm₃ (B₁₃ k) R₄₆))
A₄₆ : Fin 2 → Fin 3 → Trit
A₄₆ fzero = vec₃ T₂ T₀ T₁
A₄₆ (fsuc fzero) = vec₃ T₀ T₂ T₀

eqA₄₆ : ∀ k i j → sumFin (λ l → (A₄₆ k l) ⊗ (B₄₆ l i j)) ≡ (C₄₆ k i j)
eqA₄₆ fzero fzero fzero = refl
eqA₄₆ fzero fzero (fsuc fzero) = refl
eqA₄₆ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₆ fzero (fsuc fzero) fzero = refl
eqA₄₆ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₆ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₆ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₆ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₆ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₆ (fsuc fzero) fzero fzero = refl
eqA₄₆ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₆ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₆ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₆ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₆ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₆ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₆ : ∀ k i j → (mm₃ (mm₃ L̂₄₆ (C₄₆ k)) R̂₄₆) i j ≡ (B₁₃ k i j)
eqB₄₆ fzero fzero fzero = refl
eqB₄₆ fzero fzero (fsuc fzero) = refl
eqB₄₆ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₆ fzero (fsuc fzero) fzero = refl
eqB₄₆ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₆ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₆ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₆ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₆ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₆ (fsuc fzero) fzero fzero = refl
eqB₄₆ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₆ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₆ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₆ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₆ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₆ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 46 上的张量至少 11 项
V₄₆-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₆) r → 11 ≤ r
V₄₆-bound r ρ = V₁₃-bound r (transport-mat C₄₆ L̂₄₆ R̂₄₆ B₁₃ eqB₄₆ (restrict-basis B₄₆ A₄₆ C₄₆ eqA₄₆ ρ))

--------------------------------------------------------------------------------
-- §3 轨道 47
--------------------------------------------------------------------------------
-- V = span{002000100; 000002010; 000010001}（6 条约束的零空间）, 界 11; 加一条约束 001010000 后的超平面是目标轨道 13（backtracking, 界 11）
-- 见证 q_l = 100010001, q_t = 000000000, s_r = 200020102（无转置）
B₄₇ : Fin 3 → Mat₃
B₄₇ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₄₇ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₄₇ (fsuc (fsuc fzero)) i j = ((T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₄₇ : Mat₃
L₄₇ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₇ : Mat₃
R₄₇ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₇ : Mat₃
L̂₄₇ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₇ : Mat₃
R̂₄₇ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₇ : Fin 2 → Mat₃
C₄₇ k = (mm₃ L₄₇ (mm₃ (B₁₃ k) R₄₇))
A₄₇ : Fin 2 → Fin 3 → Trit
A₄₇ fzero = vec₃ T₂ T₀ T₂
A₄₇ (fsuc fzero) = vec₃ T₀ T₂ T₀

eqA₄₇ : ∀ k i j → sumFin (λ l → (A₄₇ k l) ⊗ (B₄₇ l i j)) ≡ (C₄₇ k i j)
eqA₄₇ fzero fzero fzero = refl
eqA₄₇ fzero fzero (fsuc fzero) = refl
eqA₄₇ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₇ fzero (fsuc fzero) fzero = refl
eqA₄₇ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₇ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₇ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₇ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₇ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₇ (fsuc fzero) fzero fzero = refl
eqA₄₇ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₇ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₇ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₇ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₇ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₇ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₇ : ∀ k i j → (mm₃ (mm₃ L̂₄₇ (C₄₇ k)) R̂₄₇) i j ≡ (B₁₃ k i j)
eqB₄₇ fzero fzero fzero = refl
eqB₄₇ fzero fzero (fsuc fzero) = refl
eqB₄₇ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₇ fzero (fsuc fzero) fzero = refl
eqB₄₇ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₇ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₇ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₇ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₇ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₇ (fsuc fzero) fzero fzero = refl
eqB₄₇ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₇ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₇ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₇ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₇ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₇ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 47 上的张量至少 11 项
V₄₇-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₇) r → 11 ≤ r
V₄₇-bound r ρ = V₁₃-bound r (transport-mat C₄₇ L̂₄₇ R̂₄₇ B₁₃ eqB₄₇ (restrict-basis B₄₇ A₄₇ C₄₇ eqA₄₇ ρ))

--------------------------------------------------------------------------------
-- §4 轨道 48
--------------------------------------------------------------------------------
-- V = span{002010000; 002000100; 000002010}（6 条约束的零空间）, 界 11; 加一条约束 002010000 后的超平面是目标轨道 13（backtracking, 界 11）
-- 见证 q_l = 200010001, q_t = 000000000, s_r = 200020002（无转置）
B₄₈ : Fin 3 → Mat₃
B₄₈ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₄₈ (fsuc fzero) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₄₈ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

L₄₈ : Mat₃
L₄₈ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₄₈ : Mat₃
R₄₈ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₄₈ : Mat₃
L̂₄₈ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₄₈ : Mat₃
R̂₄₈ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₄₈ : Fin 2 → Mat₃
C₄₈ k = (mm₃ L₄₈ (mm₃ (B₁₃ k) R₄₈))
A₄₈ : Fin 2 → Fin 3 → Trit
A₄₈ fzero = vec₃ T₂ T₂ T₀
A₄₈ (fsuc fzero) = vec₃ T₀ T₀ T₂

eqA₄₈ : ∀ k i j → sumFin (λ l → (A₄₈ k l) ⊗ (B₄₈ l i j)) ≡ (C₄₈ k i j)
eqA₄₈ fzero fzero fzero = refl
eqA₄₈ fzero fzero (fsuc fzero) = refl
eqA₄₈ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₄₈ fzero (fsuc fzero) fzero = refl
eqA₄₈ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₄₈ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₈ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₄₈ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₈ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₄₈ (fsuc fzero) fzero fzero = refl
eqA₄₈ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₄₈ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₄₈ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₄₈ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₄₈ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₄₈ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₄₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₄₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₈ : ∀ k i j → (mm₃ (mm₃ L̂₄₈ (C₄₈ k)) R̂₄₈) i j ≡ (B₁₃ k i j)
eqB₄₈ fzero fzero fzero = refl
eqB₄₈ fzero fzero (fsuc fzero) = refl
eqB₄₈ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₄₈ fzero (fsuc fzero) fzero = refl
eqB₄₈ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₄₈ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₈ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₄₈ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₈ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₄₈ (fsuc fzero) fzero fzero = refl
eqB₄₈ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₄₈ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₄₈ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₄₈ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₄₈ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₄₈ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₄₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₄₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 48 上的张量至少 11 项
V₄₈-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₈) r → 11 ≤ r
V₄₈-bound r ρ = V₁₃-bound r (transport-mat C₄₈ L̂₄₈ R̂₄₈ B₁₃ eqB₄₈ (restrict-basis B₄₈ A₄₈ C₄₈ eqA₄₈ ρ))

--------------------------------------------------------------------------------
-- §5 轨道 52
--------------------------------------------------------------------------------
-- V = span{002100000; 000020100; 000000010}（6 条约束的零空间）, 界 11; 加一条约束 001000010 后的超平面是目标轨道 16（backtracking, 界 11）
-- 见证 q_l = 100010001, q_t = 000000000, s_r = 200020002（无转置）
B₅₂ : Fin 3 → Mat₃
B₅₂ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₅₂ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₅₂ (fsuc (fsuc fzero)) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))

L₅₂ : Mat₃
L₅₂ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₂ : Mat₃
R₅₂ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₂ : Mat₃
L̂₅₂ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₂ : Mat₃
R̂₅₂ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₂ : Fin 2 → Mat₃
C₅₂ k = (mm₃ L₅₂ (mm₃ (B₁₆ k) R₅₂))
A₅₂ : Fin 2 → Fin 3 → Trit
A₅₂ fzero = vec₃ T₀ T₂ T₀
A₅₂ (fsuc fzero) = vec₃ T₂ T₀ T₂

eqA₅₂ : ∀ k i j → sumFin (λ l → (A₅₂ k l) ⊗ (B₅₂ l i j)) ≡ (C₅₂ k i j)
eqA₅₂ fzero fzero fzero = refl
eqA₅₂ fzero fzero (fsuc fzero) = refl
eqA₅₂ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₂ fzero (fsuc fzero) fzero = refl
eqA₅₂ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₂ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₂ (fsuc fzero) fzero fzero = refl
eqA₅₂ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₂ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₂ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₂ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₂ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₂ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₂ : ∀ k i j → (mm₃ (mm₃ L̂₅₂ (C₅₂ k)) R̂₅₂) i j ≡ (B₁₆ k i j)
eqB₅₂ fzero fzero fzero = refl
eqB₅₂ fzero fzero (fsuc fzero) = refl
eqB₅₂ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₂ fzero (fsuc fzero) fzero = refl
eqB₅₂ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₂ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₂ (fsuc fzero) fzero fzero = refl
eqB₅₂ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₂ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₂ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₂ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₂ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₂ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 52 上的张量至少 11 项
V₅₂-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₂) r → 11 ≤ r
V₅₂-bound r ρ = V₁₆-bound r (transport-mat C₅₂ L̂₅₂ R̂₅₂ B₁₆ eqB₅₂ (restrict-basis B₅₂ A₅₂ C₅₂ eqA₅₂ ρ))

--------------------------------------------------------------------------------
-- §6 轨道 53
--------------------------------------------------------------------------------
-- V = span{002100000; 000020100; 000000021}（6 条约束的零空间）, 界 11; 加一条约束 001000010 后的超平面是目标轨道 16（backtracking, 界 11）
-- 见证 q_l = 101001010, q_t = 000000000, s_r = 020200002（无转置）
B₅₃ : Fin 3 → Mat₃
B₅₃ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₅₃ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₅₃ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₅₃ : Mat₃
L₅₃ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₃ : Mat₃
R₅₃ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₃ : Mat₃
L̂₅₃ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₅₃ : Mat₃
R̂₅₃ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₃ : Fin 2 → Mat₃
C₅₃ k = (mm₃ L₅₃ (mm₃ (B₁₆ k) R₅₃))
A₅₃ : Fin 2 → Fin 3 → Trit
A₅₃ fzero = vec₃ T₀ T₁ T₀
A₅₃ (fsuc fzero) = vec₃ T₂ T₀ T₁

eqA₅₃ : ∀ k i j → sumFin (λ l → (A₅₃ k l) ⊗ (B₅₃ l i j)) ≡ (C₅₃ k i j)
eqA₅₃ fzero fzero fzero = refl
eqA₅₃ fzero fzero (fsuc fzero) = refl
eqA₅₃ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₃ fzero (fsuc fzero) fzero = refl
eqA₅₃ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₃ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₃ (fsuc fzero) fzero fzero = refl
eqA₅₃ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₃ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₃ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₃ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₃ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₃ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₃ : ∀ k i j → (mm₃ (mm₃ L̂₅₃ (C₅₃ k)) R̂₅₃) i j ≡ (B₁₆ k i j)
eqB₅₃ fzero fzero fzero = refl
eqB₅₃ fzero fzero (fsuc fzero) = refl
eqB₅₃ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₃ fzero (fsuc fzero) fzero = refl
eqB₅₃ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₃ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₃ (fsuc fzero) fzero fzero = refl
eqB₅₃ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₃ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₃ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₃ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₃ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₃ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 53 上的张量至少 11 项
V₅₃-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₃) r → 11 ≤ r
V₅₃-bound r ρ = V₁₆-bound r (transport-mat C₅₃ L̂₅₃ R̂₅₃ B₁₆ eqB₅₃ (restrict-basis B₅₃ A₅₃ C₅₃ eqA₅₃ ρ))

--------------------------------------------------------------------------------
-- §7 轨道 54
--------------------------------------------------------------------------------
-- V = span{000010000; 000000100; 002100010}（6 条约束的零空间）, 界 11; 加一条约束 000010100 后的超平面是目标轨道 16（backtracking, 界 11）
-- 见证 q_l = 100010001, q_t = 000000000, s_r = 200020002（无转置）
B₅₄ : Fin 3 → Mat₃
B₅₄ fzero i j = (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))
B₅₄ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))
B₅₄ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

L₅₄ : Mat₃
L₅₄ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₄ : Mat₃
R₅₄ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₄ : Mat₃
L̂₅₄ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₄ : Mat₃
R̂₅₄ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₄ : Fin 2 → Mat₃
C₅₄ k = (mm₃ L₅₄ (mm₃ (B₁₆ k) R₅₄))
A₅₄ : Fin 2 → Fin 3 → Trit
A₅₄ fzero = vec₃ T₁ T₂ T₀
A₅₄ (fsuc fzero) = vec₃ T₀ T₀ T₂

eqA₅₄ : ∀ k i j → sumFin (λ l → (A₅₄ k l) ⊗ (B₅₄ l i j)) ≡ (C₅₄ k i j)
eqA₅₄ fzero fzero fzero = refl
eqA₅₄ fzero fzero (fsuc fzero) = refl
eqA₅₄ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₄ fzero (fsuc fzero) fzero = refl
eqA₅₄ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₄ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₄ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₄ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₄ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₄ (fsuc fzero) fzero fzero = refl
eqA₅₄ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₄ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₄ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₄ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₄ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₄ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₄ : ∀ k i j → (mm₃ (mm₃ L̂₅₄ (C₅₄ k)) R̂₅₄) i j ≡ (B₁₆ k i j)
eqB₅₄ fzero fzero fzero = refl
eqB₅₄ fzero fzero (fsuc fzero) = refl
eqB₅₄ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₄ fzero (fsuc fzero) fzero = refl
eqB₅₄ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₄ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₄ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₄ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₄ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₄ (fsuc fzero) fzero fzero = refl
eqB₅₄ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₄ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₄ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₄ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₄ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₄ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 54 上的张量至少 11 项
V₅₄-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₄) r → 11 ≤ r
V₅₄-bound r ρ = V₁₆-bound r (transport-mat C₅₄ L̂₅₄ R̂₅₄ B₁₆ eqB₅₄ (restrict-basis B₅₄ A₅₄ C₅₄ eqA₅₄ ρ))

--------------------------------------------------------------------------------
-- §8 轨道 56
--------------------------------------------------------------------------------
-- V = span{002100000; 000020100; 000002010}（6 条约束的零空间）, 界 11; 加一条约束 002001000 后的超平面是目标轨道 16（backtracking, 界 11）
-- 见证 q_l = 110001010, q_t = 000000000, s_r = 020200002（无转置）
B₅₆ : Fin 3 → Mat₃
B₅₆ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₅₆ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₅₆ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

L₅₆ : Mat₃
L₅₆ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₆ : Mat₃
R₅₆ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₆ : Mat₃
L̂₅₆ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₅₆ : Mat₃
R̂₅₆ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₆ : Fin 2 → Mat₃
C₅₆ k = (mm₃ L₅₆ (mm₃ (B₁₆ k) R₅₆))
A₅₆ : Fin 2 → Fin 3 → Trit
A₅₆ fzero = vec₃ T₀ T₁ T₀
A₅₆ (fsuc fzero) = vec₃ T₂ T₀ T₂

eqA₅₆ : ∀ k i j → sumFin (λ l → (A₅₆ k l) ⊗ (B₅₆ l i j)) ≡ (C₅₆ k i j)
eqA₅₆ fzero fzero fzero = refl
eqA₅₆ fzero fzero (fsuc fzero) = refl
eqA₅₆ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₆ fzero (fsuc fzero) fzero = refl
eqA₅₆ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₆ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₆ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₆ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₆ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₆ (fsuc fzero) fzero fzero = refl
eqA₅₆ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₆ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₆ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₆ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₆ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₆ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₆ : ∀ k i j → (mm₃ (mm₃ L̂₅₆ (C₅₆ k)) R̂₅₆) i j ≡ (B₁₆ k i j)
eqB₅₆ fzero fzero fzero = refl
eqB₅₆ fzero fzero (fsuc fzero) = refl
eqB₅₆ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₆ fzero (fsuc fzero) fzero = refl
eqB₅₆ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₆ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₆ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₆ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₆ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₆ (fsuc fzero) fzero fzero = refl
eqB₅₆ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₆ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₆ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₆ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₆ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₆ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 56 上的张量至少 11 项
V₅₆-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₆) r → 11 ≤ r
V₅₆-bound r ρ = V₁₆-bound r (transport-mat C₅₆ L̂₅₆ R̂₅₆ B₁₆ eqB₅₆ (restrict-basis B₅₆ A₅₆ C₅₆ eqA₅₆ ρ))

--------------------------------------------------------------------------------
-- §9 轨道 57
--------------------------------------------------------------------------------
-- V = span{002100000; 000020100; 000002011}（6 条约束的零空间）, 界 11; 加一条约束 002001000 后的超平面是目标轨道 16（backtracking, 界 11）
-- 见证 q_l = 221001010, q_t = 000000000, s_r = 010100002（无转置）
B₅₇ : Fin 3 → Mat₃
B₅₇ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₅₇ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₅₇ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₅₇ : Mat₃
L₅₇ i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₅₇ : Mat₃
R₅₇ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₇ : Mat₃
L̂₅₇ i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₅₇ : Mat₃
R̂₅₇ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₇ : Fin 2 → Mat₃
C₅₇ k = (mm₃ L₅₇ (mm₃ (B₁₆ k) R₅₇))
A₅₇ : Fin 2 → Fin 3 → Trit
A₅₇ fzero = vec₃ T₀ T₂ T₀
A₅₇ (fsuc fzero) = vec₃ T₁ T₀ T₁

eqA₅₇ : ∀ k i j → sumFin (λ l → (A₅₇ k l) ⊗ (B₅₇ l i j)) ≡ (C₅₇ k i j)
eqA₅₇ fzero fzero fzero = refl
eqA₅₇ fzero fzero (fsuc fzero) = refl
eqA₅₇ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₇ fzero (fsuc fzero) fzero = refl
eqA₅₇ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₇ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₇ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₇ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₇ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₇ (fsuc fzero) fzero fzero = refl
eqA₅₇ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₇ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₇ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₇ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₇ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₇ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₇ : ∀ k i j → (mm₃ (mm₃ L̂₅₇ (C₅₇ k)) R̂₅₇) i j ≡ (B₁₆ k i j)
eqB₅₇ fzero fzero fzero = refl
eqB₅₇ fzero fzero (fsuc fzero) = refl
eqB₅₇ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₇ fzero (fsuc fzero) fzero = refl
eqB₅₇ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₇ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₇ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₇ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₇ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₇ (fsuc fzero) fzero fzero = refl
eqB₅₇ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₇ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₇ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₇ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₇ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₇ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 57 上的张量至少 11 项
V₅₇-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₇) r → 11 ≤ r
V₅₇-bound r ρ = V₁₆-bound r (transport-mat C₅₇ L̂₅₇ R̂₅₇ B₁₆ eqB₅₇ (restrict-basis B₅₇ A₅₇ C₅₇ eqA₅₇ ρ))

--------------------------------------------------------------------------------
-- §10 轨道 59
--------------------------------------------------------------------------------
-- V = span{001000000; 000020100; 000100010}（6 条约束的零空间）, 界 11; 加一条约束 001100000 后的超平面是目标轨道 16（backtracking, 界 11）
-- 见证 q_l = 100010001, q_t = 000000000, s_r = 200020002（无转置）
B₅₉ : Fin 3 → Mat₃
B₅₉ fzero i j = (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))
B₅₉ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₅₉ (fsuc (fsuc fzero)) i j = ((T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

L₅₉ : Mat₃
L₅₉ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₅₉ : Mat₃
R₅₉ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₅₉ : Mat₃
L̂₅₉ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₅₉ : Mat₃
R̂₅₉ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₅₉ : Fin 2 → Mat₃
C₅₉ k = (mm₃ L₅₉ (mm₃ (B₁₆ k) R₅₉))
A₅₉ : Fin 2 → Fin 3 → Trit
A₅₉ fzero = vec₃ T₀ T₂ T₀
A₅₉ (fsuc fzero) = vec₃ T₁ T₀ T₂

eqA₅₉ : ∀ k i j → sumFin (λ l → (A₅₉ k l) ⊗ (B₅₉ l i j)) ≡ (C₅₉ k i j)
eqA₅₉ fzero fzero fzero = refl
eqA₅₉ fzero fzero (fsuc fzero) = refl
eqA₅₉ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₅₉ fzero (fsuc fzero) fzero = refl
eqA₅₉ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₅₉ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₉ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₅₉ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₉ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₅₉ (fsuc fzero) fzero fzero = refl
eqA₅₉ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₅₉ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₅₉ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₅₉ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₅₉ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₅₉ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₅₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₅₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₉ : ∀ k i j → (mm₃ (mm₃ L̂₅₉ (C₅₉ k)) R̂₅₉) i j ≡ (B₁₆ k i j)
eqB₅₉ fzero fzero fzero = refl
eqB₅₉ fzero fzero (fsuc fzero) = refl
eqB₅₉ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₅₉ fzero (fsuc fzero) fzero = refl
eqB₅₉ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₅₉ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₉ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₅₉ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₉ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₅₉ (fsuc fzero) fzero fzero = refl
eqB₅₉ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₅₉ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₅₉ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₅₉ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₅₉ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₅₉ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₅₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₅₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 59 上的张量至少 11 项
V₅₉-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₉) r → 11 ≤ r
V₅₉-bound r ρ = V₁₆-bound r (transport-mat C₅₉ L̂₅₉ R̂₅₉ B₁₆ eqB₅₉ (restrict-basis B₅₉ A₅₉ C₅₉ eqA₅₉ ρ))

--------------------------------------------------------------------------------
-- §11 轨道 61
--------------------------------------------------------------------------------
-- V = span{001100000; 000020100; 002000010}（6 条约束的零空间）, 界 11; 加一条约束 001110000 后的超平面是目标轨道 16（backtracking, 界 11）
-- 见证 q_l = 100011010, q_t = 000000000, s_r = 210200002（无转置）
B₆₁ : Fin 3 → Mat₃
B₆₁ fzero i j = ((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₆₁ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₆₁ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

L₆₁ : Mat₃
L₆₁ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₁ : Mat₃
R₆₁ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₁ : Mat₃
L̂₆₁ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₁ : Mat₃
R̂₆₁ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₁ : Fin 2 → Mat₃
C₆₁ k = (mm₃ L₆₁ (mm₃ (B₁₆ k) R₆₁))
A₆₁ : Fin 2 → Fin 3 → Trit
A₆₁ fzero = vec₃ T₁ T₁ T₁
A₆₁ (fsuc fzero) = vec₃ T₂ T₀ T₁

eqA₆₁ : ∀ k i j → sumFin (λ l → (A₆₁ k l) ⊗ (B₆₁ l i j)) ≡ (C₆₁ k i j)
eqA₆₁ fzero fzero fzero = refl
eqA₆₁ fzero fzero (fsuc fzero) = refl
eqA₆₁ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₁ fzero (fsuc fzero) fzero = refl
eqA₆₁ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₁ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₁ (fsuc fzero) fzero fzero = refl
eqA₆₁ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₁ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₁ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₁ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₁ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₁ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₁ : ∀ k i j → (mm₃ (mm₃ L̂₆₁ (C₆₁ k)) R̂₆₁) i j ≡ (B₁₆ k i j)
eqB₆₁ fzero fzero fzero = refl
eqB₆₁ fzero fzero (fsuc fzero) = refl
eqB₆₁ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₁ fzero (fsuc fzero) fzero = refl
eqB₆₁ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₁ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₁ (fsuc fzero) fzero fzero = refl
eqB₆₁ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₁ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₁ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₁ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₁ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₁ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 61 上的张量至少 11 项
V₆₁-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₁) r → 11 ≤ r
V₆₁-bound r ρ = V₁₆-bound r (transport-mat C₆₁ L̂₆₁ R̂₆₁ B₁₆ eqB₆₁ (restrict-basis B₆₁ A₆₁ C₆₁ eqA₆₁ ρ))

--------------------------------------------------------------------------------
-- §12 轨道 62
--------------------------------------------------------------------------------
-- V = span{000020100; 002000010; 002200001}（6 条约束的零空间）, 界 11; 加一条约束 001110000 后的超平面是目标轨道 16（backtracking, 界 11）
-- 见证 q_l = 110011010, q_t = 000000000, s_r = 210200112（无转置）
B₆₂ : Fin 3 → Mat₃
B₆₂ fzero i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₆₂ (fsuc fzero) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₆₂ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₆₂ : Mat₃
L₆₂ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₂ : Mat₃
R₆₂ i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₂ : Mat₃
L̂₆₂ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₂ : Mat₃
R̂₆₂ i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₆₂ : Fin 2 → Mat₃
C₆₂ k = (mm₃ L₆₂ (mm₃ (B₁₆ k) R₆₂))
A₆₂ : Fin 2 → Fin 3 → Trit
A₆₂ fzero = vec₃ T₁ T₁ T₂
A₆₂ (fsuc fzero) = vec₃ T₀ T₁ T₁

eqA₆₂ : ∀ k i j → sumFin (λ l → (A₆₂ k l) ⊗ (B₆₂ l i j)) ≡ (C₆₂ k i j)
eqA₆₂ fzero fzero fzero = refl
eqA₆₂ fzero fzero (fsuc fzero) = refl
eqA₆₂ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₂ fzero (fsuc fzero) fzero = refl
eqA₆₂ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₂ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₂ (fsuc fzero) fzero fzero = refl
eqA₆₂ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₂ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₂ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₂ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₂ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₂ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₂ : ∀ k i j → (mm₃ (mm₃ L̂₆₂ (C₆₂ k)) R̂₆₂) i j ≡ (B₁₆ k i j)
eqB₆₂ fzero fzero fzero = refl
eqB₆₂ fzero fzero (fsuc fzero) = refl
eqB₆₂ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₂ fzero (fsuc fzero) fzero = refl
eqB₆₂ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₂ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₂ (fsuc fzero) fzero fzero = refl
eqB₆₂ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₂ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₂ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₂ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₂ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₂ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 62 上的张量至少 11 项
V₆₂-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₂) r → 11 ≤ r
V₆₂-bound r ρ = V₁₆-bound r (transport-mat C₆₂ L̂₆₂ R̂₆₂ B₁₆ eqB₆₂ (restrict-basis B₆₂ A₆₂ C₆₂ eqA₆₂ ρ))

--------------------------------------------------------------------------------
-- §13 轨道 66
--------------------------------------------------------------------------------
-- V = span{002001100; 000002010; 020100001}（6 条约束的零空间）, 界 11; 加一条约束 001000000 后的超平面是目标轨道 13（backtracking, 界 11）
-- 见证 q_l = 100001010, q_t = 000000000, s_r = 200002020（无转置）
B₆₆ : Fin 3 → Mat₃
B₆₆ fzero i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₆₆ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₆₆ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₆₆ : Mat₃
L₆₆ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₆ : Mat₃
R₆₆ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₆₆ : Mat₃
L̂₆₆ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₆₆ : Mat₃
R̂₆₆ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₆₆ : Fin 2 → Mat₃
C₆₆ k = (mm₃ L₆₆ (mm₃ (B₁₃ k) R₆₆))
A₆₆ : Fin 2 → Fin 3 → Trit
A₆₆ fzero = vec₃ T₀ T₀ T₂
A₆₆ (fsuc fzero) = vec₃ T₀ T₁ T₀

eqA₆₆ : ∀ k i j → sumFin (λ l → (A₆₆ k l) ⊗ (B₆₆ l i j)) ≡ (C₆₆ k i j)
eqA₆₆ fzero fzero fzero = refl
eqA₆₆ fzero fzero (fsuc fzero) = refl
eqA₆₆ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₆ fzero (fsuc fzero) fzero = refl
eqA₆₆ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₆ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₆ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₆ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₆ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₆ (fsuc fzero) fzero fzero = refl
eqA₆₆ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₆ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₆ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₆ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₆ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₆ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₆ : ∀ k i j → (mm₃ (mm₃ L̂₆₆ (C₆₆ k)) R̂₆₆) i j ≡ (B₁₃ k i j)
eqB₆₆ fzero fzero fzero = refl
eqB₆₆ fzero fzero (fsuc fzero) = refl
eqB₆₆ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₆ fzero (fsuc fzero) fzero = refl
eqB₆₆ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₆ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₆ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₆ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₆ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₆ (fsuc fzero) fzero fzero = refl
eqB₆₆ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₆ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₆ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₆ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₆ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₆ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 66 上的张量至少 11 项
V₆₆-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₆) r → 11 ≤ r
V₆₆-bound r ρ = V₁₃-bound r (transport-mat C₆₆ L̂₆₆ R̂₆₆ B₁₃ eqB₆₆ (restrict-basis B₆₆ A₆₆ C₆₆ eqA₆₆ ρ))

--------------------------------------------------------------------------------
-- §14 轨道 68
--------------------------------------------------------------------------------
-- V = span{020100000; 002000110; 001002201}（6 条约束的零空间）, 界 11; 加一条约束 010001000 后的超平面是目标轨道 16（backtracking, 界 11）
-- 见证 q_l = 111201100, q_t = 000000000, s_r = 122112120（无转置）
B₆₈ : Fin 3 → Mat₃
B₆₈ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₆₈ (fsuc fzero) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₆₈ (fsuc (fsuc fzero)) i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₆₈ : Mat₃
L₆₈ i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₆₈ : Mat₃
R₆₈ i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₆₈ : Mat₃
L̂₆₈ i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₆₈ : Mat₃
R̂₆₈ i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₆₈ : Fin 2 → Mat₃
C₆₈ k = (mm₃ L₆₈ (mm₃ (B₁₆ k) R₆₈))
A₆₈ : Fin 2 → Fin 3 → Trit
A₆₈ fzero = vec₃ T₀ T₁ T₀
A₆₈ (fsuc fzero) = vec₃ T₂ T₁ T₁

eqA₆₈ : ∀ k i j → sumFin (λ l → (A₆₈ k l) ⊗ (B₆₈ l i j)) ≡ (C₆₈ k i j)
eqA₆₈ fzero fzero fzero = refl
eqA₆₈ fzero fzero (fsuc fzero) = refl
eqA₆₈ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₆₈ fzero (fsuc fzero) fzero = refl
eqA₆₈ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₆₈ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₈ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₆₈ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₈ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₆₈ (fsuc fzero) fzero fzero = refl
eqA₆₈ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₆₈ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₆₈ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₆₈ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₆₈ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₆₈ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₆₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₆₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₈ : ∀ k i j → (mm₃ (mm₃ L̂₆₈ (C₆₈ k)) R̂₆₈) i j ≡ (B₁₆ k i j)
eqB₆₈ fzero fzero fzero = refl
eqB₆₈ fzero fzero (fsuc fzero) = refl
eqB₆₈ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₆₈ fzero (fsuc fzero) fzero = refl
eqB₆₈ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₆₈ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₈ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₆₈ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₈ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₆₈ (fsuc fzero) fzero fzero = refl
eqB₆₈ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₆₈ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₆₈ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₆₈ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₆₈ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₆₈ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₆₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₆₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 68 上的张量至少 11 项
V₆₈-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₈) r → 11 ≤ r
V₆₈-bound r ρ = V₁₆-bound r (transport-mat C₆₈ L̂₆₈ R̂₆₈ B₁₆ eqB₆₈ (restrict-basis B₆₈ A₆₈ C₆₈ eqA₆₈ ρ))

--------------------------------------------------------------------------------
-- §15 轨道 72
--------------------------------------------------------------------------------
-- V = span{000002100; 001000010; 020100001}（6 条约束的零空间）, 界 11; 加一条约束 001000000 后的超平面是目标轨道 16（backtracking, 界 11）
-- 见证 q_l = 100010001, q_t = 000000000, s_r = 200002020（无转置）
B₇₂ : Fin 3 → Mat₃
B₇₂ fzero i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₇₂ (fsuc fzero) i j = ((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₇₂ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₇₂ : Mat₃
L₇₂ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₇₂ : Mat₃
R₇₂ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₇₂ : Mat₃
L̂₇₂ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₇₂ : Mat₃
R̂₇₂ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₇₂ : Fin 2 → Mat₃
C₇₂ k = (mm₃ L₇₂ (mm₃ (B₁₆ k) R₇₂))
A₇₂ : Fin 2 → Fin 3 → Trit
A₇₂ fzero = vec₃ T₂ T₀ T₀
A₇₂ (fsuc fzero) = vec₃ T₀ T₀ T₂

eqA₇₂ : ∀ k i j → sumFin (λ l → (A₇₂ k l) ⊗ (B₇₂ l i j)) ≡ (C₇₂ k i j)
eqA₇₂ fzero fzero fzero = refl
eqA₇₂ fzero fzero (fsuc fzero) = refl
eqA₇₂ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₂ fzero (fsuc fzero) fzero = refl
eqA₇₂ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₂ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₂ (fsuc fzero) fzero fzero = refl
eqA₇₂ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₂ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₂ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₂ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₂ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₂ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₂ : ∀ k i j → (mm₃ (mm₃ L̂₇₂ (C₇₂ k)) R̂₇₂) i j ≡ (B₁₆ k i j)
eqB₇₂ fzero fzero fzero = refl
eqB₇₂ fzero fzero (fsuc fzero) = refl
eqB₇₂ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₂ fzero (fsuc fzero) fzero = refl
eqB₇₂ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₂ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₂ (fsuc fzero) fzero fzero = refl
eqB₇₂ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₂ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₂ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₂ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₂ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₂ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 72 上的张量至少 11 项
V₇₂-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₂) r → 11 ≤ r
V₇₂-bound r ρ = V₁₆-bound r (transport-mat C₇₂ L̂₇₂ R̂₇₂ B₁₆ eqB₇₂ (restrict-basis B₇₂ A₇₂ C₇₂ eqA₇₂ ρ))

--------------------------------------------------------------------------------
-- §16 轨道 74
--------------------------------------------------------------------------------
-- V = span{001002100; 002000010; 020100001}（6 条约束的零空间）, 界 11; 加一条约束 001000000 后的超平面是目标轨道 16（backtracking, 界 11）
-- 见证 q_l = 110001010, q_t = 000000000, s_r = 002200120（无转置）
B₇₄ : Fin 3 → Mat₃
B₇₄ fzero i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₇₄ (fsuc fzero) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₇₄ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₇₄ : Mat₃
L₇₄ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₇₄ : Mat₃
R₇₄ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₇₄ : Mat₃
L̂₇₄ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₇₄ : Mat₃
R̂₇₄ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₇₄ : Fin 2 → Mat₃
C₇₄ k = (mm₃ L₇₄ (mm₃ (B₁₆ k) R₇₄))
A₇₄ : Fin 2 → Fin 3 → Trit
A₇₄ fzero = vec₃ T₁ T₁ T₀
A₇₄ (fsuc fzero) = vec₃ T₀ T₀ T₂

eqA₇₄ : ∀ k i j → sumFin (λ l → (A₇₄ k l) ⊗ (B₇₄ l i j)) ≡ (C₇₄ k i j)
eqA₇₄ fzero fzero fzero = refl
eqA₇₄ fzero fzero (fsuc fzero) = refl
eqA₇₄ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₄ fzero (fsuc fzero) fzero = refl
eqA₇₄ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₄ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₄ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₄ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₄ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₄ (fsuc fzero) fzero fzero = refl
eqA₇₄ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₄ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₄ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₄ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₄ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₄ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₄ : ∀ k i j → (mm₃ (mm₃ L̂₇₄ (C₇₄ k)) R̂₇₄) i j ≡ (B₁₆ k i j)
eqB₇₄ fzero fzero fzero = refl
eqB₇₄ fzero fzero (fsuc fzero) = refl
eqB₇₄ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₄ fzero (fsuc fzero) fzero = refl
eqB₇₄ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₄ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₄ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₄ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₄ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₄ (fsuc fzero) fzero fzero = refl
eqB₇₄ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₄ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₄ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₄ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₄ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₄ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 74 上的张量至少 11 项
V₇₄-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₄) r → 11 ≤ r
V₇₄-bound r ρ = V₁₆-bound r (transport-mat C₇₄ L̂₇₄ R̂₇₄ B₁₆ eqB₇₄ (restrict-basis B₇₄ A₇₄ C₇₄ eqA₇₄ ρ))

--------------------------------------------------------------------------------
-- §17 轨道 75
--------------------------------------------------------------------------------
-- V = span{020100000; 002010100; 000000001}（6 条约束的零空间）, 界 12; 加一条约束 012000001 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 100010001, q_t = 000000000, s_r = 200020002（无转置）
B₇₅ : Fin 3 → Mat₃
B₇₅ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₇₅ (fsuc fzero) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₇₅ (fsuc (fsuc fzero)) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))

L₇₅ : Mat₃
L₇₅ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₇₅ : Mat₃
R₇₅ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₇₅ : Mat₃
L̂₇₅ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₇₅ : Mat₃
R̂₇₅ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₇₅ : Fin 2 → Mat₃
C₇₅ k = (mm₃ L₇₅ (mm₃ (B₁₇ k) R₇₅))
A₇₅ : Fin 2 → Fin 3 → Trit
A₇₅ fzero = vec₃ T₂ T₂ T₀
A₇₅ (fsuc fzero) = vec₃ T₂ T₀ T₂

eqA₇₅ : ∀ k i j → sumFin (λ l → (A₇₅ k l) ⊗ (B₇₅ l i j)) ≡ (C₇₅ k i j)
eqA₇₅ fzero fzero fzero = refl
eqA₇₅ fzero fzero (fsuc fzero) = refl
eqA₇₅ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₅ fzero (fsuc fzero) fzero = refl
eqA₇₅ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₅ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₅ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₅ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₅ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₅ (fsuc fzero) fzero fzero = refl
eqA₇₅ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₅ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₅ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₅ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₅ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₅ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₅ : ∀ k i j → (mm₃ (mm₃ L̂₇₅ (C₇₅ k)) R̂₇₅) i j ≡ (B₁₇ k i j)
eqB₇₅ fzero fzero fzero = refl
eqB₇₅ fzero fzero (fsuc fzero) = refl
eqB₇₅ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₅ fzero (fsuc fzero) fzero = refl
eqB₇₅ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₅ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₅ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₅ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₅ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₅ (fsuc fzero) fzero fzero = refl
eqB₇₅ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₅ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₅ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₅ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₅ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₅ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 75 上的张量至少 12 项
V₇₅-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₅) r → 12 ≤ r
V₇₅-bound r ρ = V₁₇-bound r (transport-mat C₇₅ L̂₇₅ R̂₇₅ B₁₇ eqB₇₅ (restrict-basis B₇₅ A₇₅ C₇₅ eqA₇₅ ρ))

--------------------------------------------------------------------------------
-- §18 轨道 76
--------------------------------------------------------------------------------
-- V = span{020100000; 002010110; 000000001}（6 条约束的零空间）, 界 12; 加一条约束 010000001 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 201022100, q_t = 000000000, s_r = 020202002（无转置）
B₇₆ : Fin 3 → Mat₃
B₇₆ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₇₆ (fsuc fzero) i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₇₆ (fsuc (fsuc fzero)) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))

L₇₆ : Mat₃
L₇₆ i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₇₆ : Mat₃
R₇₆ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₇₆ : Mat₃
L̂₇₆ i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₇₆ : Mat₃
R̂₇₆ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₇₆ : Fin 2 → Mat₃
C₇₆ k = (mm₃ L₇₆ (mm₃ (B₁₇ k) R₇₆))
A₇₆ : Fin 2 → Fin 3 → Trit
A₇₆ fzero = vec₃ T₁ T₁ T₁
A₇₆ (fsuc fzero) = vec₃ T₀ T₁ T₀

eqA₇₆ : ∀ k i j → sumFin (λ l → (A₇₆ k l) ⊗ (B₇₆ l i j)) ≡ (C₇₆ k i j)
eqA₇₆ fzero fzero fzero = refl
eqA₇₆ fzero fzero (fsuc fzero) = refl
eqA₇₆ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₆ fzero (fsuc fzero) fzero = refl
eqA₇₆ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₆ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₆ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₆ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₆ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₆ (fsuc fzero) fzero fzero = refl
eqA₇₆ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₆ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₆ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₆ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₆ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₆ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₆ : ∀ k i j → (mm₃ (mm₃ L̂₇₆ (C₇₆ k)) R̂₇₆) i j ≡ (B₁₇ k i j)
eqB₇₆ fzero fzero fzero = refl
eqB₇₆ fzero fzero (fsuc fzero) = refl
eqB₇₆ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₆ fzero (fsuc fzero) fzero = refl
eqB₇₆ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₆ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₆ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₆ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₆ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₆ (fsuc fzero) fzero fzero = refl
eqB₇₆ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₆ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₆ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₆ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₆ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₆ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 76 上的张量至少 12 项
V₇₆-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₆) r → 12 ≤ r
V₇₆-bound r ρ = V₁₇-bound r (transport-mat C₇₆ L̂₇₆ R̂₇₆ B₁₇ eqB₇₆ (restrict-basis B₇₆ A₇₆ C₇₆ eqA₇₆ ρ))

--------------------------------------------------------------------------------
-- §19 轨道 77
--------------------------------------------------------------------------------
-- V = span{002010100; 000000010; 020100001}（6 条约束的零空间）, 界 12; 加一条约束 010000010 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 010002100, q_t = 000000000, s_r = 001100012（无转置）
B₇₇ : Fin 3 → Mat₃
B₇₇ fzero i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₇₇ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))
B₇₇ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₇₇ : Mat₃
L₇₇ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₇₇ : Mat₃
R₇₇ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₇₇ : Mat₃
L̂₇₇ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₇₇ : Mat₃
R̂₇₇ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₇₇ : Fin 2 → Mat₃
C₇₇ k = (mm₃ L₇₇ (mm₃ (B₁₇ k) R₇₇))
A₇₇ : Fin 2 → Fin 3 → Trit
A₇₇ fzero = vec₃ T₂ T₂ T₂
A₇₇ (fsuc fzero) = vec₃ T₀ T₂ T₂

eqA₇₇ : ∀ k i j → sumFin (λ l → (A₇₇ k l) ⊗ (B₇₇ l i j)) ≡ (C₇₇ k i j)
eqA₇₇ fzero fzero fzero = refl
eqA₇₇ fzero fzero (fsuc fzero) = refl
eqA₇₇ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₇ fzero (fsuc fzero) fzero = refl
eqA₇₇ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₇ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₇ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₇ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₇ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₇ (fsuc fzero) fzero fzero = refl
eqA₇₇ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₇ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₇ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₇ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₇ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₇ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₇ : ∀ k i j → (mm₃ (mm₃ L̂₇₇ (C₇₇ k)) R̂₇₇) i j ≡ (B₁₇ k i j)
eqB₇₇ fzero fzero fzero = refl
eqB₇₇ fzero fzero (fsuc fzero) = refl
eqB₇₇ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₇ fzero (fsuc fzero) fzero = refl
eqB₇₇ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₇ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₇ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₇ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₇ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₇ (fsuc fzero) fzero fzero = refl
eqB₇₇ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₇ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₇ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₇ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₇ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₇ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 77 上的张量至少 12 项
V₇₇-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₇) r → 12 ≤ r
V₇₇-bound r ρ = V₁₇-bound r (transport-mat C₇₇ L̂₇₇ R̂₇₇ B₁₇ eqB₇₇ (restrict-basis B₇₇ A₇₇ C₇₇ eqA₇₇ ρ))

--------------------------------------------------------------------------------
-- §20 轨道 78
--------------------------------------------------------------------------------
-- V = span{002010000; 010200100; 020100001}（6 条约束的零空间）, 界 12; 加一条约束 011000100 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 110001100, q_t = 000000000, s_r = 002212020（无转置）
B₇₈ : Fin 3 → Mat₃
B₇₈ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₇₈ (fsuc fzero) i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₇₈ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₇₈ : Mat₃
L₇₈ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₇₈ : Mat₃
R₇₈ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₇₈ : Mat₃
L̂₇₈ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₇₈ : Mat₃
R̂₇₈ i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₇₈ : Fin 2 → Mat₃
C₇₈ k = (mm₃ L₇₈ (mm₃ (B₁₇ k) R₇₈))
A₇₈ : Fin 2 → Fin 3 → Trit
A₇₈ fzero = vec₃ T₁ T₀ T₂
A₇₈ (fsuc fzero) = vec₃ T₀ T₁ T₂

eqA₇₈ : ∀ k i j → sumFin (λ l → (A₇₈ k l) ⊗ (B₇₈ l i j)) ≡ (C₇₈ k i j)
eqA₇₈ fzero fzero fzero = refl
eqA₇₈ fzero fzero (fsuc fzero) = refl
eqA₇₈ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₇₈ fzero (fsuc fzero) fzero = refl
eqA₇₈ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₇₈ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₈ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₇₈ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₈ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₇₈ (fsuc fzero) fzero fzero = refl
eqA₇₈ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₇₈ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₇₈ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₇₈ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₇₈ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₇₈ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₇₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₇₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₈ : ∀ k i j → (mm₃ (mm₃ L̂₇₈ (C₇₈ k)) R̂₇₈) i j ≡ (B₁₇ k i j)
eqB₇₈ fzero fzero fzero = refl
eqB₇₈ fzero fzero (fsuc fzero) = refl
eqB₇₈ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₇₈ fzero (fsuc fzero) fzero = refl
eqB₇₈ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₇₈ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₈ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₇₈ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₈ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₇₈ (fsuc fzero) fzero fzero = refl
eqB₇₈ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₇₈ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₇₈ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₇₈ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₇₈ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₇₈ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₇₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₇₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 78 上的张量至少 12 项
V₇₈-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₈) r → 12 ≤ r
V₇₈-bound r ρ = V₁₇-bound r (transport-mat C₇₈ L̂₇₈ R̂₇₈ B₁₇ eqB₇₈ (restrict-basis B₇₈ A₇₈ C₇₈ eqA₇₈ ρ))

--------------------------------------------------------------------------------
-- §21 轨道 80
--------------------------------------------------------------------------------
-- V = span{020100000; 002010100; 000002011}（6 条约束的零空间）, 界 12; 加一条约束 011001000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 222010100, q_t = 000000000, s_r = 021220120（无转置）
B₈₀ : Fin 3 → Mat₃
B₈₀ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₈₀ (fsuc fzero) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₈₀ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₈₀ : Mat₃
L₈₀ i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₈₀ : Mat₃
R₈₀ i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₀ : Mat₃
L̂₈₀ i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₈₀ : Mat₃
R̂₈₀ i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₈₀ : Fin 2 → Mat₃
C₈₀ k = (mm₃ L₈₀ (mm₃ (B₁₇ k) R₈₀))
A₈₀ : Fin 2 → Fin 3 → Trit
A₈₀ fzero = vec₃ T₁ T₀ T₂
A₈₀ (fsuc fzero) = vec₃ T₁ T₁ T₁

eqA₈₀ : ∀ k i j → sumFin (λ l → (A₈₀ k l) ⊗ (B₈₀ l i j)) ≡ (C₈₀ k i j)
eqA₈₀ fzero fzero fzero = refl
eqA₈₀ fzero fzero (fsuc fzero) = refl
eqA₈₀ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₀ fzero (fsuc fzero) fzero = refl
eqA₈₀ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₀ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₀ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₀ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₀ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₀ (fsuc fzero) fzero fzero = refl
eqA₈₀ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₀ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₀ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₀ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₀ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₀ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₀ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₀ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₀ : ∀ k i j → (mm₃ (mm₃ L̂₈₀ (C₈₀ k)) R̂₈₀) i j ≡ (B₁₇ k i j)
eqB₈₀ fzero fzero fzero = refl
eqB₈₀ fzero fzero (fsuc fzero) = refl
eqB₈₀ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₀ fzero (fsuc fzero) fzero = refl
eqB₈₀ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₀ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₀ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₀ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₀ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₀ (fsuc fzero) fzero fzero = refl
eqB₈₀ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₀ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₀ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₀ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₀ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₀ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₀ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₀ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 80 上的张量至少 12 项
V₈₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₀) r → 12 ≤ r
V₈₀-bound r ρ = V₁₇-bound r (transport-mat C₈₀ L̂₈₀ R̂₈₀ B₁₇ eqB₈₀ (restrict-basis B₈₀ A₈₀ C₈₀ eqA₈₀ ρ))

--------------------------------------------------------------------------------
-- §22 轨道 81
--------------------------------------------------------------------------------
-- V = span{020100000; 002010110; 001022201}（6 条约束的零空间）, 界 12; 加一条约束 020001000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 011020100, q_t = 000000000, s_r = 212100022（无转置）
B₈₁ : Fin 3 → Mat₃
B₈₁ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₈₁ (fsuc fzero) i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₈₁ (fsuc (fsuc fzero)) i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₈₁ : Mat₃
L₈₁ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₈₁ : Mat₃
R₈₁ i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₁ : Mat₃
L̂₈₁ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₈₁ : Mat₃
R̂₈₁ i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₈₁ : Fin 2 → Mat₃
C₈₁ k = (mm₃ L₈₁ (mm₃ (B₁₇ k) R₈₁))
A₈₁ : Fin 2 → Fin 3 → Trit
A₈₁ fzero = vec₃ T₁ T₀ T₁
A₈₁ (fsuc fzero) = vec₃ T₂ T₁ T₂

eqA₈₁ : ∀ k i j → sumFin (λ l → (A₈₁ k l) ⊗ (B₈₁ l i j)) ≡ (C₈₁ k i j)
eqA₈₁ fzero fzero fzero = refl
eqA₈₁ fzero fzero (fsuc fzero) = refl
eqA₈₁ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₁ fzero (fsuc fzero) fzero = refl
eqA₈₁ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₁ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₁ (fsuc fzero) fzero fzero = refl
eqA₈₁ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₁ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₁ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₁ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₁ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₁ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₁ : ∀ k i j → (mm₃ (mm₃ L̂₈₁ (C₈₁ k)) R̂₈₁) i j ≡ (B₁₇ k i j)
eqB₈₁ fzero fzero fzero = refl
eqB₈₁ fzero fzero (fsuc fzero) = refl
eqB₈₁ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₁ fzero (fsuc fzero) fzero = refl
eqB₈₁ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₁ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₁ (fsuc fzero) fzero fzero = refl
eqB₈₁ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₁ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₁ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₁ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₁ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₁ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 81 上的张量至少 12 项
V₈₁-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₁) r → 12 ≤ r
V₈₁-bound r ρ = V₁₇-bound r (transport-mat C₈₁ L̂₈₁ R̂₈₁ B₁₇ eqB₈₁ (restrict-basis B₈₁ A₈₁ C₈₁ eqA₈₁ ρ))

--------------------------------------------------------------------------------
-- §23 轨道 82
--------------------------------------------------------------------------------
-- V = span{002010100; 000001010; 020100001}（6 条约束的零空间）, 界 12; 加一条约束 020001000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 111012100, q_t = 000000000, s_r = 002210222（无转置）
B₈₂ : Fin 3 → Mat₃
B₈₂ fzero i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₈₂ (fsuc fzero) i j = ((T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₈₂ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₈₂ : Mat₃
L₈₂ i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₈₂ : Mat₃
R₈₂ i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₈₂ : Mat₃
L̂₈₂ i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₈₂ : Mat₃
R̂₈₂ i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₈₂ : Fin 2 → Mat₃
C₈₂ k = (mm₃ L₈₂ (mm₃ (B₁₇ k) R₈₂))
A₈₂ : Fin 2 → Fin 3 → Trit
A₈₂ fzero = vec₃ T₁ T₂ T₁
A₈₂ (fsuc fzero) = vec₃ T₀ T₂ T₁

eqA₈₂ : ∀ k i j → sumFin (λ l → (A₈₂ k l) ⊗ (B₈₂ l i j)) ≡ (C₈₂ k i j)
eqA₈₂ fzero fzero fzero = refl
eqA₈₂ fzero fzero (fsuc fzero) = refl
eqA₈₂ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₂ fzero (fsuc fzero) fzero = refl
eqA₈₂ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₂ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₂ (fsuc fzero) fzero fzero = refl
eqA₈₂ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₂ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₂ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₂ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₂ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₂ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₂ : ∀ k i j → (mm₃ (mm₃ L̂₈₂ (C₈₂ k)) R̂₈₂) i j ≡ (B₁₇ k i j)
eqB₈₂ fzero fzero fzero = refl
eqB₈₂ fzero fzero (fsuc fzero) = refl
eqB₈₂ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₂ fzero (fsuc fzero) fzero = refl
eqB₈₂ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₂ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₂ (fsuc fzero) fzero fzero = refl
eqB₈₂ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₂ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₂ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₂ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₂ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₂ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 82 上的张量至少 12 项
V₈₂-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₂) r → 12 ≤ r
V₈₂-bound r ρ = V₁₇-bound r (transport-mat C₈₂ L̂₈₂ R̂₈₂ B₁₇ eqB₈₂ (restrict-basis B₈₂ A₈₂ C₈₂ eqA₈₂ ρ))

--------------------------------------------------------------------------------
-- §24 轨道 83
--------------------------------------------------------------------------------
-- V = span{002010000; 000002100; 020100001}（6 条约束的零空间）, 界 12; 加一条约束 021001000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 111002100, q_t = 000000000, s_r = 212022120（无转置）
B₈₃ : Fin 3 → Mat₃
B₈₃ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₈₃ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₈₃ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₈₃ : Mat₃
L₈₃ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₈₃ : Mat₃
R₈₃ i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₃ : Mat₃
L̂₈₃ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₈₃ : Mat₃
R̂₈₃ i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₈₃ : Fin 2 → Mat₃
C₈₃ k = (mm₃ L₈₃ (mm₃ (B₁₇ k) R₈₃))
A₈₃ : Fin 2 → Fin 3 → Trit
A₈₃ fzero = vec₃ T₀ T₂ T₂
A₈₃ (fsuc fzero) = vec₃ T₁ T₀ T₁

eqA₈₃ : ∀ k i j → sumFin (λ l → (A₈₃ k l) ⊗ (B₈₃ l i j)) ≡ (C₈₃ k i j)
eqA₈₃ fzero fzero fzero = refl
eqA₈₃ fzero fzero (fsuc fzero) = refl
eqA₈₃ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₃ fzero (fsuc fzero) fzero = refl
eqA₈₃ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₃ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₃ (fsuc fzero) fzero fzero = refl
eqA₈₃ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₃ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₃ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₃ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₃ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₃ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₃ : ∀ k i j → (mm₃ (mm₃ L̂₈₃ (C₈₃ k)) R̂₈₃) i j ≡ (B₁₇ k i j)
eqB₈₃ fzero fzero fzero = refl
eqB₈₃ fzero fzero (fsuc fzero) = refl
eqB₈₃ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₃ fzero (fsuc fzero) fzero = refl
eqB₈₃ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₃ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₃ (fsuc fzero) fzero fzero = refl
eqB₈₃ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₃ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₃ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₃ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₃ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₃ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 83 上的张量至少 12 项
V₈₃-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₃) r → 12 ≤ r
V₈₃-bound r ρ = V₁₇-bound r (transport-mat C₈₃ L̂₈₃ R̂₈₃ B₁₇ eqB₈₃ (restrict-basis B₈₃ A₈₃ C₈₃ eqA₈₃ ρ))

--------------------------------------------------------------------------------
-- §25 轨道 84
--------------------------------------------------------------------------------
-- V = span{002010000; 000002100; 010200001}（6 条约束的零空间）, 界 12; 加一条约束 001001000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 002020100, q_t = 000000000, s_r = 020200012（无转置）
B₈₄ : Fin 3 → Mat₃
B₈₄ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₈₄ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₈₄ (fsuc (fsuc fzero)) i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₈₄ : Mat₃
L₈₄ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₈₄ : Mat₃
R₈₄ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₄ : Mat₃
L̂₈₄ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₈₄ : Mat₃
R̂₈₄ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₈₄ : Fin 2 → Mat₃
C₈₄ k = (mm₃ L₈₄ (mm₃ (B₁₇ k) R₈₄))
A₈₄ : Fin 2 → Fin 3 → Trit
A₈₄ fzero = vec₃ T₁ T₂ T₂
A₈₄ (fsuc fzero) = vec₃ T₁ T₂ T₀

eqA₈₄ : ∀ k i j → sumFin (λ l → (A₈₄ k l) ⊗ (B₈₄ l i j)) ≡ (C₈₄ k i j)
eqA₈₄ fzero fzero fzero = refl
eqA₈₄ fzero fzero (fsuc fzero) = refl
eqA₈₄ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₄ fzero (fsuc fzero) fzero = refl
eqA₈₄ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₄ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₄ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₄ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₄ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₄ (fsuc fzero) fzero fzero = refl
eqA₈₄ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₄ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₄ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₄ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₄ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₄ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₄ : ∀ k i j → (mm₃ (mm₃ L̂₈₄ (C₈₄ k)) R̂₈₄) i j ≡ (B₁₇ k i j)
eqB₈₄ fzero fzero fzero = refl
eqB₈₄ fzero fzero (fsuc fzero) = refl
eqB₈₄ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₄ fzero (fsuc fzero) fzero = refl
eqB₈₄ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₄ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₄ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₄ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₄ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₄ (fsuc fzero) fzero fzero = refl
eqB₈₄ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₄ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₄ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₄ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₄ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₄ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 84 上的张量至少 12 项
V₈₄-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₄) r → 12 ≤ r
V₈₄-bound r ρ = V₁₇-bound r (transport-mat C₈₄ L̂₈₄ R̂₈₄ B₁₇ eqB₈₄ (restrict-basis B₈₄ A₈₄ C₈₄ eqA₈₄ ρ))

--------------------------------------------------------------------------------
-- §26 轨道 85
--------------------------------------------------------------------------------
-- V = span{012210000; 000002100; 020100001}（6 条约束的零空间）, 界 12; 加一条约束 001001000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 020021100, q_t = 000000000, s_r = 201100020（无转置）
B₈₅ : Fin 3 → Mat₃
B₈₅ fzero i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₈₅ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₈₅ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₈₅ : Mat₃
L₈₅ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₈₅ : Mat₃
R₈₅ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₈₅ : Mat₃
L̂₈₅ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₈₅ : Mat₃
R̂₈₅ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₈₅ : Fin 2 → Mat₃
C₈₅ k = (mm₃ L₈₅ (mm₃ (B₁₇ k) R₈₅))
A₈₅ : Fin 2 → Fin 3 → Trit
A₈₅ fzero = vec₃ T₂ T₁ T₂
A₈₅ (fsuc fzero) = vec₃ T₀ T₀ T₁

eqA₈₅ : ∀ k i j → sumFin (λ l → (A₈₅ k l) ⊗ (B₈₅ l i j)) ≡ (C₈₅ k i j)
eqA₈₅ fzero fzero fzero = refl
eqA₈₅ fzero fzero (fsuc fzero) = refl
eqA₈₅ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₅ fzero (fsuc fzero) fzero = refl
eqA₈₅ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₅ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₅ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₅ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₅ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₅ (fsuc fzero) fzero fzero = refl
eqA₈₅ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₅ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₅ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₅ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₅ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₅ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₅ : ∀ k i j → (mm₃ (mm₃ L̂₈₅ (C₈₅ k)) R̂₈₅) i j ≡ (B₁₇ k i j)
eqB₈₅ fzero fzero fzero = refl
eqB₈₅ fzero fzero (fsuc fzero) = refl
eqB₈₅ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₅ fzero (fsuc fzero) fzero = refl
eqB₈₅ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₅ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₅ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₅ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₅ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₅ (fsuc fzero) fzero fzero = refl
eqB₈₅ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₅ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₅ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₅ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₅ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₅ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 85 上的张量至少 12 项
V₈₅-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₅) r → 12 ≤ r
V₈₅-bound r ρ = V₁₇-bound r (transport-mat C₈₅ L̂₈₅ R̂₈₅ B₁₇ eqB₈₅ (restrict-basis B₈₅ A₈₅ C₈₅ eqA₈₅ ρ))

--------------------------------------------------------------------------------
-- §27 轨道 86
--------------------------------------------------------------------------------
-- V = span{022110000; 000002100; 010200001}（6 条约束的零空间）, 界 12; 加一条约束 002001000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 212002100, q_t = 000000000, s_r = 022112212（无转置）
B₈₆ : Fin 3 → Mat₃
B₈₆ fzero i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₈₆ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₈₆ (fsuc (fsuc fzero)) i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₈₆ : Mat₃
L₈₆ i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₈₆ : Mat₃
R₈₆ i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₆ : Mat₃
L̂₈₆ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₈₆ : Mat₃
R̂₈₆ i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₈₆ : Fin 2 → Mat₃
C₈₆ k = (mm₃ L₈₆ (mm₃ (B₁₇ k) R₈₆))
A₈₆ : Fin 2 → Fin 3 → Trit
A₈₆ fzero = vec₃ T₁ T₁ T₁
A₈₆ (fsuc fzero) = vec₃ T₂ T₂ T₁

eqA₈₆ : ∀ k i j → sumFin (λ l → (A₈₆ k l) ⊗ (B₈₆ l i j)) ≡ (C₈₆ k i j)
eqA₈₆ fzero fzero fzero = refl
eqA₈₆ fzero fzero (fsuc fzero) = refl
eqA₈₆ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₆ fzero (fsuc fzero) fzero = refl
eqA₈₆ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₆ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₆ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₆ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₆ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₆ (fsuc fzero) fzero fzero = refl
eqA₈₆ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₆ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₆ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₆ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₆ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₆ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₆ : ∀ k i j → (mm₃ (mm₃ L̂₈₆ (C₈₆ k)) R̂₈₆) i j ≡ (B₁₇ k i j)
eqB₈₆ fzero fzero fzero = refl
eqB₈₆ fzero fzero (fsuc fzero) = refl
eqB₈₆ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₆ fzero (fsuc fzero) fzero = refl
eqB₈₆ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₆ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₆ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₆ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₆ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₆ (fsuc fzero) fzero fzero = refl
eqB₈₆ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₆ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₆ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₆ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₆ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₆ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 86 上的张量至少 12 项
V₈₆-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₆) r → 12 ≤ r
V₈₆-bound r ρ = V₁₇-bound r (transport-mat C₈₆ L̂₈₆ R̂₈₆ B₁₇ eqB₈₆ (restrict-basis B₈₆ A₈₆ C₈₆ eqA₈₆ ρ))

--------------------------------------------------------------------------------
-- §28 轨道 87
--------------------------------------------------------------------------------
-- V = span{002010000; 010202100; 020100001}（6 条约束的零空间）, 界 12; 加一条约束 011001000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 022001100, q_t = 000000000, s_r = 221100202（无转置）
B₈₇ : Fin 3 → Mat₃
B₈₇ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₈₇ (fsuc fzero) i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₈₇ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₈₇ : Mat₃
L₈₇ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₈₇ : Mat₃
R₈₇ i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₇ : Mat₃
L̂₈₇ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₈₇ : Mat₃
R̂₈₇ i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₈₇ : Fin 2 → Mat₃
C₈₇ k = (mm₃ L₈₇ (mm₃ (B₁₇ k) R₈₇))
A₈₇ : Fin 2 → Fin 3 → Trit
A₈₇ fzero = vec₃ T₀ T₂ T₀
A₈₇ (fsuc fzero) = vec₃ T₁ T₁ T₂

eqA₈₇ : ∀ k i j → sumFin (λ l → (A₈₇ k l) ⊗ (B₈₇ l i j)) ≡ (C₈₇ k i j)
eqA₈₇ fzero fzero fzero = refl
eqA₈₇ fzero fzero (fsuc fzero) = refl
eqA₈₇ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₇ fzero (fsuc fzero) fzero = refl
eqA₈₇ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₇ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₇ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₇ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₇ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₇ (fsuc fzero) fzero fzero = refl
eqA₈₇ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₇ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₇ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₇ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₇ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₇ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₇ : ∀ k i j → (mm₃ (mm₃ L̂₈₇ (C₈₇ k)) R̂₈₇) i j ≡ (B₁₇ k i j)
eqB₈₇ fzero fzero fzero = refl
eqB₈₇ fzero fzero (fsuc fzero) = refl
eqB₈₇ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₇ fzero (fsuc fzero) fzero = refl
eqB₈₇ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₇ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₇ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₇ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₇ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₇ (fsuc fzero) fzero fzero = refl
eqB₈₇ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₇ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₇ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₇ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₇ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₇ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 87 上的张量至少 12 项
V₈₇-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₇) r → 12 ≤ r
V₈₇-bound r ρ = V₁₇-bound r (transport-mat C₈₇ L̂₈₇ R̂₈₇ B₁₇ eqB₈₇ (restrict-basis B₈₇ A₈₇ C₈₇ eqA₈₇ ρ))

--------------------------------------------------------------------------------
-- §29 轨道 89
--------------------------------------------------------------------------------
-- V = span{020100000; 001022100; 002010001}（6 条约束的零空间）, 界 12; 加一条约束 021001000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 111002100, q_t = 000000000, s_r = 212022120（无转置）
B₈₉ : Fin 3 → Mat₃
B₈₉ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₈₉ (fsuc fzero) i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₈₉ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₈₉ : Mat₃
L₈₉ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₈₉ : Mat₃
R₈₉ i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₈₉ : Mat₃
L̂₈₉ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₈₉ : Mat₃
R̂₈₉ i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₈₉ : Fin 2 → Mat₃
C₈₉ k = (mm₃ L₈₉ (mm₃ (B₁₇ k) R₈₉))
A₈₉ : Fin 2 → Fin 3 → Trit
A₈₉ fzero = vec₃ T₂ T₂ T₂
A₈₉ (fsuc fzero) = vec₃ T₁ T₀ T₁

eqA₈₉ : ∀ k i j → sumFin (λ l → (A₈₉ k l) ⊗ (B₈₉ l i j)) ≡ (C₈₉ k i j)
eqA₈₉ fzero fzero fzero = refl
eqA₈₉ fzero fzero (fsuc fzero) = refl
eqA₈₉ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₈₉ fzero (fsuc fzero) fzero = refl
eqA₈₉ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₈₉ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₉ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₈₉ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₉ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₈₉ (fsuc fzero) fzero fzero = refl
eqA₈₉ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₈₉ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₈₉ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₈₉ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₈₉ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₈₉ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₈₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₈₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₉ : ∀ k i j → (mm₃ (mm₃ L̂₈₉ (C₈₉ k)) R̂₈₉) i j ≡ (B₁₇ k i j)
eqB₈₉ fzero fzero fzero = refl
eqB₈₉ fzero fzero (fsuc fzero) = refl
eqB₈₉ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₈₉ fzero (fsuc fzero) fzero = refl
eqB₈₉ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₈₉ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₉ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₈₉ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₉ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₈₉ (fsuc fzero) fzero fzero = refl
eqB₈₉ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₈₉ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₈₉ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₈₉ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₈₉ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₈₉ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₈₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₈₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 89 上的张量至少 12 项
V₈₉-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₉) r → 12 ≤ r
V₈₉-bound r ρ = V₁₇-bound r (transport-mat C₈₉ L̂₈₉ R̂₈₉ B₁₇ eqB₈₉ (restrict-basis B₈₉ A₈₉ C₈₉ eqA₈₉ ρ))

--------------------------------------------------------------------------------
-- §30 轨道 90
--------------------------------------------------------------------------------
-- V = span{012210000; 010202100; 020100001}（6 条约束的零空间）, 界 12; 加一条约束 002001000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 010012100, q_t = 000000000, s_r = 102200020（无转置）
B₉₀ : Fin 3 → Mat₃
B₉₀ fzero i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₉₀ (fsuc fzero) i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₉₀ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₉₀ : Mat₃
L₉₀ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₉₀ : Mat₃
R₉₀ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₉₀ : Mat₃
L̂₉₀ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₉₀ : Mat₃
R̂₉₀ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₉₀ : Fin 2 → Mat₃
C₉₀ k = (mm₃ L₉₀ (mm₃ (B₁₇ k) R₉₀))
A₉₀ : Fin 2 → Fin 3 → Trit
A₉₀ fzero = vec₃ T₁ T₁ T₂
A₉₀ (fsuc fzero) = vec₃ T₀ T₀ T₁

eqA₉₀ : ∀ k i j → sumFin (λ l → (A₉₀ k l) ⊗ (B₉₀ l i j)) ≡ (C₉₀ k i j)
eqA₉₀ fzero fzero fzero = refl
eqA₉₀ fzero fzero (fsuc fzero) = refl
eqA₉₀ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₉₀ fzero (fsuc fzero) fzero = refl
eqA₉₀ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₉₀ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₀ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₉₀ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₀ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₉₀ (fsuc fzero) fzero fzero = refl
eqA₉₀ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₉₀ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₉₀ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₉₀ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₉₀ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₀ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₉₀ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₀ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₀ : ∀ k i j → (mm₃ (mm₃ L̂₉₀ (C₉₀ k)) R̂₉₀) i j ≡ (B₁₇ k i j)
eqB₉₀ fzero fzero fzero = refl
eqB₉₀ fzero fzero (fsuc fzero) = refl
eqB₉₀ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₉₀ fzero (fsuc fzero) fzero = refl
eqB₉₀ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₉₀ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₀ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₉₀ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₀ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₀ (fsuc fzero) fzero fzero = refl
eqB₉₀ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₉₀ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₉₀ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₉₀ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₉₀ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₀ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₉₀ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₀ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 90 上的张量至少 12 项
V₉₀-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₀) r → 12 ≤ r
V₉₀-bound r ρ = V₁₇-bound r (transport-mat C₉₀ L̂₉₀ R̂₉₀ B₁₇ eqB₉₀ (restrict-basis B₉₀ A₉₀ C₉₀ eqA₉₀ ρ))

--------------------------------------------------------------------------------
-- §31 轨道 91
--------------------------------------------------------------------------------
-- V = span{022110000; 020102100; 010200001}（6 条约束的零空间）, 界 12; 加一条约束 001001000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 002020100, q_t = 000000000, s_r = 020200012（无转置）
B₉₁ : Fin 3 → Mat₃
B₉₁ fzero i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₉₁ (fsuc fzero) i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₉₁ (fsuc (fsuc fzero)) i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₉₁ : Mat₃
L₉₁ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₉₁ : Mat₃
R₉₁ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₉₁ : Mat₃
L̂₉₁ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₉₁ : Mat₃
R̂₉₁ i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₉₁ : Fin 2 → Mat₃
C₉₁ k = (mm₃ L₉₁ (mm₃ (B₁₇ k) R₉₁))
A₉₁ : Fin 2 → Fin 3 → Trit
A₉₁ fzero = vec₃ T₁ T₂ T₂
A₉₁ (fsuc fzero) = vec₃ T₁ T₂ T₀

eqA₉₁ : ∀ k i j → sumFin (λ l → (A₉₁ k l) ⊗ (B₉₁ l i j)) ≡ (C₉₁ k i j)
eqA₉₁ fzero fzero fzero = refl
eqA₉₁ fzero fzero (fsuc fzero) = refl
eqA₉₁ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₉₁ fzero (fsuc fzero) fzero = refl
eqA₉₁ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₉₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₁ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₉₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₉₁ (fsuc fzero) fzero fzero = refl
eqA₉₁ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₉₁ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₉₁ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₉₁ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₉₁ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₁ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₉₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₁ : ∀ k i j → (mm₃ (mm₃ L̂₉₁ (C₉₁ k)) R̂₉₁) i j ≡ (B₁₇ k i j)
eqB₉₁ fzero fzero fzero = refl
eqB₉₁ fzero fzero (fsuc fzero) = refl
eqB₉₁ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₉₁ fzero (fsuc fzero) fzero = refl
eqB₉₁ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₉₁ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₁ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₉₁ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₁ (fsuc fzero) fzero fzero = refl
eqB₉₁ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₉₁ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₉₁ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₉₁ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₉₁ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₁ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₉₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 91 上的张量至少 12 项
V₉₁-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₁) r → 12 ≤ r
V₉₁-bound r ρ = V₁₇-bound r (transport-mat C₉₁ L̂₉₁ R̂₉₁ B₁₇ eqB₉₁ (restrict-basis B₉₁ A₉₁ C₉₁ eqA₉₁ ρ))

--------------------------------------------------------------------------------
-- §32 轨道 92
--------------------------------------------------------------------------------
-- V = span{002010000; 010202100; 010200001}（6 条约束的零空间）, 界 11; 加一条约束 001000000 后的超平面是目标轨道 16（backtracking, 界 11）
-- 见证 q_l = 100011010, q_t = 000000000, s_r = 101002020（无转置）
B₉₂ : Fin 3 → Mat₃
B₉₂ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₉₂ (fsuc fzero) i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₉₂ (fsuc (fsuc fzero)) i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₉₂ : Mat₃
L₉₂ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₉₂ : Mat₃
R₉₂ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₉₂ : Mat₃
L̂₉₂ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₉₂ : Mat₃
R̂₉₂ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₉₂ : Fin 2 → Mat₃
C₉₂ k = (mm₃ L₉₂ (mm₃ (B₁₆ k) R₉₂))
A₉₂ : Fin 2 → Fin 3 → Trit
A₉₂ fzero = vec₃ T₀ T₂ T₁
A₉₂ (fsuc fzero) = vec₃ T₀ T₁ T₀

eqA₉₂ : ∀ k i j → sumFin (λ l → (A₉₂ k l) ⊗ (B₉₂ l i j)) ≡ (C₉₂ k i j)
eqA₉₂ fzero fzero fzero = refl
eqA₉₂ fzero fzero (fsuc fzero) = refl
eqA₉₂ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₉₂ fzero (fsuc fzero) fzero = refl
eqA₉₂ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₉₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₂ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₉₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₉₂ (fsuc fzero) fzero fzero = refl
eqA₉₂ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₉₂ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₉₂ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₉₂ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₉₂ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₂ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₉₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₂ : ∀ k i j → (mm₃ (mm₃ L̂₉₂ (C₉₂ k)) R̂₉₂) i j ≡ (B₁₆ k i j)
eqB₉₂ fzero fzero fzero = refl
eqB₉₂ fzero fzero (fsuc fzero) = refl
eqB₉₂ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₉₂ fzero (fsuc fzero) fzero = refl
eqB₉₂ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₉₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₂ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₉₂ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₂ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₂ (fsuc fzero) fzero fzero = refl
eqB₉₂ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₉₂ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₉₂ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₉₂ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₉₂ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₂ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₉₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₂ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 92 上的张量至少 11 项
V₉₂-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₂) r → 11 ≤ r
V₉₂-bound r ρ = V₁₆-bound r (transport-mat C₉₂ L̂₉₂ R̂₉₂ B₁₆ eqB₉₂ (restrict-basis B₉₂ A₉₂ C₉₂ eqA₉₂ ρ))

--------------------------------------------------------------------------------
-- §33 轨道 93
--------------------------------------------------------------------------------
-- V = span{020100000; 002012100; 002010001}（6 条约束的零空间）, 界 12; 加一条约束 011001000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 011001100, q_t = 000000000, s_r = 221100022（无转置）
B₉₃ : Fin 3 → Mat₃
B₉₃ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₉₃ (fsuc fzero) i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₉₃ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₉₃ : Mat₃
L₉₃ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₉₃ : Mat₃
R₉₃ i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₉₃ : Mat₃
L̂₉₃ i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₉₃ : Mat₃
R̂₉₃ i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₉₃ : Fin 2 → Mat₃
C₉₃ k = (mm₃ L₉₃ (mm₃ (B₁₇ k) R₉₃))
A₉₃ : Fin 2 → Fin 3 → Trit
A₉₃ fzero = vec₃ T₂ T₀ T₁
A₉₃ (fsuc fzero) = vec₃ T₂ T₂ T₀

eqA₉₃ : ∀ k i j → sumFin (λ l → (A₉₃ k l) ⊗ (B₉₃ l i j)) ≡ (C₉₃ k i j)
eqA₉₃ fzero fzero fzero = refl
eqA₉₃ fzero fzero (fsuc fzero) = refl
eqA₉₃ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₉₃ fzero (fsuc fzero) fzero = refl
eqA₉₃ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₉₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₃ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₉₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₉₃ (fsuc fzero) fzero fzero = refl
eqA₉₃ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₉₃ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₉₃ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₉₃ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₉₃ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₃ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₉₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₃ : ∀ k i j → (mm₃ (mm₃ L̂₉₃ (C₉₃ k)) R̂₉₃) i j ≡ (B₁₇ k i j)
eqB₉₃ fzero fzero fzero = refl
eqB₉₃ fzero fzero (fsuc fzero) = refl
eqB₉₃ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₉₃ fzero (fsuc fzero) fzero = refl
eqB₉₃ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₉₃ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₃ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₉₃ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₃ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₃ (fsuc fzero) fzero fzero = refl
eqB₉₃ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₉₃ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₉₃ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₉₃ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₉₃ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₃ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₉₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₃ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 93 上的张量至少 12 项
V₉₃-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₃) r → 12 ≤ r
V₉₃-bound r ρ = V₁₇-bound r (transport-mat C₉₃ L̂₉₃ R̂₉₃ B₁₇ eqB₉₃ (restrict-basis B₉₃ A₉₃ C₉₃ eqA₉₃ ρ))

--------------------------------------------------------------------------------
-- §34 轨道 94
--------------------------------------------------------------------------------
-- V = span{012210000; 020102100; 020100001}（6 条约束的零空间）, 界 12; 加一条约束 021001000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 121010100, q_t = 000000000, s_r = 010001112（无转置）
B₉₄ : Fin 3 → Mat₃
B₉₄ fzero i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₉₄ (fsuc fzero) i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₉₄ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₉₄ : Mat₃
L₉₄ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₉₄ : Mat₃
R₉₄ i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₉₄ : Mat₃
L̂₉₄ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₉₄ : Mat₃
R̂₉₄ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₉₄ : Fin 2 → Mat₃
C₉₄ k = (mm₃ L₉₄ (mm₃ (B₁₇ k) R₉₄))
A₉₄ : Fin 2 → Fin 3 → Trit
A₉₄ fzero = vec₃ T₁ T₁ T₂
A₉₄ (fsuc fzero) = vec₃ T₁ T₂ T₂

eqA₉₄ : ∀ k i j → sumFin (λ l → (A₉₄ k l) ⊗ (B₉₄ l i j)) ≡ (C₉₄ k i j)
eqA₉₄ fzero fzero fzero = refl
eqA₉₄ fzero fzero (fsuc fzero) = refl
eqA₉₄ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₉₄ fzero (fsuc fzero) fzero = refl
eqA₉₄ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₉₄ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₄ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₉₄ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₄ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₉₄ (fsuc fzero) fzero fzero = refl
eqA₉₄ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₉₄ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₉₄ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₉₄ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₉₄ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₄ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₉₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₄ : ∀ k i j → (mm₃ (mm₃ L̂₉₄ (C₉₄ k)) R̂₉₄) i j ≡ (B₁₇ k i j)
eqB₉₄ fzero fzero fzero = refl
eqB₉₄ fzero fzero (fsuc fzero) = refl
eqB₉₄ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₉₄ fzero (fsuc fzero) fzero = refl
eqB₉₄ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₉₄ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₄ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₉₄ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₄ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₄ (fsuc fzero) fzero fzero = refl
eqB₉₄ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₉₄ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₉₄ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₉₄ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₉₄ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₄ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₉₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₄ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 94 上的张量至少 12 项
V₉₄-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₄) r → 12 ≤ r
V₉₄-bound r ρ = V₁₇-bound r (transport-mat C₉₄ L̂₉₄ R̂₉₄ B₁₇ eqB₉₄ (restrict-basis B₉₄ A₉₄ C₉₄ eqA₉₄ ρ))

--------------------------------------------------------------------------------
-- §35 轨道 95
--------------------------------------------------------------------------------
-- V = span{022110000; 010202100; 010200001}（6 条约束的零空间）, 界 12; 加一条约束 001001000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 221001100, q_t = 000000000, s_r = 012122222（无转置）
B₉₅ : Fin 3 → Mat₃
B₉₅ fzero i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₉₅ (fsuc fzero) i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₉₅ (fsuc (fsuc fzero)) i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₉₅ : Mat₃
L₉₅ i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₉₅ : Mat₃
R₉₅ i j = ((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₉₅ : Mat₃
L̂₉₅ i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₉₅ : Mat₃
R̂₉₅ i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₉₅ : Fin 2 → Mat₃
C₉₅ k = (mm₃ L₉₅ (mm₃ (B₁₇ k) R₉₅))
A₉₅ : Fin 2 → Fin 3 → Trit
A₉₅ fzero = vec₃ T₁ T₂ T₂
A₉₅ (fsuc fzero) = vec₃ T₂ T₁ T₂

eqA₉₅ : ∀ k i j → sumFin (λ l → (A₉₅ k l) ⊗ (B₉₅ l i j)) ≡ (C₉₅ k i j)
eqA₉₅ fzero fzero fzero = refl
eqA₉₅ fzero fzero (fsuc fzero) = refl
eqA₉₅ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₉₅ fzero (fsuc fzero) fzero = refl
eqA₉₅ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₉₅ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₅ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₉₅ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₅ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₉₅ (fsuc fzero) fzero fzero = refl
eqA₉₅ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₉₅ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₉₅ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₉₅ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₉₅ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₅ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₉₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₅ : ∀ k i j → (mm₃ (mm₃ L̂₉₅ (C₉₅ k)) R̂₉₅) i j ≡ (B₁₇ k i j)
eqB₉₅ fzero fzero fzero = refl
eqB₉₅ fzero fzero (fsuc fzero) = refl
eqB₉₅ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₉₅ fzero (fsuc fzero) fzero = refl
eqB₉₅ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₉₅ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₅ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₉₅ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₅ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₅ (fsuc fzero) fzero fzero = refl
eqB₉₅ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₉₅ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₉₅ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₉₅ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₉₅ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₅ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₉₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 95 上的张量至少 12 项
V₉₅-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₅) r → 12 ≤ r
V₉₅-bound r ρ = V₁₇-bound r (transport-mat C₉₅ L̂₉₅ R̂₉₅ B₁₇ eqB₉₅ (restrict-basis B₉₅ A₉₅ C₉₅ eqA₉₅ ρ))

--------------------------------------------------------------------------------
-- §36 轨道 96
--------------------------------------------------------------------------------
-- V = span{012210000; 012200100; 020100001}（6 条约束的零空间）, 界 11; 加一条约束 001000000 后的超平面是目标轨道 13（backtracking, 界 11）
-- 见证 q_l = 100010001, q_t = 000000000, s_r = 002200020（无转置）
B₉₆ : Fin 3 → Mat₃
B₉₆ fzero i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₉₆ (fsuc fzero) i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₉₆ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₉₆ : Mat₃
L₉₆ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₉₆ : Mat₃
R₉₆ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₉₆ : Mat₃
L̂₉₆ i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₉₆ : Mat₃
R̂₉₆ i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₉₆ : Fin 2 → Mat₃
C₉₆ k = (mm₃ L₉₆ (mm₃ (B₁₃ k) R₉₆))
A₉₆ : Fin 2 → Fin 3 → Trit
A₉₆ fzero = vec₃ T₀ T₀ T₂
A₉₆ (fsuc fzero) = vec₃ T₁ T₂ T₀

eqA₉₆ : ∀ k i j → sumFin (λ l → (A₉₆ k l) ⊗ (B₉₆ l i j)) ≡ (C₉₆ k i j)
eqA₉₆ fzero fzero fzero = refl
eqA₉₆ fzero fzero (fsuc fzero) = refl
eqA₉₆ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₉₆ fzero (fsuc fzero) fzero = refl
eqA₉₆ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₉₆ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₆ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₉₆ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₆ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₉₆ (fsuc fzero) fzero fzero = refl
eqA₉₆ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₉₆ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₉₆ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₉₆ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₉₆ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₆ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₉₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₆ : ∀ k i j → (mm₃ (mm₃ L̂₉₆ (C₉₆ k)) R̂₉₆) i j ≡ (B₁₃ k i j)
eqB₉₆ fzero fzero fzero = refl
eqB₉₆ fzero fzero (fsuc fzero) = refl
eqB₉₆ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₉₆ fzero (fsuc fzero) fzero = refl
eqB₉₆ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₉₆ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₆ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₉₆ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₆ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₆ (fsuc fzero) fzero fzero = refl
eqB₉₆ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₉₆ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₉₆ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₉₆ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₉₆ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₆ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₉₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 96 上的张量至少 11 项
V₉₆-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₆) r → 11 ≤ r
V₉₆-bound r ρ = V₁₃-bound r (transport-mat C₉₆ L̂₉₆ R̂₉₆ B₁₃ eqB₉₆ (restrict-basis B₉₆ A₉₆ C₉₆ eqA₉₆ ρ))

--------------------------------------------------------------------------------
-- §37 轨道 97
--------------------------------------------------------------------------------
-- V = span{022110000; 002000100; 020100001}（6 条约束的零空间）, 界 11; 加一条约束 011000000 后的超平面是目标轨道 16（backtracking, 界 11）
-- 见证 q_l = 211011010, q_t = 000000000, s_r = 211222102（无转置）
B₉₇ : Fin 3 → Mat₃
B₉₇ fzero i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₉₇ (fsuc fzero) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₉₇ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₉₇ : Mat₃
L₉₇ i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₉₇ : Mat₃
R₉₇ i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₉₇ : Mat₃
L̂₉₇ i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₉₇ : Mat₃
R̂₉₇ i j = ((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₉₇ : Fin 2 → Mat₃
C₉₇ k = (mm₃ L₉₇ (mm₃ (B₁₆ k) R₉₇))
A₉₇ : Fin 2 → Fin 3 → Trit
A₉₇ fzero = vec₃ T₁ T₂ T₂
A₉₇ (fsuc fzero) = vec₃ T₀ T₁ T₂

eqA₉₇ : ∀ k i j → sumFin (λ l → (A₉₇ k l) ⊗ (B₉₇ l i j)) ≡ (C₉₇ k i j)
eqA₉₇ fzero fzero fzero = refl
eqA₉₇ fzero fzero (fsuc fzero) = refl
eqA₉₇ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₉₇ fzero (fsuc fzero) fzero = refl
eqA₉₇ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₉₇ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₇ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₉₇ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₇ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₉₇ (fsuc fzero) fzero fzero = refl
eqA₉₇ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₉₇ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₉₇ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₉₇ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₉₇ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₇ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₉₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₇ : ∀ k i j → (mm₃ (mm₃ L̂₉₇ (C₉₇ k)) R̂₉₇) i j ≡ (B₁₆ k i j)
eqB₉₇ fzero fzero fzero = refl
eqB₉₇ fzero fzero (fsuc fzero) = refl
eqB₉₇ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₉₇ fzero (fsuc fzero) fzero = refl
eqB₉₇ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₉₇ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₇ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₉₇ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₇ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₇ (fsuc fzero) fzero fzero = refl
eqB₉₇ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₉₇ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₉₇ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₉₇ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₉₇ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₇ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₉₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₇ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 97 上的张量至少 11 项
V₉₇-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₇) r → 11 ≤ r
V₉₇-bound r ρ = V₁₆-bound r (transport-mat C₉₇ L̂₉₇ R̂₉₇ B₁₆ eqB₉₇ (restrict-basis B₉₇ A₉₇ C₉₇ eqA₉₇ ρ))

--------------------------------------------------------------------------------
-- §38 轨道 98
--------------------------------------------------------------------------------
-- V = span{000020100; 012210010; 020100001}（6 条约束的零空间）, 界 12; 加一条约束 002010000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 112001100, q_t = 000000000, s_r = 001211020（无转置）
B₉₈ : Fin 3 → Mat₃
B₉₈ fzero i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₉₈ (fsuc fzero) i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₉₈ (fsuc (fsuc fzero)) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₉₈ : Mat₃
L₉₈ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₉₈ : Mat₃
R₉₈ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₉₈ : Mat₃
L̂₉₈ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₉₈ : Mat₃
R̂₉₈ i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₉₈ : Fin 2 → Mat₃
C₉₈ k = (mm₃ L₉₈ (mm₃ (B₁₇ k) R₉₈))
A₉₈ : Fin 2 → Fin 3 → Trit
A₉₈ fzero = vec₃ T₁ T₂ T₁
A₉₈ (fsuc fzero) = vec₃ T₀ T₀ T₁

eqA₉₈ : ∀ k i j → sumFin (λ l → (A₉₈ k l) ⊗ (B₉₈ l i j)) ≡ (C₉₈ k i j)
eqA₉₈ fzero fzero fzero = refl
eqA₉₈ fzero fzero (fsuc fzero) = refl
eqA₉₈ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₉₈ fzero (fsuc fzero) fzero = refl
eqA₉₈ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₉₈ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₈ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₉₈ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₈ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₉₈ (fsuc fzero) fzero fzero = refl
eqA₉₈ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₉₈ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₉₈ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₉₈ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₉₈ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₈ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₉₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₈ : ∀ k i j → (mm₃ (mm₃ L̂₉₈ (C₉₈ k)) R̂₉₈) i j ≡ (B₁₇ k i j)
eqB₉₈ fzero fzero fzero = refl
eqB₉₈ fzero fzero (fsuc fzero) = refl
eqB₉₈ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₉₈ fzero (fsuc fzero) fzero = refl
eqB₉₈ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₉₈ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₈ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₉₈ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₈ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₈ (fsuc fzero) fzero fzero = refl
eqB₉₈ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₉₈ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₉₈ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₉₈ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₉₈ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₈ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₉₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₈ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 98 上的张量至少 12 项
V₉₈-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₈) r → 12 ≤ r
V₉₈-bound r ρ = V₁₇-bound r (transport-mat C₉₈ L̂₉₈ R̂₉₈ B₁₇ eqB₉₈ (restrict-basis B₉₈ A₉₈ C₉₈ eqA₉₈ ρ))

--------------------------------------------------------------------------------
-- §39 轨道 99
--------------------------------------------------------------------------------
-- V = span{020120100; 012210010; 010200001}（6 条约束的零空间）, 界 12; 加一条约束 012010000 后的超平面是目标轨道 17（backtracking, 界 12）
-- 见证 q_l = 022012100, q_t = 000000000, s_r = 212200022（无转置）
B₉₉ : Fin 3 → Mat₃
B₉₉ fzero i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₉₉ (fsuc fzero) i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₉₉ (fsuc (fsuc fzero)) i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

L₉₉ : Mat₃
L₉₉ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₉₉ : Mat₃
R₉₉ i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₉₉ : Mat₃
L̂₉₉ i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₉₉ : Mat₃
R̂₉₉ i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₉₉ : Fin 2 → Mat₃
C₉₉ k = (mm₃ L₉₉ (mm₃ (B₁₇ k) R₉₉))
A₉₉ : Fin 2 → Fin 3 → Trit
A₉₉ fzero = vec₃ T₀ T₂ T₀
A₉₉ (fsuc fzero) = vec₃ T₂ T₂ T₁

eqA₉₉ : ∀ k i j → sumFin (λ l → (A₉₉ k l) ⊗ (B₉₉ l i j)) ≡ (C₉₉ k i j)
eqA₉₉ fzero fzero fzero = refl
eqA₉₉ fzero fzero (fsuc fzero) = refl
eqA₉₉ fzero fzero (fsuc (fsuc fzero)) = refl
eqA₉₉ fzero (fsuc fzero) fzero = refl
eqA₉₉ fzero (fsuc fzero) (fsuc fzero) = refl
eqA₉₉ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₉ fzero (fsuc (fsuc fzero)) fzero = refl
eqA₉₉ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₉ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₉₉ (fsuc fzero) fzero fzero = refl
eqA₉₉ (fsuc fzero) fzero (fsuc fzero) = refl
eqA₉₉ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₉₉ (fsuc fzero) (fsuc fzero) fzero = refl
eqA₉₉ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₉₉ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₉₉ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₉₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₉₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₉ : ∀ k i j → (mm₃ (mm₃ L̂₉₉ (C₉₉ k)) R̂₉₉) i j ≡ (B₁₇ k i j)
eqB₉₉ fzero fzero fzero = refl
eqB₉₉ fzero fzero (fsuc fzero) = refl
eqB₉₉ fzero fzero (fsuc (fsuc fzero)) = refl
eqB₉₉ fzero (fsuc fzero) fzero = refl
eqB₉₉ fzero (fsuc fzero) (fsuc fzero) = refl
eqB₉₉ fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₉ fzero (fsuc (fsuc fzero)) fzero = refl
eqB₉₉ fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₉ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₉₉ (fsuc fzero) fzero fzero = refl
eqB₉₉ (fsuc fzero) fzero (fsuc fzero) = refl
eqB₉₉ (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₉₉ (fsuc fzero) (fsuc fzero) fzero = refl
eqB₉₉ (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₉₉ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₉₉ (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₉₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₉₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★★ 轨道 99 上的张量至少 12 项
V₉₉-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₉) r → 12 ≤ r
V₉₉-bound r ρ = V₁₇-bound r (transport-mat C₉₉ L̂₉₉ R̂₉₉ B₁₇ eqB₉₉ (restrict-basis B₉₉ A₉₉ C₉₉ eqA₉₉ ρ))
