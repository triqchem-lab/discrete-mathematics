{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTensorRankLeaves3Rest —— M56 / M57 独立检查件（TensorRankLeaves3DegenerateGF3 / TensorRankLeaves3FlatGF3）, exit=0 即通过。
--   ① 主签名逐字重述: d = 3 的 39 条 degenerate 条目与 4 条 flatten 条目的界; 第一条的 eqB; restrict-basis; SubMatrix.bound 在 e = 3 上的签名;
--   ② Laderman 23 项分解限制到这 43 个子空间上, 界 ≤ 23;
--   ③ 对照: 每个子空间上「少一项 ⟹ ⊥」。
module CheckTensorRankLeaves3Rest where

open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s; _*_)
open import Data.Nat.Properties using (≤-refl; <⇒≱)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Sovereign.Base.Trit using (Trit; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx; rank-pull)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3 using (FT)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (at₃; rank-slice; SL-sumX; SL)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3FlatGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₃; B₁₆; B₁₇)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-V₃₄ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₄) r → 11 ≤ r
chk-V₃₄ = V₃₄-bound

chk-V₄₆ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₆) r → 11 ≤ r
chk-V₄₆ = V₄₆-bound

chk-V₄₇ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₇) r → 11 ≤ r
chk-V₄₇ = V₄₇-bound

chk-V₄₈ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₈) r → 11 ≤ r
chk-V₄₈ = V₄₈-bound

chk-V₅₂ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₂) r → 11 ≤ r
chk-V₅₂ = V₅₂-bound

chk-V₅₃ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₃) r → 11 ≤ r
chk-V₅₃ = V₅₃-bound

chk-V₅₄ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₄) r → 11 ≤ r
chk-V₅₄ = V₅₄-bound

chk-V₅₆ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₆) r → 11 ≤ r
chk-V₅₆ = V₅₆-bound

chk-V₅₇ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₇) r → 11 ≤ r
chk-V₅₇ = V₅₇-bound

chk-V₅₉ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₉) r → 11 ≤ r
chk-V₅₉ = V₅₉-bound

chk-V₆₁ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₁) r → 11 ≤ r
chk-V₆₁ = V₆₁-bound

chk-V₆₂ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₂) r → 11 ≤ r
chk-V₆₂ = V₆₂-bound

chk-V₆₆ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₆) r → 11 ≤ r
chk-V₆₆ = V₆₆-bound

chk-V₆₈ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₈) r → 11 ≤ r
chk-V₆₈ = V₆₈-bound

chk-V₇₂ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₂) r → 11 ≤ r
chk-V₇₂ = V₇₂-bound

chk-V₇₄ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₄) r → 11 ≤ r
chk-V₇₄ = V₇₄-bound

chk-V₇₅ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₅) r → 12 ≤ r
chk-V₇₅ = V₇₅-bound

chk-V₇₆ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₆) r → 12 ≤ r
chk-V₇₆ = V₇₆-bound

chk-V₇₇ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₇) r → 12 ≤ r
chk-V₇₇ = V₇₇-bound

chk-V₇₈ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₈) r → 12 ≤ r
chk-V₇₈ = V₇₈-bound

chk-V₈₀ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₀) r → 12 ≤ r
chk-V₈₀ = V₈₀-bound

chk-V₈₁ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₁) r → 12 ≤ r
chk-V₈₁ = V₈₁-bound

chk-V₈₂ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₂) r → 12 ≤ r
chk-V₈₂ = V₈₂-bound

chk-V₈₃ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₃) r → 12 ≤ r
chk-V₈₃ = V₈₃-bound

chk-V₈₄ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₄) r → 12 ≤ r
chk-V₈₄ = V₈₄-bound

chk-V₈₅ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₅) r → 12 ≤ r
chk-V₈₅ = V₈₅-bound

chk-V₈₆ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₆) r → 12 ≤ r
chk-V₈₆ = V₈₆-bound

chk-V₈₇ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₇) r → 12 ≤ r
chk-V₈₇ = V₈₇-bound

chk-V₈₉ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₉) r → 12 ≤ r
chk-V₈₉ = V₈₉-bound

chk-V₉₀ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₀) r → 12 ≤ r
chk-V₉₀ = V₉₀-bound

chk-V₉₁ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₁) r → 12 ≤ r
chk-V₉₁ = V₉₁-bound

chk-V₉₂ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₂) r → 11 ≤ r
chk-V₉₂ = V₉₂-bound

chk-V₉₃ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₃) r → 12 ≤ r
chk-V₉₃ = V₉₃-bound

chk-V₉₄ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₄) r → 12 ≤ r
chk-V₉₄ = V₉₄-bound

chk-V₉₅ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₅) r → 12 ≤ r
chk-V₉₅ = V₉₅-bound

chk-V₉₆ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₆) r → 11 ≤ r
chk-V₉₆ = V₉₆-bound

chk-V₉₇ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₇) r → 11 ≤ r
chk-V₉₇ = V₉₇-bound

chk-V₉₈ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₈) r → 12 ≤ r
chk-V₉₈ = V₉₈-bound

chk-V₉₉ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₉) r → 12 ≤ r
chk-V₉₉ = V₉₉-bound

chk-V₁₈ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₁₈) r → 9 ≤ r
chk-V₁₈ = V₁₈-bound

chk-V₂₁ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₂₁) r → 9 ≤ r
chk-V₂₁ = V₂₁-bound

chk-V₂₆ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₂₆) r → 9 ≤ r
chk-V₂₆ = V₂₆-bound

chk-V₄₂ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₂) r → 9 ≤ r
chk-V₄₂ = V₄₂-bound

-- 第一条 degenerate（轨道 34, 目标轨道 ₁₃）的搬运矩阵等式; restrict-basis; SubMatrix.bound 在 e = 3 上（轨道 18）
chk-eqB : ∀ k i j → (mm₃ (mm₃ L̂₃₄ (C₃₄ k)) R̂₃₄) i j ≡ (B₁₃ k i j)
chk-eqB = eqB₃₄

chk-restrict-basis : ∀ {d e r} (B : Fin d → Mat₃) (A : Fin e → Fin d → Trit) (C : Fin e → Mat₃) →
  (∀ k i j → sumFin (λ l → (A k l) ⊗ (B l i j)) ≡ (C k i j)) →
  RankLE (Fin d → Trit) (Pos 3) (Out 3) (TB B) r → RankLE (Fin e) (Pos 3) (Out 3) (λ k y z → SL (C k) y z) r
chk-restrict-basis {d} {e} {r} B A C eqA ρ = restrict-basis B A C eqA ρ

chk-bound : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (ix B₁₈) r → 9 ≤ r
chk-bound ρ = SM₁₈.bound ρ

--------------------------------------------------------------------------------
-- ② Laderman 分解限制到这些子空间上
--------------------------------------------------------------------------------

ρFT : RankLE Mat₃ (Pos 3) (Out 3) FT 23
ρFT = rank-cong (λ ν y z → SL-sumX ν y z) (rank-slice Mat₃ (mm 3) (λ ν x → at₃ ν x) (rankLE₃→idx 3 23 rank-laderman))

ρV₃₄ = rank-pull (Fin 3 → Trit) FT (par B₃₄) ρFT

chk-laderman₃₄ : 11 ≤ 23
chk-laderman₃₄ = V₃₄-bound 23 ρV₃₄

ρV₄₆ = rank-pull (Fin 3 → Trit) FT (par B₄₆) ρFT

chk-laderman₄₆ : 11 ≤ 23
chk-laderman₄₆ = V₄₆-bound 23 ρV₄₆

ρV₄₇ = rank-pull (Fin 3 → Trit) FT (par B₄₇) ρFT

chk-laderman₄₇ : 11 ≤ 23
chk-laderman₄₇ = V₄₇-bound 23 ρV₄₇

ρV₄₈ = rank-pull (Fin 3 → Trit) FT (par B₄₈) ρFT

chk-laderman₄₈ : 11 ≤ 23
chk-laderman₄₈ = V₄₈-bound 23 ρV₄₈

ρV₅₂ = rank-pull (Fin 3 → Trit) FT (par B₅₂) ρFT

chk-laderman₅₂ : 11 ≤ 23
chk-laderman₅₂ = V₅₂-bound 23 ρV₅₂

ρV₅₃ = rank-pull (Fin 3 → Trit) FT (par B₅₃) ρFT

chk-laderman₅₃ : 11 ≤ 23
chk-laderman₅₃ = V₅₃-bound 23 ρV₅₃

ρV₅₄ = rank-pull (Fin 3 → Trit) FT (par B₅₄) ρFT

chk-laderman₅₄ : 11 ≤ 23
chk-laderman₅₄ = V₅₄-bound 23 ρV₅₄

ρV₅₆ = rank-pull (Fin 3 → Trit) FT (par B₅₆) ρFT

chk-laderman₅₆ : 11 ≤ 23
chk-laderman₅₆ = V₅₆-bound 23 ρV₅₆

ρV₅₇ = rank-pull (Fin 3 → Trit) FT (par B₅₇) ρFT

chk-laderman₅₇ : 11 ≤ 23
chk-laderman₅₇ = V₅₇-bound 23 ρV₅₇

ρV₅₉ = rank-pull (Fin 3 → Trit) FT (par B₅₉) ρFT

chk-laderman₅₉ : 11 ≤ 23
chk-laderman₅₉ = V₅₉-bound 23 ρV₅₉

ρV₆₁ = rank-pull (Fin 3 → Trit) FT (par B₆₁) ρFT

chk-laderman₆₁ : 11 ≤ 23
chk-laderman₆₁ = V₆₁-bound 23 ρV₆₁

ρV₆₂ = rank-pull (Fin 3 → Trit) FT (par B₆₂) ρFT

chk-laderman₆₂ : 11 ≤ 23
chk-laderman₆₂ = V₆₂-bound 23 ρV₆₂

ρV₆₆ = rank-pull (Fin 3 → Trit) FT (par B₆₆) ρFT

chk-laderman₆₆ : 11 ≤ 23
chk-laderman₆₆ = V₆₆-bound 23 ρV₆₆

ρV₆₈ = rank-pull (Fin 3 → Trit) FT (par B₆₈) ρFT

chk-laderman₆₈ : 11 ≤ 23
chk-laderman₆₈ = V₆₈-bound 23 ρV₆₈

ρV₇₂ = rank-pull (Fin 3 → Trit) FT (par B₇₂) ρFT

chk-laderman₇₂ : 11 ≤ 23
chk-laderman₇₂ = V₇₂-bound 23 ρV₇₂

ρV₇₄ = rank-pull (Fin 3 → Trit) FT (par B₇₄) ρFT

chk-laderman₇₄ : 11 ≤ 23
chk-laderman₇₄ = V₇₄-bound 23 ρV₇₄

ρV₇₅ = rank-pull (Fin 3 → Trit) FT (par B₇₅) ρFT

chk-laderman₇₅ : 12 ≤ 23
chk-laderman₇₅ = V₇₅-bound 23 ρV₇₅

ρV₇₆ = rank-pull (Fin 3 → Trit) FT (par B₇₆) ρFT

chk-laderman₇₆ : 12 ≤ 23
chk-laderman₇₆ = V₇₆-bound 23 ρV₇₆

ρV₇₇ = rank-pull (Fin 3 → Trit) FT (par B₇₇) ρFT

chk-laderman₇₇ : 12 ≤ 23
chk-laderman₇₇ = V₇₇-bound 23 ρV₇₇

ρV₇₈ = rank-pull (Fin 3 → Trit) FT (par B₇₈) ρFT

chk-laderman₇₈ : 12 ≤ 23
chk-laderman₇₈ = V₇₈-bound 23 ρV₇₈

ρV₈₀ = rank-pull (Fin 3 → Trit) FT (par B₈₀) ρFT

chk-laderman₈₀ : 12 ≤ 23
chk-laderman₈₀ = V₈₀-bound 23 ρV₈₀

ρV₈₁ = rank-pull (Fin 3 → Trit) FT (par B₈₁) ρFT

chk-laderman₈₁ : 12 ≤ 23
chk-laderman₈₁ = V₈₁-bound 23 ρV₈₁

ρV₈₂ = rank-pull (Fin 3 → Trit) FT (par B₈₂) ρFT

chk-laderman₈₂ : 12 ≤ 23
chk-laderman₈₂ = V₈₂-bound 23 ρV₈₂

ρV₈₃ = rank-pull (Fin 3 → Trit) FT (par B₈₃) ρFT

chk-laderman₈₃ : 12 ≤ 23
chk-laderman₈₃ = V₈₃-bound 23 ρV₈₃

ρV₈₄ = rank-pull (Fin 3 → Trit) FT (par B₈₄) ρFT

chk-laderman₈₄ : 12 ≤ 23
chk-laderman₈₄ = V₈₄-bound 23 ρV₈₄

ρV₈₅ = rank-pull (Fin 3 → Trit) FT (par B₈₅) ρFT

chk-laderman₈₅ : 12 ≤ 23
chk-laderman₈₅ = V₈₅-bound 23 ρV₈₅

ρV₈₆ = rank-pull (Fin 3 → Trit) FT (par B₈₆) ρFT

chk-laderman₈₆ : 12 ≤ 23
chk-laderman₈₆ = V₈₆-bound 23 ρV₈₆

ρV₈₇ = rank-pull (Fin 3 → Trit) FT (par B₈₇) ρFT

chk-laderman₈₇ : 12 ≤ 23
chk-laderman₈₇ = V₈₇-bound 23 ρV₈₇

ρV₈₉ = rank-pull (Fin 3 → Trit) FT (par B₈₉) ρFT

chk-laderman₈₉ : 12 ≤ 23
chk-laderman₈₉ = V₈₉-bound 23 ρV₈₉

ρV₉₀ = rank-pull (Fin 3 → Trit) FT (par B₉₀) ρFT

chk-laderman₉₀ : 12 ≤ 23
chk-laderman₉₀ = V₉₀-bound 23 ρV₉₀

ρV₉₁ = rank-pull (Fin 3 → Trit) FT (par B₉₁) ρFT

chk-laderman₉₁ : 12 ≤ 23
chk-laderman₉₁ = V₉₁-bound 23 ρV₉₁

ρV₉₂ = rank-pull (Fin 3 → Trit) FT (par B₉₂) ρFT

chk-laderman₉₂ : 11 ≤ 23
chk-laderman₉₂ = V₉₂-bound 23 ρV₉₂

ρV₉₃ = rank-pull (Fin 3 → Trit) FT (par B₉₃) ρFT

chk-laderman₉₃ : 12 ≤ 23
chk-laderman₉₃ = V₉₃-bound 23 ρV₉₃

ρV₉₄ = rank-pull (Fin 3 → Trit) FT (par B₉₄) ρFT

chk-laderman₉₄ : 12 ≤ 23
chk-laderman₉₄ = V₉₄-bound 23 ρV₉₄

ρV₉₅ = rank-pull (Fin 3 → Trit) FT (par B₉₅) ρFT

chk-laderman₉₅ : 12 ≤ 23
chk-laderman₉₅ = V₉₅-bound 23 ρV₉₅

ρV₉₆ = rank-pull (Fin 3 → Trit) FT (par B₉₆) ρFT

chk-laderman₉₆ : 11 ≤ 23
chk-laderman₉₆ = V₉₆-bound 23 ρV₉₆

ρV₉₇ = rank-pull (Fin 3 → Trit) FT (par B₉₇) ρFT

chk-laderman₉₇ : 11 ≤ 23
chk-laderman₉₇ = V₉₇-bound 23 ρV₉₇

ρV₉₈ = rank-pull (Fin 3 → Trit) FT (par B₉₈) ρFT

chk-laderman₉₈ : 12 ≤ 23
chk-laderman₉₈ = V₉₈-bound 23 ρV₉₈

ρV₉₉ = rank-pull (Fin 3 → Trit) FT (par B₉₉) ρFT

chk-laderman₉₉ : 12 ≤ 23
chk-laderman₉₉ = V₉₉-bound 23 ρV₉₉

ρV₁₈ = rank-pull (Fin 3 → Trit) FT (par B₁₈) ρFT

chk-laderman₁₈ : 9 ≤ 23
chk-laderman₁₈ = V₁₈-bound 23 ρV₁₈

ρV₂₁ = rank-pull (Fin 3 → Trit) FT (par B₂₁) ρFT

chk-laderman₂₁ : 9 ≤ 23
chk-laderman₂₁ = V₂₁-bound 23 ρV₂₁

ρV₂₆ = rank-pull (Fin 3 → Trit) FT (par B₂₆) ρFT

chk-laderman₂₆ : 9 ≤ 23
chk-laderman₂₆ = V₂₆-bound 23 ρV₂₆

ρV₄₂ = rank-pull (Fin 3 → Trit) FT (par B₄₂) ρFT

chk-laderman₄₂ : 9 ≤ 23
chk-laderman₄₂ = V₄₂-bound 23 ρV₄₂

--------------------------------------------------------------------------------
-- ③ 对照
--------------------------------------------------------------------------------

chk-no-10₃₄ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₄) 10 → ⊥
chk-no-10₃₄ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₃₄-bound 10 ρ)

chk-no-10₄₆ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₆) 10 → ⊥
chk-no-10₄₆ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₄₆-bound 10 ρ)

chk-no-10₄₇ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₇) 10 → ⊥
chk-no-10₄₇ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₄₇-bound 10 ρ)

chk-no-10₄₈ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₈) 10 → ⊥
chk-no-10₄₈ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₄₈-bound 10 ρ)

chk-no-10₅₂ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₂) 10 → ⊥
chk-no-10₅₂ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₅₂-bound 10 ρ)

chk-no-10₅₃ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₃) 10 → ⊥
chk-no-10₅₃ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₅₃-bound 10 ρ)

chk-no-10₅₄ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₄) 10 → ⊥
chk-no-10₅₄ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₅₄-bound 10 ρ)

chk-no-10₅₆ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₆) 10 → ⊥
chk-no-10₅₆ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₅₆-bound 10 ρ)

chk-no-10₅₇ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₇) 10 → ⊥
chk-no-10₅₇ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₅₇-bound 10 ρ)

chk-no-10₅₉ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₉) 10 → ⊥
chk-no-10₅₉ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₅₉-bound 10 ρ)

chk-no-10₆₁ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₁) 10 → ⊥
chk-no-10₆₁ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₆₁-bound 10 ρ)

chk-no-10₆₂ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₂) 10 → ⊥
chk-no-10₆₂ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₆₂-bound 10 ρ)

chk-no-10₆₆ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₆) 10 → ⊥
chk-no-10₆₆ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₆₆-bound 10 ρ)

chk-no-10₆₈ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₈) 10 → ⊥
chk-no-10₆₈ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₆₈-bound 10 ρ)

chk-no-10₇₂ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₂) 10 → ⊥
chk-no-10₇₂ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₇₂-bound 10 ρ)

chk-no-10₇₄ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₄) 10 → ⊥
chk-no-10₇₄ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₇₄-bound 10 ρ)

chk-no-11₇₅ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₅) 11 → ⊥
chk-no-11₇₅ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₇₅-bound 11 ρ)

chk-no-11₇₆ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₆) 11 → ⊥
chk-no-11₇₆ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₇₆-bound 11 ρ)

chk-no-11₇₇ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₇) 11 → ⊥
chk-no-11₇₇ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₇₇-bound 11 ρ)

chk-no-11₇₈ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₈) 11 → ⊥
chk-no-11₇₈ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₇₈-bound 11 ρ)

chk-no-11₈₀ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₀) 11 → ⊥
chk-no-11₈₀ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₈₀-bound 11 ρ)

chk-no-11₈₁ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₁) 11 → ⊥
chk-no-11₈₁ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₈₁-bound 11 ρ)

chk-no-11₈₂ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₂) 11 → ⊥
chk-no-11₈₂ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₈₂-bound 11 ρ)

chk-no-11₈₃ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₃) 11 → ⊥
chk-no-11₈₃ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₈₃-bound 11 ρ)

chk-no-11₈₄ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₄) 11 → ⊥
chk-no-11₈₄ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₈₄-bound 11 ρ)

chk-no-11₈₅ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₅) 11 → ⊥
chk-no-11₈₅ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₈₅-bound 11 ρ)

chk-no-11₈₆ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₆) 11 → ⊥
chk-no-11₈₆ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₈₆-bound 11 ρ)

chk-no-11₈₇ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₇) 11 → ⊥
chk-no-11₈₇ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₈₇-bound 11 ρ)

chk-no-11₈₉ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₉) 11 → ⊥
chk-no-11₈₉ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₈₉-bound 11 ρ)

chk-no-11₉₀ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₀) 11 → ⊥
chk-no-11₉₀ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₉₀-bound 11 ρ)

chk-no-11₉₁ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₁) 11 → ⊥
chk-no-11₉₁ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₉₁-bound 11 ρ)

chk-no-10₉₂ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₂) 10 → ⊥
chk-no-10₉₂ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₉₂-bound 10 ρ)

chk-no-11₉₃ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₃) 11 → ⊥
chk-no-11₉₃ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₉₃-bound 11 ρ)

chk-no-11₉₄ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₄) 11 → ⊥
chk-no-11₉₄ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₉₄-bound 11 ρ)

chk-no-11₉₅ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₅) 11 → ⊥
chk-no-11₉₅ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₉₅-bound 11 ρ)

chk-no-10₉₆ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₆) 10 → ⊥
chk-no-10₉₆ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₉₆-bound 10 ρ)

chk-no-10₉₇ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₇) 10 → ⊥
chk-no-10₉₇ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₉₇-bound 10 ρ)

chk-no-11₉₈ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₈) 11 → ⊥
chk-no-11₉₈ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₉₈-bound 11 ρ)

chk-no-11₉₉ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₉₉) 11 → ⊥
chk-no-11₉₉ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₉₉-bound 11 ρ)

chk-no-8₁₈ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₁₈) 8 → ⊥
chk-no-8₁₈ ρ = <⇒≱ {x = 8} {y = 9} ≤-refl (V₁₈-bound 8 ρ)

chk-no-8₂₁ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₂₁) 8 → ⊥
chk-no-8₂₁ ρ = <⇒≱ {x = 8} {y = 9} ≤-refl (V₂₁-bound 8 ρ)

chk-no-8₂₆ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₂₆) 8 → ⊥
chk-no-8₂₆ ρ = <⇒≱ {x = 8} {y = 9} ≤-refl (V₂₆-bound 8 ρ)

chk-no-8₄₂ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₂) 8 → ⊥
chk-no-8₄₂ ρ = <⇒≱ {x = 8} {y = 9} ≤-refl (V₄₂-bound 8 ρ)
