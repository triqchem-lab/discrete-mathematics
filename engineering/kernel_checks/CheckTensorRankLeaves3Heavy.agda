{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTensorRankLeaves3Heavy —— M55 的 18 个重条目分册独立检查件, exit=0 即通过。
--   ① 主签名逐字重述: 18 条重条目的界（与证书的 rank_lower_bound 逐条相同）;
--   ② Laderman 23 项分解限制到这 18 个子空间上, 界 ≤ 23;
--   ③ 对照: 每个子空间上「少一项 ⟹ ⊥」。
module CheckTensorRankLeaves3Heavy where

open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s; _*_)
open import Data.Nat.Properties using (≤-refl; <⇒≱)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx; rank-pull)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3 using (FT)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (at₃; rank-slice; SL-sumX)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)

open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy32GF3 using (B₃₂)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy32GF3 using (V₃₂-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35DataGF3 using (B₃₅)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35GF3 using (V₃₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy36DataGF3 using (B₃₆)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy36GF3 using (V₃₆-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy39DataGF3 using (B₃₉)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy39GF3 using (V₃₉-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy40GF3 using (B₄₀)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy40GF3 using (V₄₀-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy41GF3 using (B₄₁)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy41GF3 using (V₄₁-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy43GF3 using (B₄₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy43GF3 using (V₄₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy44GF3 using (B₄₄)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy44GF3 using (V₄₄-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy45DataGF3 using (B₄₅)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy45GF3 using (V₄₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy49GF3 using (B₄₉)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy49GF3 using (V₄₉-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy50GF3 using (B₅₀)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy50GF3 using (V₅₀-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy55GF3 using (B₅₅)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy55GF3 using (V₅₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy58GF3 using (B₅₈)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy58GF3 using (V₅₈-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy60GF3 using (B₆₀)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy60GF3 using (V₆₀-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy65DataGF3 using (B₆₅)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy65GF3 using (V₆₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy69GF3 using (B₆₉)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy69GF3 using (V₆₉-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy70GF3 using (B₇₀)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy70GF3 using (V₇₀-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy88GF3 using (B₈₈)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy88GF3 using (V₈₈-bound)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-V₃₂ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₂) r → 11 ≤ r
chk-V₃₂ = V₃₂-bound

chk-V₃₅ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₅) r → 12 ≤ r
chk-V₃₅ = V₃₅-bound

chk-V₃₆ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₆) r → 12 ≤ r
chk-V₃₆ = V₃₆-bound

chk-V₃₉ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₉) r → 12 ≤ r
chk-V₃₉ = V₃₉-bound

chk-V₄₀ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₀) r → 11 ≤ r
chk-V₄₀ = V₄₀-bound

chk-V₄₁ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₁) r → 11 ≤ r
chk-V₄₁ = V₄₁-bound

chk-V₄₃ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₃) r → 11 ≤ r
chk-V₄₃ = V₄₃-bound

chk-V₄₄ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₄) r → 11 ≤ r
chk-V₄₄ = V₄₄-bound

chk-V₄₅ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₅) r → 12 ≤ r
chk-V₄₅ = V₄₅-bound

chk-V₄₉ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₉) r → 11 ≤ r
chk-V₄₉ = V₄₉-bound

chk-V₅₀ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₀) r → 11 ≤ r
chk-V₅₀ = V₅₀-bound

chk-V₅₅ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₅) r → 12 ≤ r
chk-V₅₅ = V₅₅-bound

chk-V₅₈ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₈) r → 12 ≤ r
chk-V₅₈ = V₅₈-bound

chk-V₆₀ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₀) r → 12 ≤ r
chk-V₆₀ = V₆₀-bound

chk-V₆₅ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₅) r → 12 ≤ r
chk-V₆₅ = V₆₅-bound

chk-V₆₉ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₉) r → 11 ≤ r
chk-V₆₉ = V₆₉-bound

chk-V₇₀ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₀) r → 12 ≤ r
chk-V₇₀ = V₇₀-bound

chk-V₈₈ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₈) r → 13 ≤ r
chk-V₈₈ = V₈₈-bound

--------------------------------------------------------------------------------
-- ② Laderman 分解限制到这些子空间上
--------------------------------------------------------------------------------

ρFT : RankLE Mat₃ (Pos 3) (Out 3) FT 23
ρFT = rank-cong (λ ν y z → SL-sumX ν y z) (rank-slice Mat₃ (mm 3) (λ ν x → at₃ ν x) (rankLE₃→idx 3 23 rank-laderman))

ρV₃₂ = rank-pull (Fin 3 → Trit) FT (par B₃₂) ρFT

chk-laderman₃₂ : 11 ≤ 23
chk-laderman₃₂ = V₃₂-bound 23 ρV₃₂

ρV₃₅ = rank-pull (Fin 3 → Trit) FT (par B₃₅) ρFT

chk-laderman₃₅ : 12 ≤ 23
chk-laderman₃₅ = V₃₅-bound 23 ρV₃₅

ρV₃₆ = rank-pull (Fin 3 → Trit) FT (par B₃₆) ρFT

chk-laderman₃₆ : 12 ≤ 23
chk-laderman₃₆ = V₃₆-bound 23 ρV₃₆

ρV₃₉ = rank-pull (Fin 3 → Trit) FT (par B₃₉) ρFT

chk-laderman₃₉ : 12 ≤ 23
chk-laderman₃₉ = V₃₉-bound 23 ρV₃₉

ρV₄₀ = rank-pull (Fin 3 → Trit) FT (par B₄₀) ρFT

chk-laderman₄₀ : 11 ≤ 23
chk-laderman₄₀ = V₄₀-bound 23 ρV₄₀

ρV₄₁ = rank-pull (Fin 3 → Trit) FT (par B₄₁) ρFT

chk-laderman₄₁ : 11 ≤ 23
chk-laderman₄₁ = V₄₁-bound 23 ρV₄₁

ρV₄₃ = rank-pull (Fin 3 → Trit) FT (par B₄₃) ρFT

chk-laderman₄₃ : 11 ≤ 23
chk-laderman₄₃ = V₄₃-bound 23 ρV₄₃

ρV₄₄ = rank-pull (Fin 3 → Trit) FT (par B₄₄) ρFT

chk-laderman₄₄ : 11 ≤ 23
chk-laderman₄₄ = V₄₄-bound 23 ρV₄₄

ρV₄₅ = rank-pull (Fin 3 → Trit) FT (par B₄₅) ρFT

chk-laderman₄₅ : 12 ≤ 23
chk-laderman₄₅ = V₄₅-bound 23 ρV₄₅

ρV₄₉ = rank-pull (Fin 3 → Trit) FT (par B₄₉) ρFT

chk-laderman₄₉ : 11 ≤ 23
chk-laderman₄₉ = V₄₉-bound 23 ρV₄₉

ρV₅₀ = rank-pull (Fin 3 → Trit) FT (par B₅₀) ρFT

chk-laderman₅₀ : 11 ≤ 23
chk-laderman₅₀ = V₅₀-bound 23 ρV₅₀

ρV₅₅ = rank-pull (Fin 3 → Trit) FT (par B₅₅) ρFT

chk-laderman₅₅ : 12 ≤ 23
chk-laderman₅₅ = V₅₅-bound 23 ρV₅₅

ρV₅₈ = rank-pull (Fin 3 → Trit) FT (par B₅₈) ρFT

chk-laderman₅₈ : 12 ≤ 23
chk-laderman₅₈ = V₅₈-bound 23 ρV₅₈

ρV₆₀ = rank-pull (Fin 3 → Trit) FT (par B₆₀) ρFT

chk-laderman₆₀ : 12 ≤ 23
chk-laderman₆₀ = V₆₀-bound 23 ρV₆₀

ρV₆₅ = rank-pull (Fin 3 → Trit) FT (par B₆₅) ρFT

chk-laderman₆₅ : 12 ≤ 23
chk-laderman₆₅ = V₆₅-bound 23 ρV₆₅

ρV₆₉ = rank-pull (Fin 3 → Trit) FT (par B₆₉) ρFT

chk-laderman₆₉ : 11 ≤ 23
chk-laderman₆₉ = V₆₉-bound 23 ρV₆₉

ρV₇₀ = rank-pull (Fin 3 → Trit) FT (par B₇₀) ρFT

chk-laderman₇₀ : 12 ≤ 23
chk-laderman₇₀ = V₇₀-bound 23 ρV₇₀

ρV₈₈ = rank-pull (Fin 3 → Trit) FT (par B₈₈) ρFT

chk-laderman₈₈ : 13 ≤ 23
chk-laderman₈₈ = V₈₈-bound 23 ρV₈₈

--------------------------------------------------------------------------------
-- ③ 对照
--------------------------------------------------------------------------------

chk-no-10₃₂ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₂) 10 → ⊥
chk-no-10₃₂ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₃₂-bound 10 ρ)

chk-no-11₃₅ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₅) 11 → ⊥
chk-no-11₃₅ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₃₅-bound 11 ρ)

chk-no-11₃₆ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₆) 11 → ⊥
chk-no-11₃₆ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₃₆-bound 11 ρ)

chk-no-11₃₉ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₉) 11 → ⊥
chk-no-11₃₉ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₃₉-bound 11 ρ)

chk-no-10₄₀ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₀) 10 → ⊥
chk-no-10₄₀ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₄₀-bound 10 ρ)

chk-no-10₄₁ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₁) 10 → ⊥
chk-no-10₄₁ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₄₁-bound 10 ρ)

chk-no-10₄₃ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₃) 10 → ⊥
chk-no-10₄₃ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₄₃-bound 10 ρ)

chk-no-10₄₄ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₄) 10 → ⊥
chk-no-10₄₄ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₄₄-bound 10 ρ)

chk-no-11₄₅ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₅) 11 → ⊥
chk-no-11₄₅ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₄₅-bound 11 ρ)

chk-no-10₄₉ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₉) 10 → ⊥
chk-no-10₄₉ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₄₉-bound 10 ρ)

chk-no-10₅₀ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₀) 10 → ⊥
chk-no-10₅₀ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₅₀-bound 10 ρ)

chk-no-11₅₅ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₅) 11 → ⊥
chk-no-11₅₅ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₅₅-bound 11 ρ)

chk-no-11₅₈ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₅₈) 11 → ⊥
chk-no-11₅₈ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₅₈-bound 11 ρ)

chk-no-11₆₀ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₀) 11 → ⊥
chk-no-11₆₀ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₆₀-bound 11 ρ)

chk-no-11₆₅ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₅) 11 → ⊥
chk-no-11₆₅ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₆₅-bound 11 ρ)

chk-no-10₆₉ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₉) 10 → ⊥
chk-no-10₆₉ ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (V₆₉-bound 10 ρ)

chk-no-11₇₀ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₇₀) 11 → ⊥
chk-no-11₇₀ ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₇₀-bound 11 ρ)

chk-no-12₈₈ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₈₈) 12 → ⊥
chk-no-12₈₈ ρ = <⇒≱ {x = 12} {y = 13} ≤-refl (V₈₈-bound 12 ρ)
