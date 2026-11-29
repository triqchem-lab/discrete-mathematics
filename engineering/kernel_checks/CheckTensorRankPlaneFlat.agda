{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTensorRankPlaneFlat —— M52 / M53 独立检查件（TensorRankSubmatrixGF3 / TensorRankPlaneFlatGF3）, exit=0 即通过。
--   ① 主签名逐字重述: 三条直线与七个展平平面的界; ★ module SubMatrix 的 bound;
--   ② 内核读数（闭项归约）: 轨道 1 的基矩阵是 E₂₂; 轨道 4 选中的行、列与右逆的读数; 一条证书等式;
--   ③ Laderman 23 项分解限制到这十个子空间上: 3 / 6 / 9 与 6 / 6 / 9 / 9 / 9 / 9 / 9 ≤ 23;
--   ④ 对照: 十个子空间上「少一项 ⟹ ⊥」;
--   ⑤ 汇总: 证书里 1 ≤ d ≤ 2 的 17 条（3 条直线 + 14 个平面）的界全部在内核里, 这里并排。
module CheckTensorRankPlaneFlat where

open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s; _*_)
open import Data.Nat.Properties using (≤-refl; <⇒≱)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊗_)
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
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3 using (RankF; rankF)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankSubmatrixGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (B₅; V₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₈; B₁₁; B₁₃; B₁₄; B₁₆; B₁₇;
  V₈-bound; V₁₁-bound; V₁₃-bound; V₁₄-bound; V₁₆-bound; V₁₇-bound)
open RankLE using (ra; rb; rc)
open RankF using (rk)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-V₁ : ∀ r → RankLE (Fin 1 → Trit) (Pos 3) (Out 3) (TB B₁) r → 3 ≤ r
chk-V₁ = V₁-bound

chk-V₂ : ∀ r → RankLE (Fin 1 → Trit) (Pos 3) (Out 3) (TB B₂) r → 6 ≤ r
chk-V₂ = V₂-bound

chk-V₃ : ∀ r → RankLE (Fin 1 → Trit) (Pos 3) (Out 3) (TB B₃) r → 9 ≤ r
chk-V₃ = V₃-bound

chk-V₄ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₄) r → 6 ≤ r
chk-V₄ = V₄-bound

chk-V₆ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₆) r → 6 ≤ r
chk-V₆ = V₆-bound

chk-V₇ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₇) r → 9 ≤ r
chk-V₇ = V₇-bound

chk-V₉ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₉) r → 9 ≤ r
chk-V₉ = V₉-bound

chk-V₁₀ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₀) r → 9 ≤ r
chk-V₁₀ = V₁₀-bound

chk-V₁₂ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₂) r → 9 ≤ r
chk-V₁₂ = V₁₂-bound

chk-V₁₅ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₅) r → 9 ≤ r
chk-V₁₅ = V₁₅-bound

chk-bound : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (ix B₄) r → 6 ≤ r
chk-bound = SM₄.bound

--------------------------------------------------------------------------------
-- ② 内核读数
--------------------------------------------------------------------------------

-- 轨道 1 的基矩阵是 E₂₂（秩 1 → 界 3）
chk-B₁ : B₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) ≡ T₁
chk-B₁ = refl

chk-B₁-off : B₁ fzero fzero fzero ≡ T₀
chk-B₁-off = refl

chk-rk₁ : (3 * (rk (rankF (par B₁ (λ k → δc fzero k))))) ≡ 3
chk-rk₁ = refl

chk-rk₃ : (3 * (rk (rankF (par B₃ (λ k → δc fzero k))))) ≡ 9
chk-rk₃ = refl

-- 轨道 4（界 6）: 选中的行 (1,0) (1,1) (1,2) (2,0) (2,1) (2,2), 列 (0,2,0) (0,2,1) (0,2,2) (1,2,0) (1,2,1) (1,2,2), 右逆是单位矩阵
chk-row₄ : row₄ fzero ≡ ((fsuc fzero) , fzero)
chk-row₄ = refl

chk-row₄′ : row₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ≡ ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))
chk-row₄′ = refl

chk-col₄ : col₄ fzero ≡ (fzero , (fsuc (fsuc fzero)) , fzero)
chk-col₄ = refl

chk-C₄ : C₄ fzero fzero ≡ T₁
chk-C₄ = refl

chk-C₄-off : C₄ fzero (fsuc fzero) ≡ T₀
chk-C₄-off = refl

-- 一条证书等式: G·C = I 的 (0, 1) 处
chk-cert₄ : sumFin (λ q → ((δc (proj₂ (row₄ fzero)) (proj₂ (proj₂ (col₄ q)))) ⊗ (Hm₄ (proj₁ (col₄ q)) (proj₁ (proj₂ (col₄ q))) (proj₁ (row₄ fzero)))) ⊗ (C₄ q (fsuc fzero))) ≡ T₀
chk-cert₄ = cert₄ fzero (fsuc fzero)

--------------------------------------------------------------------------------
-- ③ Laderman 分解限制到这十个子空间上
--------------------------------------------------------------------------------

ρFT : RankLE Mat₃ (Pos 3) (Out 3) FT 23
ρFT = rank-cong (λ ν y z → SL-sumX ν y z) (rank-slice Mat₃ (mm 3) (λ ν x → at₃ ν x) (rankLE₃→idx 3 23 rank-laderman))

ρV₁ = rank-pull (Fin 1 → Trit) FT (par B₁) ρFT
ρV₂ = rank-pull (Fin 1 → Trit) FT (par B₂) ρFT
ρV₃ = rank-pull (Fin 1 → Trit) FT (par B₃) ρFT
ρV₄ = rank-pull (Fin 2 → Trit) FT (par B₄) ρFT
ρV₆ = rank-pull (Fin 2 → Trit) FT (par B₆) ρFT
ρV₇ = rank-pull (Fin 2 → Trit) FT (par B₇) ρFT
ρV₉ = rank-pull (Fin 2 → Trit) FT (par B₉) ρFT
ρV₁₀ = rank-pull (Fin 2 → Trit) FT (par B₁₀) ρFT
ρV₁₂ = rank-pull (Fin 2 → Trit) FT (par B₁₂) ρFT
ρV₁₅ = rank-pull (Fin 2 → Trit) FT (par B₁₅) ρFT

chk-laderman₁ : 3 ≤ 23
chk-laderman₁ = V₁-bound 23 ρV₁

chk-laderman₂ : 6 ≤ 23
chk-laderman₂ = V₂-bound 23 ρV₂

chk-laderman₃ : 9 ≤ 23
chk-laderman₃ = V₃-bound 23 ρV₃

chk-laderman₄ : 6 ≤ 23
chk-laderman₄ = V₄-bound 23 ρV₄

chk-laderman₆ : 6 ≤ 23
chk-laderman₆ = V₆-bound 23 ρV₆

chk-laderman₇ : 9 ≤ 23
chk-laderman₇ = V₇-bound 23 ρV₇

chk-laderman₉ : 9 ≤ 23
chk-laderman₉ = V₉-bound 23 ρV₉

chk-laderman₁₀ : 9 ≤ 23
chk-laderman₁₀ = V₁₀-bound 23 ρV₁₀

chk-laderman₁₂ : 9 ≤ 23
chk-laderman₁₂ = V₁₂-bound 23 ρV₁₂

chk-laderman₁₅ : 9 ≤ 23
chk-laderman₁₅ = V₁₅-bound 23 ρV₁₅

--------------------------------------------------------------------------------
-- ④ 对照: 少一项就不存在
--------------------------------------------------------------------------------

chk-no-2₁ : RankLE (Fin 1 → Trit) (Pos 3) (Out 3) (TB B₁) 2 → ⊥
chk-no-2₁ ρ = <⇒≱ {x = 2} {y = 3} ≤-refl (V₁-bound 2 ρ)

chk-no-5₂ : RankLE (Fin 1 → Trit) (Pos 3) (Out 3) (TB B₂) 5 → ⊥
chk-no-5₂ ρ = <⇒≱ {x = 5} {y = 6} ≤-refl (V₂-bound 5 ρ)

chk-no-8₃ : RankLE (Fin 1 → Trit) (Pos 3) (Out 3) (TB B₃) 8 → ⊥
chk-no-8₃ ρ = <⇒≱ {x = 8} {y = 9} ≤-refl (V₃-bound 8 ρ)

chk-no-5₄ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₄) 5 → ⊥
chk-no-5₄ ρ = <⇒≱ {x = 5} {y = 6} ≤-refl (V₄-bound 5 ρ)

chk-no-5₆ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₆) 5 → ⊥
chk-no-5₆ ρ = <⇒≱ {x = 5} {y = 6} ≤-refl (V₆-bound 5 ρ)

chk-no-8₇ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₇) 8 → ⊥
chk-no-8₇ ρ = <⇒≱ {x = 8} {y = 9} ≤-refl (V₇-bound 8 ρ)

chk-no-8₉ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₉) 8 → ⊥
chk-no-8₉ ρ = <⇒≱ {x = 8} {y = 9} ≤-refl (V₉-bound 8 ρ)

chk-no-8₁₀ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₀) 8 → ⊥
chk-no-8₁₀ ρ = <⇒≱ {x = 8} {y = 9} ≤-refl (V₁₀-bound 8 ρ)

chk-no-8₁₂ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₂) 8 → ⊥
chk-no-8₁₂ ρ = <⇒≱ {x = 8} {y = 9} ≤-refl (V₁₂-bound 8 ρ)

chk-no-8₁₅ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₅) 8 → ⊥
chk-no-8₁₅ ρ = <⇒≱ {x = 8} {y = 9} ≤-refl (V₁₅-bound 8 ρ)

--------------------------------------------------------------------------------
-- ⑤ 汇总: 证书里 1 ≤ d ≤ 2 的 17 条的界（直线 3 条 + 平面 14 条）
--------------------------------------------------------------------------------

-- 直线: 轨道 1 / 2 / 3
chk-line₁ : ∀ r → RankLE (Fin 1 → Trit) (Pos 3) (Out 3) (TB B₁) r → 3 ≤ r
chk-line₁ = V₁-bound

chk-line₂ : ∀ r → RankLE (Fin 1 → Trit) (Pos 3) (Out 3) (TB B₂) r → 6 ≤ r
chk-line₂ = V₂-bound

chk-line₃ : ∀ r → RankLE (Fin 1 → Trit) (Pos 3) (Out 3) (TB B₃) r → 9 ≤ r
chk-line₃ = V₃-bound

-- 平面: flatten 7 条（轨道 4 / 6 / 7 / 9 / 10 / 12 / 15）、forced 1 条（轨道 5, M41）、backtracking 6 条（轨道 8 / 11 / 13 / 14 / 16 / 17, M51）
chk-plane₄ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₄) r → 6 ≤ r
chk-plane₄ = V₄-bound

chk-plane₅ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₅) r → 9 ≤ r
chk-plane₅ = V₅-bound

chk-plane₆ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₆) r → 6 ≤ r
chk-plane₆ = V₆-bound

chk-plane₇ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₇) r → 9 ≤ r
chk-plane₇ = V₇-bound

chk-plane₈ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₈) r → 8 ≤ r
chk-plane₈ = V₈-bound

chk-plane₉ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₉) r → 9 ≤ r
chk-plane₉ = V₉-bound

chk-plane₁₀ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₀) r → 9 ≤ r
chk-plane₁₀ = V₁₀-bound

chk-plane₁₁ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₁) r → 10 ≤ r
chk-plane₁₁ = V₁₁-bound

chk-plane₁₂ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₂) r → 9 ≤ r
chk-plane₁₂ = V₁₂-bound

chk-plane₁₃ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₃) r → 11 ≤ r
chk-plane₁₃ = V₁₃-bound

chk-plane₁₄ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₄) r → 10 ≤ r
chk-plane₁₄ = V₁₄-bound

chk-plane₁₅ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₅) r → 9 ≤ r
chk-plane₁₅ = V₁₅-bound

chk-plane₁₆ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₆) r → 11 ≤ r
chk-plane₁₆ = V₁₆-bound

chk-plane₁₇ : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₇) r → 12 ≤ r
chk-plane₁₇ = V₁₇-bound
