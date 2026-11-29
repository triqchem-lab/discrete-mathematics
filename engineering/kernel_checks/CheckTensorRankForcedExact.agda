{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTensorRankForcedExact —— M44 独立检查件（TensorRankForcedExactGF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② 分解的读数: 第 0 项是 c₀ ⊗ [a = 2][b = 0] ⊗ [k′ = 1][k = 0], 第 1 项的第一因子是 2c₀（由内核归约读出）;
--   ③ 精确性: 最小项数读出是 12 与 9; 「12 项分解存在」与「11 项分解不存在」并排。
module CheckTensorRankForcedExact where

open import Data.Nat using (ℕ; _≤_)
open import Data.Nat.Properties using (≤-refl; <⇒≱)
open import Data.Fin using (Fin; combine) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (T₅; V₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3bGF3 using (T₂₀; V₂₀-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForcedExactGF3
open RankLE using (ra; rb; rc)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-dec₂₀ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ 12
chk-dec₂₀ = dec₂₀

chk-T₂₀-min : Σ ℕ (λ r → (RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ r) × (∀ s → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ s → r ≤ s))
chk-T₂₀-min = T₂₀-min

chk-dec₅ : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ 9
chk-dec₅ = dec₅

chk-T₅-min : Σ ℕ (λ r → (RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ r) × (∀ s → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ s → r ≤ s))
chk-T₅-min = T₅-min

--------------------------------------------------------------------------------
-- ② 分解的读数: 第 0 项 (块 0, 列 0) = c₀ ⊗ [a = 2][b = 0] ⊗ [k′ = 1][k = 0]
--------------------------------------------------------------------------------

i₀ i₁ : Fin 12
i₀ = combine {4} {3} fzero fzero
i₁ = combine {4} {3} (fsuc fzero) fzero

chk-ra₀ : (ra dec₂₀ i₀ (δc fzero)) ≡ T₁
chk-ra₀ = refl

chk-rb₀ : (rb dec₂₀ i₀ (fsuc (fsuc fzero) , fzero)) ≡ T₁
chk-rb₀ = refl

chk-rc₀ : (rc dec₂₀ i₀ (fsuc fzero , fzero)) ≡ T₁
chk-rc₀ = refl

-- 第 0 项在 b = 1 处是零（[b = 0]）
chk-rb₀-off : (rb dec₂₀ i₀ (fsuc (fsuc fzero) , fsuc fzero)) ≡ T₀
chk-rb₀-off = refl

-- 第 1 项的第一因子是 2c₀
chk-ra₁ : (ra dec₂₀ i₁ (δc fzero)) ≡ T₂
chk-ra₁ = refl

-- 轨道 5 的第 0 项: c₀ ⊗ [a = 2][b = 0] ⊗ [k′ = 1][k = 0]
j₀ : Fin 9
j₀ = combine {3} {3} fzero fzero

-- 第 0 项在 a = 0 处是零（[a = 2]）
chk-rb₅-off : (rb dec₅ j₀ (fzero , fzero)) ≡ T₀
chk-rb₅-off = refl

chk-ra₅′ : (ra dec₅ j₀ (δc fzero)) ≡ T₁
chk-ra₅′ = refl

chk-rc₅ : (rc dec₅ j₀ (fsuc fzero , fzero)) ≡ T₁
chk-rc₅ = refl

--------------------------------------------------------------------------------
-- ③ 精确性
--------------------------------------------------------------------------------

chk-min₂₀ : (proj₁ T₂₀-min) ≡ 12
chk-min₂₀ = refl

chk-min₅ : (proj₁ T₅-min) ≡ 9
chk-min₅ = refl

-- T₂₀-min 的第二个分量就是下界
chk-min-gives-bound : ∀ s → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ s → 12 ≤ s
chk-min-gives-bound = proj₂ (proj₂ T₂₀-min)

-- 12 项分解存在（chk-dec₂₀）; 11 项分解不存在
chk-no-11 : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) T₂₀ 11 → ⊥
chk-no-11 ρ = <⇒≱ {x = 11} {y = 12} ≤-refl (V₂₀-bound 11 ρ)

-- 9 项分解存在（chk-dec₅）; 8 项分解不存在
chk-no-8 : RankLE (Fin 2 → Trit) (Pos 3) (Out 3) T₅ 8 → ⊥
chk-no-8 ρ = <⇒≱ {x = 8} {y = 9} ≤-refl (V₅-bound 8 ρ)
