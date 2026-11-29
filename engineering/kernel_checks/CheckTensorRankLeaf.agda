{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTensorRankLeaf —— M45 / M46 独立检查件（TensorRankLeafGF3 / TensorRankLeaves3GF3）, exit=0 即通过。
--   ① 四条主签名逐字重述（轨道 19 / 22: 至少 9 项; 轨道 28 / 63: 至少 10 项; 与证书的 rank_lower_bound 相同）;
--   ② 内核读数: V₁₉ 的基是 E₁₂、E₂₁、E₂₂; V₅ 在 V₁₉ 的基上的坐标 s₁₉ 与读法 eq₁₉（B₅ 0 = E₁₂ + 2·E₂₁ 落在 V₁₉ 里）;
--      ω₂₈ 的前三条候选; 候选 0 的超平面在 V₂₈ 的基上的坐标 A₂₈;
--   ③ 作用在库内真实的 Laderman 23 项分解的限制上: 9 ≤ 23、10 ≤ 23;
--   ④ 对照: 轨道 28 / 63 上「9 项 ⟹ ⊥」, 轨道 19 / 22 上「8 项 ⟹ ⊥」。
module CheckTensorRankLeaf where

open import Data.Nat using (ℕ; _≤_)
open import Data.Nat.Properties using (≤-refl; <⇒≱)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx; rank-pull)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3 using (FT)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (at₃; rank-slice; SL-sumX)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (B₅)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3GF3

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-V₁₉ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₁₉) r → 9 ≤ r
chk-V₁₉ = V₁₉-bound′

chk-V₂₂ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₂₂) r → 9 ≤ r
chk-V₂₂ = V₂₂-bound′

chk-V₂₈ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₂₈) r → 10 ≤ r
chk-V₂₈ = V₂₈-bound

chk-V₆₃ : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₃) r → 10 ≤ r
chk-V₆₃ = V₆₃-bound

--------------------------------------------------------------------------------
-- ② 内核读数
--------------------------------------------------------------------------------

-- V₁₉ 的基: E₁₂、E₂₁、E₂₂
chk-B₁₉₀ : B₁₉ fzero (fsuc fzero) (fsuc (fsuc fzero)) ≡ T₁
chk-B₁₉₀ = refl

chk-B₁₉₀-off : B₁₉ fzero fzero fzero ≡ T₀
chk-B₁₉₀-off = refl

chk-B₁₉₁ : B₁₉ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) ≡ T₁
chk-B₁₉₁ = refl

chk-B₁₉₂ : B₁₉ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) ≡ T₁
chk-B₁₉₂ = refl

-- V₅ 的第一个生成元在 V₁₉ 的基上的坐标: (1, 2, 0)
chk-s₁₉ : s₁₉ fzero (fsuc fzero) ≡ T₂
chk-s₁₉ = refl

-- 读法: B₅ 0 = E₁₂ + 2·E₂₁; par B₁₉ (s₁₉ fzero) 在 (2, 1) 处是 2
chk-B₅₀ : B₅ fzero (fsuc fzero) (fsuc (fsuc fzero)) ≡ T₁
chk-B₅₀ = refl

chk-eq₁₉ : par B₁₉ (s₁₉ fzero) (fsuc (fsuc fzero)) (fsuc fzero) ≡ T₂
chk-eq₁₉ = refl

chk-eq₁₉-off : par B₁₉ (s₁₉ fzero) fzero fzero ≡ T₀
chk-eq₁₉-off = refl

-- ω₂₈ 的前三条候选: (0,0,1)、(0,1,0)、(0,1,1)
chk-ω₂₈₀ : ω₂₈ fzero (fsuc (fsuc fzero)) ≡ T₁
chk-ω₂₈₀ = refl

chk-ω₂₈₁ : ω₂₈ (fsuc fzero) (fsuc fzero) ≡ T₁
chk-ω₂₈₁ = refl

chk-ω₂₈₂ : ω₂₈ (fsuc (fsuc fzero)) (fsuc fzero) ≡ T₁
chk-ω₂₈₂ = refl

-- 候选 0 的超平面在 V₂₈ 的基上的坐标: e₀ 与 e₁
chk-A₂₈₀ : A₂₈ fzero fzero fzero ≡ T₁
chk-A₂₈₀ = refl

chk-A₂₈₀′ : A₂₈ fzero fzero (fsuc fzero) ≡ T₀
chk-A₂₈₀′ = refl

chk-A₂₈₁ : A₂₈ fzero (fsuc fzero) (fsuc fzero) ≡ T₁
chk-A₂₈₁ = refl

--------------------------------------------------------------------------------
-- ③ Laderman 分解限制到各子空间上
--------------------------------------------------------------------------------

-- 先搬成切片张量 FT 上的分解（M37 的 rank-lower-11 里同一步）
ρFT : RankLE Mat₃ (Pos 3) (Out 3) FT 23
ρFT = rank-cong (λ ν y z → SL-sumX ν y z) (rank-slice Mat₃ (mm 3) (λ ν x → at₃ ν x) (rankLE₃→idx 3 23 rank-laderman))

ρV₁₉ = rank-pull (Fin 3 → Trit) FT (par B₁₉) ρFT
ρV₂₂ = rank-pull (Fin 3 → Trit) FT (par B₂₂) ρFT
ρV₂₈ = rank-pull (Fin 3 → Trit) FT (par B₂₈) ρFT
ρV₆₃ = rank-pull (Fin 3 → Trit) FT (par B₆₃) ρFT

chk-laderman₁₉ : 9 ≤ 23
chk-laderman₁₉ = V₁₉-bound′ 23 ρV₁₉

chk-laderman₂₂ : 9 ≤ 23
chk-laderman₂₂ = V₂₂-bound′ 23 ρV₂₂

chk-laderman₂₈ : 10 ≤ 23
chk-laderman₂₈ = V₂₈-bound 23 ρV₂₈

chk-laderman₆₃ : 10 ≤ 23
chk-laderman₆₃ = V₆₃-bound 23 ρV₆₃

--------------------------------------------------------------------------------
-- ④ 对照: 少一项就不存在
--------------------------------------------------------------------------------

chk-no-8₁₉ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₁₉) 8 → ⊥
chk-no-8₁₉ ρ = <⇒≱ {x = 8} {y = 9} ≤-refl (V₁₉-bound′ 8 ρ)

chk-no-8₂₂ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₂₂) 8 → ⊥
chk-no-8₂₂ ρ = <⇒≱ {x = 8} {y = 9} ≤-refl (V₂₂-bound′ 8 ρ)

chk-no-9₂₈ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₂₈) 9 → ⊥
chk-no-9₂₈ ρ = <⇒≱ {x = 9} {y = 10} ≤-refl (V₂₈-bound 9 ρ)

chk-no-9₆₃ : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₆₃) 9 → ⊥
chk-no-9₆₃ ρ = <⇒≱ {x = 9} {y = 10} ≤-refl (V₆₃-bound 9 ρ)
