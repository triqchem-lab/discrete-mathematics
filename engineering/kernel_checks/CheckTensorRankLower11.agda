{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTensorRankLower11 —— M37 独立检查件（TensorRankLower11GF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② 作用在库内真实的 Laderman 23 项分解上: 11 ≤ 23;
--   ③ 新界严格强于展平下界: 假设 9 项分解, 展平的 rank-lower 对它毫无异议（给出 9 ≤ 9）, 新定理直接导出矛盾;
--   ④ 方向自检: 新界蕴含展平下界; 与 Bläser 19 相容。
module CheckTensorRankLower11 where

open import Data.Nat using (ℕ; zero; suc; _≤_)
open import Data.Nat.Properties using (≤-refl; m≤n⇒m≤1+n; ≤-trans; m≤m+n; <⇒≱)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; bläser₃-boundary)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (rank-lower)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3 using (LowerBound)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (at₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-full-le11 : LowerBound FT 11
chk-full-le11 = full-le11

chk-rank-lower-11 : ∀ r → RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r → 11 ≤ r
chk-rank-lower-11 = rank-lower-11

chk-rank-lower-11₃ : ∀ r → RankLE₃ 3 r → 11 ≤ r
chk-rank-lower-11₃ = rank-lower-11₃

chk-Ψ-inj : ∀ {j} (ρ : RankLE Mat₃ (Pos 3) (Out 3) FT (suc (suc j))) (ν ν' : Mat₃) →
  (∀ i → Ψ ρ ν i ≡ Ψ ρ ν' i) → ∀ x → at₃ ν x ≡ at₃ ν' x
chk-Ψ-inj = Ψ-inj

--------------------------------------------------------------------------------
-- ② 作用在真实的分解上
--------------------------------------------------------------------------------

chk-lad : 11 ≤ 23
chk-lad = rank-lower-11₃ 23 rank-laderman

chk-lad′ : 11 ≤ 23
chk-lad′ = check-lower-laderman-11

--------------------------------------------------------------------------------
-- ③ 严格强于展平: 展平下界对「9 项分解」没有异议, 新定理说它不存在
--------------------------------------------------------------------------------

-- 展平: 对任何 9 项分解都有 9 ≤ 9（什么也排除不了）
chk-flatten-accepts-9 : RankLE₃ 3 9 → 9 ≤ 9
chk-flatten-accepts-9 ρ = rank-lower 3 9 ρ

-- 新界: 9 项分解不存在（9 < 11: 即 10 ≤ 11）
chk-no-9 : RankLE₃ 3 9 → ⊥
chk-no-9 ρ = <⇒≱ {x = 9} {y = 11} (m≤n⇒m≤1+n ≤-refl) (rank-lower-11₃ 9 ρ)

-- 10 项分解也不存在（10 < 11: 即 11 ≤ 11）
chk-no-10 : RankLE₃ 3 10 → ⊥
chk-no-10 ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (rank-lower-11₃ 10 ρ)

--------------------------------------------------------------------------------
-- ④ 方向自检
--------------------------------------------------------------------------------

-- 新界蕴含展平下界（陈述没有写反、也没有比已有的界更弱）
chk-11→flatten : ∀ r → RankLE₃ 3 r → 9 ≤ r
chk-11→flatten r ρ = ≤-trans (m≤m+n 9 2) (rank-lower-11₃ r ρ)

-- 与 Bläser 19 相容
chk-bläser→11 : bläser₃-boundary → ∀ r → RankLE₃ 3 r → 11 ≤ r
chk-bläser→11 = bläser₃→11
