{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckMatrix3F27 —— M40 独立检查件（Matrix3F27GF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② 内核在库内真实的 Laderman 23 项分解上算出 N = 1（与 Python 的对账一致）, 1 + 11 = 12 ≤ 23;
--   ③ 判据自检: 生成元 w₀ 满足三条方程; I₃ 不满足（第三条方程的左边是 2）。
module CheckMatrix3F27 where

open import Data.Nat using (ℕ; zero; suc; _≤_; _+_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (Dec; ¬_)

open import Sovereign.Base.Trit using (Trit; T₀)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3 using (inSpan; yesCnt)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (SliceSum; NonZero; par)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (at₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3F27GF3
open RankLE using (ra)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-F27-det : ∀ x y z → ¬ ((x ≡ T₀) × ((y ≡ T₀) × (z ≡ T₀))) → (det₃ (par-val x y z)) ≢ T₀
chk-F27-det = F27-det

chk-F27-inj : ∀ (c : Fin 3 → Trit) → (∀ i j → (par F27 c) i j ≡ T₀) → ∀ k → (c k) ≡ T₀
chk-F27-inj = F27-inj

chk-H₈ : ∀ c m → m ≤ 8 → NonZero (par F27 c) → SliceSum (par F27 c) m → ⊥
chk-H₈ = H₈

chk-F27-cap : ∀ {r} (P : Fin r → Set) (P? : ∀ t → Dec (P t)) (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (∀ t (p : P t) → inSpan (λ s → at₃ (w s)) (ra ρ t)) →
  (yesCnt P?) + 11 ≤ r
chk-F27-cap = F27-cap

--------------------------------------------------------------------------------
-- ② Laderman 分解上: 内核算出 N = 1
--------------------------------------------------------------------------------

ρL : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) 23
ρL = rankLE₃→idx 3 23 rank-laderman

-- 满足三条方程的首因子的个数由内核归约算出（Python 的对账也是 1）
chk-N : (yesCnt (λ t → W-eq? (ra ρL t))) ≡ 1
chk-N = refl

chk-laderman : (yesCnt (λ t → W-eq? (ra ρL t))) + 11 ≤ 23
chk-laderman = F27-cap⊥ ρL

--------------------------------------------------------------------------------
-- ③ 判据自检
--------------------------------------------------------------------------------

-- 生成元 w₀ = E₀₀ + E₂₀ − E₂₂ 满足三条方程
chk-w₀ : W-eq (at₃ (w fzero))
chk-w₀ = (refl , (refl , refl))

-- I₃ 不在 W 里: 第三条方程的左边是 0 + (1 + (0 + (0 + 1))) = 2
off : (e₃ (at₃ I₃)) ≡ T₀ → ⊥
off = λ ()

chk-I : W-eq (at₃ I₃) → ⊥
chk-I (_ , (_ , e)) = off e
