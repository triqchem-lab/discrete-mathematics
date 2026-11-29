{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- M21 独立检查件: 主签名逐字重述(与 TensorRankSparseLawsGF3.agda 的顶层类型比对), exit=0 即通过
module CheckM21 where
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_)
open import Data.Bool using (Bool)
open import Data.Fin using (Fin)
open import Data.Product using (_×_; Σ)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCircuitGF3 using (RankLERect)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (RankLE₃; ω₃-boundary)
open import Sovereign.Algebra.LinearAlgebra.TensorRankSparseGF3 using (WeightedRankLE₃; supportSize₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankSparseLawsGF3

-- 词汇
c1 : (i j k r : ℕ) (w : Fin i → Fin j → Fin k → Trit) → Set
c1 i j k r w = WeightedRankLERect i j k r w

c2 : (i j k : ℕ) → (Fin i → Fin j → Fin k → Trit) → Fin i → Fin j → Fin k → ℕ
c2 i j k w a b c = suppRowsᵣ i j k w a b c

c3 : (i j k : ℕ) → (Fin i → Fin j → Fin k → Trit) → Fin i → Fin j → Fin k → ℕ
c3 i j k w a b c = suppColsᵣ i j k w a b c

c4 : (i j k : ℕ) → (Fin i → Fin j → Fin k → Trit) → Fin i → Fin j → Fin k → ℕ
c4 i j k w a b c = suppInnerᵣ i j k w a b c

-- 方形版是矩形版的实例(定义性相同)
c5 : ∀ n w → supportSizeᵣ n n n w ≡ supportSize₃ n w
c5 n w = refl

-- 斜率代理
c6 : (I J K p q : ℕ) → Set
c6 I J K p q = LowerSlopeᵣ I J K p q

c7 : (I J K p q : ℕ) → Set
c7 I J K p q = UpperSlopeᵣ I J K p q

-- 三条定律(陈述, 无居民)
c8 : Set
c8 = DensityBound₃

c9 : Set
c9 = CellBound₃

c10 : Set
c10 = DegreeBound₃

-- 衔接定理
c11 : ω₃-boundary → ∀ n → 2 ≤ n → LowerSlopeᵣ n n n 3 4
c11 = lower-slope-boundary

c12 : UpperSlopeᵣ 2 2 2 15 16
c12 = upper-slope-strassen

c13 : ∀ I J K p q p′ q′ → 2 ≤ I * J * K →
  UpperSlopeᵣ I J K p q → LowerSlopeᵣ I J K p′ q′ → p′ * q ≤ p * q′
c13 = upper-lower-slope

c14 : DegreeBound₃ → ω₃-boundary → ∀ n r → 2 ≤ n →
  ∀ w → WeightedRankLE₃ n r w →
  (supportSize₃ n w) ^ 4 * (n * n * n) ^ 3 ≤ (432 * n * n * n * r) ^ 4
c14 = degree-law-boundary

-- Saving₃ 的单尺寸见证 ⟹ 方格式的上斜率
c15 : ∀ n r p q → RankLE₃ n r → r ^ q < n ^ p → UpperSlopeᵣ n n n p (3 * q)
c15 = saving→upper-slope

c16 : UpperSlopeᵣ 2 2 2 17 18
c16 = saving-2-7

-- 上斜率的非空性见证(平凡格式)
c17 : ∀ p q → UpperSlopeᵣ 1 1 1 p q
c17 = upper-slope-one
