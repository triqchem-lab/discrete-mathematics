{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module CheckM16C where
open import Data.Nat using (ℕ; _*_; _^_; _≤_)
open import Data.Product using (_×_)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (rank-lower)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3
-- 导出类型逐字复核
t1 : ∀ {n r m s : ℕ} → RankLE₃ n r → RankLE₃ m s → RankLE₃ (n * m) (r * s)
t1 = rank-mul
t2 : ∀ {n r : ℕ} → RankLE₃ n r → ∀ k → RankLE₃ (n ^ k) (r ^ k)
t2 = rank-pow
t3 : ∀ k → RankLE₃ (2 ^ k) (7 ^ k)
t3 = rank-strassen-pow
t4 : RankLE₃ 4 49
t4 = rank-strassen²
t5 : ∀ k → (7 ^ k) ^ 6 ≤ (2 ^ k) ^ 17
t5 = strassen-certificate
t6 : RankLE₃ 1 1
t6 = rank-one
-- 交叉: 展平下界作用在张量幂上 —— 每个尺寸 2^k 满足 (2^k)² ≤ 7^k
t7 : ∀ k → (2 ^ k) * (2 ^ k) ≤ 7 ^ k
t7 k = rank-lower (2 ^ k) (7 ^ k) (rank-strassen-pow k)
-- 闭实例: 4^2 = 16 ≤ 49 由内核算出
t8 : 16 ≤ 49
t8 = rank-lower 4 49 rank-strassen²
