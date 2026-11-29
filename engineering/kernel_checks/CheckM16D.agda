{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module CheckM16D where
open import Data.Nat using (ℕ; zero; suc; _*_; _^_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; m≤n⇒m≤1+n)
open import Data.Product using (_×_)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (RankLE₃; ω₃-boundary)
open import Sovereign.Algebra.LinearAlgebra.TensorRankUpperGF3
t1 : ∀ p q → 0 < q → 17 * q ≤ 6 * p → Saving₃ p q
t1 = strassen-saving
t2 : ω₃-boundary → ∀ p q → Saving₃ p q → 9 * q < 4 * p
t2 = saving-above
t3 : ω₃-boundary → ω₃-upper → ∀ p q → (Saving₃ p q → 9 * q < 4 * p) × (9 * q < 4 * p → Saving₃ p q)
t3 = exactness₃
-- 具体实例（前提的算术由内核裁决）
i1 : Saving₃ 17 6
i1 = strassen-saving 17 6 (s≤s z≤n) ≤-refl                      -- 0 < 6;  17·6 ≤ 6·17
i2 : Saving₃ 3 1
i2 = strassen-saving 3 1 (s≤s z≤n) (m≤n⇒m≤1+n ≤-refl)         -- 0 < 1;  17 ≤ 18
i3 : Saving₃ 23 8
i3 = strassen-saving 23 8 (s≤s z≤n) (m≤n⇒m≤1+n (m≤n⇒m≤1+n ≤-refl))   -- 0 < 8;  136 ≤ 138
i4 : 2 ^ 9 ≤ 7 ^ 4
i4 = boundary-strassen
