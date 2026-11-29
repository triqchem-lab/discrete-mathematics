{-# OPTIONS --guardedness #-}
module ExpLt where
open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
a : 0 < 4
a = s≤s (s≤s (s≤s z≤n))
b : 0 < 1
b = z≤n
c : 1 < 2
c = s≤s z≤n
-- 4 的形状
d : 4 ≡ suc (suc (suc (suc zero)))
d = refl
