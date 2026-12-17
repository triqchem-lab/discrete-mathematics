{-# OPTIONS --rewriting --guardedness #-}
-- 微基准：内核归约时 let 绑定 / 函数实参 / 重复子项是否共享求值。isPrimeB 119993 是单位开销。
module SHAREB where

open import Data.Nat using (ℕ; zero; suc; _∸_; _%_)
open import Data.Bool using (Bool; true; false; _∧_; not)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.List using (all; []; _∷_)

isZero : ℕ → Bool
isZero zero = true
isZero (suc n) = false

-- 燃料 k：依次试除 2 … k+1（故意写得低效：O(n) 次除法，每次 O(n)）
noDiv : ℕ → ℕ → Bool
noDiv zero n = true
noDiv (suc d) n = (not (isZero (n % suc (suc d)))) ∧ noDiv d n

isPrimeB : ℕ → Bool
isPrimeB n = noDiv (n ∸ 2) n

probe : (isPrimeB 119993 ∧ isPrimeB 119993 ∧ isPrimeB 119993 ∧ isPrimeB 119993) ≡ true
probe = refl
