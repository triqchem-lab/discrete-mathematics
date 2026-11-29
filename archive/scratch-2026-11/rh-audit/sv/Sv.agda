module Sv where
open import Data.Nat using (ℕ; _+_; _*_; _^_; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; *-monoˡ-≤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:*_; _:+_; con; _:=_)

-- 直接
t : ∀ m x → 3 * m * x ≡ 3 * (m * x)
t m x = solve 2 (λ m′ x′ → con 3 :* m′ :* x′ := con 3 :* (m′ :* x′)) refl m x

-- 放在 ≤ 链里（右边是元变量）
u : ∀ m x y → m * x ≤ y → 3 * m * x ≤ 3 * y
u m x y h = ≤-trans (≤-reflexive (solve 2 (λ m′ x′ → con 3 :* m′ :* x′ := con 3 :* (m′ :* x′)) refl m x))
               (*-monoˡ-≤ 3 h)

-- 先写成类型完整的绑定
v : ∀ m x y → m * x ≤ y → 3 * m * x ≤ 3 * y
v m x y h = ≤-trans (≤-reflexive e) (*-monoˡ-≤ 3 h)
  where
  e : 3 * m * x ≡ 3 * (m * x)
  e = solve 2 (λ m′ x′ → con 3 :* m′ :* x′ := con 3 :* (m′ :* x′)) refl m x

-- 不用 con 3
w : ∀ m x → 3 * m * x ≡ 3 * (m * x)
w m x = solve 2 (λ m′ x′ → con 3 :* m′ :* x′ := con 3 :* (m′ :* x′)) refl m x
