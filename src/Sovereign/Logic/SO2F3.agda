{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.SO2F3
-- GF(3) 上的 SO(2,F₃) = {A : 2×2 GF(3) 矩阵 | AᵀA = I 且 det A = 1}。
-- 复用 PhaseMatrixBridge 的 Mat2 / mulM / idM / R / negIM / negRM / Rot /
-- detM / Rot-hom / Rot-injective / R²≡2I / R⁴≡I，以及 DuodecClock.AlphaPower。
--
-- 证明：
--   1. Rot 的四个矩阵都在 SO(2,F₃) 中；
--   2. 反向：81 个 GF(3) 2×2 矩阵逐个案验，满足 SO(2) 条件的恰是 Rot 的四个像，
--      即 SO(2,F₃) 与 AlphaPower 双射（4 个元素），且 Rot 保乘法。
-- 即 SO(2,F₃) ≅ C₄（集合双射 + 乘法同态）。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.SO2F3 where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_; _,_; Σ; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.GroupTheory.DuodecClock
  using (AlphaPower; a0; a1; a2; a3; mulAlpha)
open import Sovereign.Algebra.GroupTheory.PhaseMatrixBridge
  using (Mat2; mat; m00; m01; m10; m11; mulM; idM; negIM; R; negRM;
         Rot; detM; Rot-hom; Rot-injective; R²≡2I; R⁴≡I)

--------------------------------------------------------------------------------
-- 1. 转置与 SO(2,F₃) 判据
--------------------------------------------------------------------------------

transposeM : Mat2 → Mat2
transposeM A = mat (m00 A) (m10 A) (m01 A) (m11 A)

record IsSO2 (A : Mat2) : Set where
  field
    orth : mulM (transposeM A) A ≡ idM
    det1 : detM A ≡ T₁

SO2 : Set
SO2 = Σ Mat2 IsSO2

-- 不等构造子的空等式（用于无效的 77 个矩阵）
abs01 : T₀ ≡ T₁ → ⊥
abs01 ()
abs10 : T₁ ≡ T₀ → ⊥
abs10 ()
abs02 : T₀ ≡ T₂ → ⊥
abs02 ()
abs20 : T₂ ≡ T₀ → ⊥
abs20 ()
abs12 : T₁ ≡ T₂ → ⊥
abs12 ()
abs21 : T₂ ≡ T₁ → ⊥
abs21 ()

-- SO(2,F₃) 的每个元素都等于 Rot a（a : AlphaPower）
isSO2→rot : ∀ A → IsSO2 A → Σ AlphaPower (λ a → A ≡ Rot a)

isSO2→rot (mat T₀ T₀ T₀ T₀) S = ⊥-elim (abs01 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₀ T₀ T₁) S = ⊥-elim (abs01 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₀ T₀ T₂) S = ⊥-elim (abs01 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₀ T₁ T₀) S = ⊥-elim (abs01 (cong m11 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₀ T₁ T₁) S = ⊥-elim (abs10 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₀ T₁ T₂) S = ⊥-elim (abs20 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₀ T₂ T₀) S = ⊥-elim (abs01 (cong m11 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₀ T₂ T₁) S = ⊥-elim (abs20 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₀ T₂ T₂) S = ⊥-elim (abs10 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₁ T₀ T₀) S = ⊥-elim (abs01 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₁ T₀ T₁) S = ⊥-elim (abs01 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₁ T₀ T₂) S = ⊥-elim (abs01 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₁ T₁ T₀) S = ⊥-elim (abs21 (IsSO2.det1 S))
isSO2→rot (mat T₀ T₁ T₁ T₁) S = ⊥-elim (abs10 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₁ T₁ T₂) S = ⊥-elim (abs20 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₁ T₂ T₀) _ = a3 , refl
isSO2→rot (mat T₀ T₁ T₂ T₁) S = ⊥-elim (abs20 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₁ T₂ T₂) S = ⊥-elim (abs10 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₂ T₀ T₀) S = ⊥-elim (abs01 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₂ T₀ T₁) S = ⊥-elim (abs01 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₂ T₀ T₂) S = ⊥-elim (abs01 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₂ T₁ T₀) _ = a1 , refl
isSO2→rot (mat T₀ T₂ T₁ T₁) S = ⊥-elim (abs10 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₂ T₁ T₂) S = ⊥-elim (abs20 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₂ T₂ T₀) S = ⊥-elim (abs21 (IsSO2.det1 S))
isSO2→rot (mat T₀ T₂ T₂ T₁) S = ⊥-elim (abs20 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₀ T₂ T₂ T₂) S = ⊥-elim (abs10 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₀ T₀ T₀) S = ⊥-elim (abs01 (cong m11 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₀ T₀ T₁) _ = a0 , refl
isSO2→rot (mat T₁ T₀ T₀ T₂) S = ⊥-elim (abs21 (IsSO2.det1 S))
isSO2→rot (mat T₁ T₀ T₁ T₀) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₀ T₁ T₁) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₀ T₁ T₂) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₀ T₂ T₀) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₀ T₂ T₁) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₀ T₂ T₂) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₁ T₀ T₀) S = ⊥-elim (abs10 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₁ T₀ T₁) S = ⊥-elim (abs10 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₁ T₀ T₂) S = ⊥-elim (abs10 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₁ T₁ T₀) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₁ T₁ T₁) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₁ T₁ T₂) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₁ T₂ T₀) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₁ T₂ T₁) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₁ T₂ T₂) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₂ T₀ T₀) S = ⊥-elim (abs20 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₂ T₀ T₁) S = ⊥-elim (abs20 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₂ T₀ T₂) S = ⊥-elim (abs20 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₂ T₁ T₀) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₂ T₁ T₁) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₂ T₁ T₂) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₂ T₂ T₀) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₂ T₂ T₁) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₁ T₂ T₂ T₂) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₀ T₀ T₀) S = ⊥-elim (abs01 (cong m11 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₀ T₀ T₁) S = ⊥-elim (abs21 (IsSO2.det1 S))
isSO2→rot (mat T₂ T₀ T₀ T₂) _ = a2 , refl
isSO2→rot (mat T₂ T₀ T₁ T₀) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₀ T₁ T₁) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₀ T₁ T₂) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₀ T₂ T₀) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₀ T₂ T₁) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₀ T₂ T₂) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₁ T₀ T₀) S = ⊥-elim (abs20 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₁ T₀ T₁) S = ⊥-elim (abs20 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₁ T₀ T₂) S = ⊥-elim (abs20 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₁ T₁ T₀) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₁ T₁ T₁) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₁ T₁ T₂) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₁ T₂ T₀) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₁ T₂ T₁) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₁ T₂ T₂) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₂ T₀ T₀) S = ⊥-elim (abs10 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₂ T₀ T₁) S = ⊥-elim (abs10 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₂ T₀ T₂) S = ⊥-elim (abs10 (cong m01 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₂ T₁ T₀) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₂ T₁ T₁) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₂ T₁ T₂) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₂ T₂ T₀) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₂ T₂ T₁) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))
isSO2→rot (mat T₂ T₂ T₂ T₂) S = ⊥-elim (abs21 (cong m00 (IsSO2.orth S)))


--------------------------------------------------------------------------------
-- 2. C₄ 的四个旋转都在 SO(2,F₃) 中
--------------------------------------------------------------------------------

rot-is-SO2 : ∀ a → IsSO2 (Rot a)
rot-is-SO2 a0 = record { orth = refl ; det1 = refl }
rot-is-SO2 a1 = record { orth = refl ; det1 = refl }
rot-is-SO2 a2 = record { orth = refl ; det1 = refl }
rot-is-SO2 a3 = record { orth = refl ; det1 = refl }

rot→SO2 : AlphaPower → SO2
rot→SO2 a = Rot a , rot-is-SO2 a

--------------------------------------------------------------------------------
-- 3. 同态、单射与 R 的阶
--------------------------------------------------------------------------------

rot→SO2-hom : ∀ a b → proj₁ (rot→SO2 (mulAlpha a b))
  ≡ mulM (proj₁ (rot→SO2 a)) (proj₁ (rot→SO2 b))
rot→SO2-hom = Rot-hom

rot→SO2-injective : ∀ a b → rot→SO2 a ≡ rot→SO2 b → a ≡ b
rot→SO2-injective a b e = Rot-injective a b (cong proj₁ e)

so2-unit : proj₁ (rot→SO2 a0) ≡ idM
so2-unit = refl

so2-R-order-4 :
  (mulM (mulM R R) (mulM R R) ≡ idM) × (mulM R R ≡ negIM)
so2-R-order-4 = R⁴≡I , R²≡2I

negIM-not-idM : negIM ≡ idM → ⊥
negIM-not-idM ()

so2-R-order-not-2 : mulM R R ≡ idM → ⊥
so2-R-order-not-2 e = negIM-not-idM (trans (sym R²≡2I) e)

--------------------------------------------------------------------------------
-- 4. 双射与往返（SO(2,F₃) ≅ C₄）
--------------------------------------------------------------------------------

SO2→AlphaPower : SO2 → AlphaPower
SO2→AlphaPower (A , S) = proj₁ (isSO2→rot A S)

-- 矩阵层面的往返：Rot (SO2→AlphaPower A) ≡ A，不比较 IsSO2 证明项。
rot-SO2→AlphaPower : ∀ A S → Rot (SO2→AlphaPower (A , S)) ≡ A
rot-SO2→AlphaPower A S = sym (proj₂ (isSO2→rot A S))

AlphaPower→SO2-round : ∀ a → SO2→AlphaPower (rot→SO2 a) ≡ a
AlphaPower→SO2-round a =
  Rot-injective _ a (rot-SO2→AlphaPower (Rot a) (rot-is-SO2 a))

SO2-is-C4 :
  (∀ a b → proj₁ (rot→SO2 (mulAlpha a b))
           ≡ mulM (proj₁ (rot→SO2 a)) (proj₁ (rot→SO2 b)))
  × (∀ a → SO2→AlphaPower (rot→SO2 a) ≡ a)
  × (∀ A S → Rot (SO2→AlphaPower (A , S)) ≡ A)
SO2-is-C4 = rot→SO2-hom , AlphaPower→SO2-round , rot-SO2→AlphaPower
