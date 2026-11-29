{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckMatrix3Factor2 —— M31 独立检查件（Matrix3Factor2GF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② factor₂ 的三种情形各一个具体 2×2 矩阵: 读出的 (u₀, u₁, v₀, v₁) 由内核计算核对;
--   ③ factor₁ 在一个具体的秩一矩阵上: 左右向量由内核算出, 恰是原向量; 补一片零后 det-sumOf≤2 用得上;
--      与另一片拼接得到两片;
--   ④ 负对照: 单位阵不满足 factor₁ 的前提（交叉子式 (i₁, i₁) 为 1）。
module CheckMatrix3Factor2 where

open import Data.Nat using (_≤_; z≤n; s≤s)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; Σ; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)
open import Data.Empty using (⊥)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3CrossGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3SumOfGF3
open SumOf using (ℓ; rv; isSum)
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor2GF3

i₀ i₁ i₂ : Fin 3
i₀ = fzero
i₁ = fsuc fzero
i₂ = fsuc (fsuc fzero)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-factor₂-type : ∀ (x y z w : Trit) → ((x ⊗ w) ⊕ negate (y ⊗ z)) ≡ T₀ →
  Σ (Trit × Trit × Trit × Trit) (λ (u₀ , u₁ , v₀ , v₁) →
    (x ≡ (u₀ ⊗ v₀)) × (y ≡ (u₀ ⊗ v₁)) × (z ≡ (u₁ ⊗ v₀)) × (w ≡ (u₁ ⊗ v₁)))
chk-factor₂-type = factor₂

chk-factor₁-type : ∀ (A : Mat₃) (r c : Fin 3) → A r c ≢ T₀ → (∀ p q → xminor A r c p q ≡ T₀) → SumOf 1 A
chk-factor₁-type = factor₁

--------------------------------------------------------------------------------
-- ② factor₂ 的三种情形
--------------------------------------------------------------------------------

-- x ≠ 0: [[1, 1], [2, 2]] = (1, 2) ⊗ (1, 1)
det-a : ((T₁ ⊗ T₂) ⊕ negate (T₁ ⊗ T₂)) ≡ T₀
det-a = refl

f₂a = factor₂ T₁ T₁ T₂ T₂ det-a

chk-f₂a : proj₁ f₂a ≡ (T₁ , T₂ , T₁ , T₁)
chk-f₂a = refl

-- 读出的第二条等式: y ≡ u₀ ⊗ v₁
chk-f₂a-y : T₁ ≡ (T₁ ⊗ T₁)
chk-f₂a-y = proj₁ (proj₂ (proj₂ f₂a))

-- x = 0、z = 0（第一列全零）: [[0, 1], [0, 2]] = (1, 2) ⊗ (0, 1)
det-b : ((T₀ ⊗ T₂) ⊕ negate (T₁ ⊗ T₀)) ≡ T₀
det-b = refl

chk-f₂b : proj₁ (factor₂ T₀ T₁ T₀ T₂ det-b) ≡ (T₁ , T₂ , T₀ , T₁)
chk-f₂b = refl

-- x = 0、y = 0（第一行全零）: [[0, 0], [1, 2]] = (0, 1) ⊗ (1, 2)
det-c : ((T₀ ⊗ T₂) ⊕ negate (T₀ ⊗ T₁)) ≡ T₀
det-c = refl

chk-f₂c : proj₁ (factor₂ T₀ T₀ T₁ T₂ det-c) ≡ (T₀ , T₁ , T₁ , T₂)
chk-f₂c = refl

--------------------------------------------------------------------------------
-- ③ factor₁: A1 = u ⊗ v, u = (1, 1, 1), v = (1, 2, 0); 主元 (0, 0)
--------------------------------------------------------------------------------

u v : Fin 3 → Trit
u fzero = T₁
u (fsuc fzero) = T₁
u (fsuc (fsuc fzero)) = T₁
v fzero = T₁
v (fsuc fzero) = T₂
v (fsuc (fsuc fzero)) = T₀

A1 : Mat₃
A1 i j = (u i) ⊗ (v j)

A1-00 : A1 i₀ i₀ ≢ T₀
A1-00 = λ ()

f₁ : SumOf 1 A1
f₁ = factor₁ A1 i₀ i₀ A1-00 (λ p q → xminor-rank₁ u v i₀ i₀ p q)

-- 左向量 = col₀(A1) = u ⊗ 1 = u; 右向量 = a⁻¹·row₀(A1) = v（内核计算）
chk-ℓ : ∀ i → (ℓ f₁ fzero i) ≡ (u i)
chk-ℓ fzero = refl
chk-ℓ (fsuc fzero) = refl
chk-ℓ (fsuc (fsuc fzero)) = refl

chk-rv : ∀ j → (rv f₁ fzero j) ≡ (v j)
chk-rv fzero = refl
chk-rv (fsuc fzero) = refl
chk-rv (fsuc (fsuc fzero)) = refl

-- 补一片零后 det-sumOf≤2 用得上: A1 的行列式为零
chk-A1-det : det₃ A1 ≡ T₀
chk-A1-det = det-sumOf≤2 (s≤s (s≤s z≤n)) (sumOf-pad f₁)

-- 与另一片 e₂ ⊗ e₀ 拼接: 两片
e₀ e₂ : Fin 3 → Trit
e₀ = I₃ i₀
e₂ = I₃ i₂

g₁ : SumOf 1 (λ i j → (e₂ i) ⊗ (e₀ j))
g₁ = sumOf-suc e₂ e₀ (sumOf-0 (λ i j → refl))

A2 : Mat₃
A2 i j = (A1 i j) ⊕ ((e₂ i) ⊗ (e₀ j))

f₂ : SumOf 2 A2
f₂ = sumOf-++ f₁ g₁

--------------------------------------------------------------------------------
-- ④ 负对照
--------------------------------------------------------------------------------

T₁≢T₀ : T₁ ≡ T₀ → ⊥
T₁≢T₀ ()

-- 单位阵的交叉子式 (i₁, i₁) 为 1, 所以 factor₁ 的前提对它不成立
fake-I-factor₁ : (∀ p q → xminor I₃ i₀ i₀ p q ≡ T₀) → ⊥
fake-I-factor₁ h = T₁≢T₀ (h i₁ i₁)
