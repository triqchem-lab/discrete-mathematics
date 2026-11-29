{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckMatrix3Factor23 —— M32 独立检查件（Matrix3Factor23GF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② 秩 2 的矩阵 R2 = [[1,0,0],[0,1,0],[1,1,0]], 主元 (0,0): 两片由内核算出——
--      第一片 (1,0,1) ⊗ (1,0,0), 第二片 (0,1,1) ⊗ (0,1,0)（合起来第三行 = 第一行 + 第二行）; 补一片零后 det-sumOf≤2 用得上;
--   ③ 秩 1 的矩阵（主元不在 (0,0)）: 也得到两片, 类型对得上;
--   ④ 负对照: 单位阵只差「det = 0」这一个前提; 给出荒谬的 det = 0 就能推出任何东西——所以这条前提少不了。
module CheckMatrix3Factor23 where

open import Data.Nat using (_≤_; z≤n; s≤s)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)
open import Relation.Nullary using (Dec; ¬_)
open import Data.Sum using (_⊎_)
open import Data.Empty using (⊥)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; _⊕_; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3SumOfGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3CrossGF3 using (o₀; o₁)
open SumOf using (ℓ; rv; isSum)
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor23GF3

i₀ i₁ i₂ : Fin 3
i₀ = fzero
i₁ = fsuc fzero
i₂ = fsuc (fsuc fzero)

e₀ : Fin 3 → Trit
e₀ = I₃ i₀

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-factor₂₃ : ∀ (A : Mat₃) (r c : Fin 3) → A r c ≢ T₀ → det₃ A ≡ T₀ → SumOf 2 A
chk-factor₂₃ = factor₂₃

chk-dec⊎ : ∀ {P : Set} → Dec P → P ⊎ (¬ P)
chk-dec⊎ = dec⊎

chk-≢→o : ∀ (i r : Fin 3) → i ≢ r → (i ≡ o₀ r) ⊎ (i ≡ o₁ r)
chk-≢→o = ≢→o

--------------------------------------------------------------------------------
-- ② 秩 2 的矩阵, 主元 (0,0)
--------------------------------------------------------------------------------

-- R2 = [[1,0,0],[0,1,0],[1,1,0]]: 第三行 = 第一行 + 第二行
R2 : Mat₃
R2 fzero fzero = T₁
R2 fzero (fsuc fzero) = T₀
R2 fzero (fsuc (fsuc fzero)) = T₀
R2 (fsuc fzero) fzero = T₀
R2 (fsuc fzero) (fsuc fzero) = T₁
R2 (fsuc fzero) (fsuc (fsuc fzero)) = T₀
R2 (fsuc (fsuc fzero)) fzero = T₁
R2 (fsuc (fsuc fzero)) (fsuc fzero) = T₁
R2 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₀

chk-det-R2 : det₃ R2 ≡ T₀
chk-det-R2 = refl

f : SumOf 2 R2
f = factor₂₃ R2 i₀ i₀ (λ ()) chk-det-R2

-- 第一片: 左向量 e₀ + k = (1,0,1), 右向量 row₀(R2) = (1,0,0) = e₀（内核计算）
p : Fin 3 → Trit
p fzero = T₁
p (fsuc fzero) = T₀
p (fsuc (fsuc fzero)) = T₁

chk-ℓ₀ : ∀ i → (ℓ f fzero i) ≡ (p i)
chk-ℓ₀ fzero = refl
chk-ℓ₀ (fsuc fzero) = refl
chk-ℓ₀ (fsuc (fsuc fzero)) = refl

chk-rv₀ : ∀ j → (rv f fzero j) ≡ (e₀ j)
chk-rv₀ fzero = refl
chk-rv₀ (fsuc fzero) = refl
chk-rv₀ (fsuc (fsuc fzero)) = refl

-- 第二片: 左向量 (0,1,1), 右向量 (0,1,0)（内核计算）
w : Fin 3 → Trit
w fzero = T₀
w (fsuc fzero) = T₁
w (fsuc (fsuc fzero)) = T₁

z : Fin 3 → Trit
z fzero = T₀
z (fsuc fzero) = T₁
z (fsuc (fsuc fzero)) = T₀

chk-ℓ₁ : ∀ i → (ℓ f (fsuc fzero) i) ≡ (w i)
chk-ℓ₁ fzero = refl
chk-ℓ₁ (fsuc fzero) = refl
chk-ℓ₁ (fsuc (fsuc fzero)) = refl

chk-rv₁ : ∀ j → (rv f (fsuc fzero) j) ≡ (z j)
chk-rv₁ fzero = refl
chk-rv₁ (fsuc fzero) = refl
chk-rv₁ (fsuc (fsuc fzero)) = refl

-- 两片拼起来逐项等于 R2（isSum 的具体读法）
chk-sum : ∀ i j → ((p i ⊗ e₀ j) ⊕ ((w i ⊗ z j) ⊕ T₀)) ≡ (R2 i j)
chk-sum fzero fzero = refl
chk-sum fzero (fsuc fzero) = refl
chk-sum fzero (fsuc (fsuc fzero)) = refl
chk-sum (fsuc fzero) fzero = refl
chk-sum (fsuc fzero) (fsuc fzero) = refl
chk-sum (fsuc fzero) (fsuc (fsuc fzero)) = refl
chk-sum (fsuc (fsuc fzero)) fzero = refl
chk-sum (fsuc (fsuc fzero)) (fsuc fzero) = refl
chk-sum (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- 补一片零后 det-sumOf≤2 用得上
chk-f-det : det₃ R2 ≡ T₀
chk-f-det = det-sumOf≤2 (s≤s (s≤s z≤n)) f

--------------------------------------------------------------------------------
-- ③ 秩 1 的矩阵, 主元不在 (0,0)
--------------------------------------------------------------------------------

-- R1 = [[0,1,0],[0,0,0],[0,1,0]]: 秩 1, 主元 (0,1)
R1 : Mat₃
R1 fzero fzero = T₀
R1 fzero (fsuc fzero) = T₁
R1 fzero (fsuc (fsuc fzero)) = T₀
R1 (fsuc fzero) fzero = T₀
R1 (fsuc fzero) (fsuc fzero) = T₀
R1 (fsuc fzero) (fsuc (fsuc fzero)) = T₀
R1 (fsuc (fsuc fzero)) fzero = T₀
R1 (fsuc (fsuc fzero)) (fsuc fzero) = T₁
R1 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₀

f₁ : SumOf 2 R1
f₁ = factor₂₃ R1 i₀ i₁ (λ ()) refl

chk-f₁-det : det₃ R1 ≡ T₀
chk-f₁-det = det-sumOf≤2 (s≤s (s≤s z≤n)) f₁

--------------------------------------------------------------------------------
-- ④ 负对照
--------------------------------------------------------------------------------

T₁≢T₀ : T₁ ≡ T₀ → ⊥
T₁≢T₀ ()

-- 单位阵只差「det = 0」这一个前提: 给出它就能推出任何东西
fake-I : det₃ I₃ ≡ T₀ → ⊥
fake-I h = T₁≢T₀ (trans (sym det₃-I₃) h)
