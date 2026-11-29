{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckMatrix3Det —— M29 独立检查件（Matrix3DetGF3）, exit=0 即通过。
--   ① 主签名逐字重述（7 项）;
--   ② 具体矩阵上的读法: diag(1,2,1) 的行列式 = 2（与 Complexity3.diag-det 同值）; 单位阵左上角的子式 = 1;
--      det₃-ext / minor₂-ext 的非空转（用在一对点态相等、写法不同的矩阵上）; 三条恒等式在具体向量上的实例;
--   ③ 负对照: 声称「单位阵 = e₀⊗e₀ + e₁⊗e₁」（右边其实是 diag(1,1,0)）会得到 ⊥;
--      声称「单位阵是秩一矩阵」会得到 ⊥; 行列式非零的具体矩阵, 对抽象的 u₀ u₁ v₀ v₁ 两片拼不出;
--   ④ 锐性: diag(1,1,0) 是两片之和、行列式为 0; 单位阵是三片之和、行列式为 1 ——
--      所以「两片」不能改进成「三片」。
module CheckMatrix3Det where

open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊕-identityʳ)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3

-- 指标（只当值用; 做模式时必须写构造子）
i₀ i₁ i₂ : Fin 3
i₀ = fzero
i₁ = fsuc fzero
i₂ = fsuc (fsuc fzero)

-- 坐标向量（I₃ = δc 的三行）
e₀ e₁ e₂ : Fin 3 → Trit
e₀ = I₃ i₀
e₁ = I₃ i₁
e₂ = I₃ i₂

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-det₃-type : Mat₃ → Trit
chk-det₃-type = det₃

chk-minor₂-type : Mat₃ → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Trit
chk-minor₂-type = minor₂

chk-det-sum₂ : ∀ (u₀ u₁ v₀ v₁ : Fin 3 → Trit) → det₃ (λ i j → (u₀ i ⊗ v₀ j) ⊕ (u₁ i ⊗ v₁ j)) ≡ T₀
chk-det-sum₂ = det₃-sum₂

chk-det-rank₁ : ∀ (u v : Fin 3 → Trit) → det₃ (λ i j → u i ⊗ v j) ≡ T₀
chk-det-rank₁ = det₃-rank₁

chk-det-ne0 :
  ∀ (u₀ u₁ v₀ v₁ : Fin 3 → Trit) (A : Mat₃) → det₃ A ≢ T₀ →
  ¬ (∀ i j → A i j ≡ (u₀ i ⊗ v₀ j) ⊕ (u₁ i ⊗ v₁ j))
chk-det-ne0 = det₃≠0→¬sum₂

chk-minor-rank₁ : ∀ (u v : Fin 3 → Trit) (i k j l : Fin 3) → minor₂ (λ p q → u p ⊗ v q) i k j l ≡ T₀
chk-minor-rank₁ = minor₂-rank₁

chk-minor-ne0 :
  ∀ (u v : Fin 3 → Trit) (A : Mat₃) (i k j l : Fin 3) → minor₂ A i k j l ≢ T₀ →
  ¬ (∀ p q → A p q ≡ u p ⊗ v q)
chk-minor-ne0 = minor₂≠0→¬rank₁

--------------------------------------------------------------------------------
-- ② 具体矩阵上的读法
--------------------------------------------------------------------------------

-- diag(1, 2, 1)
D : Mat₃
D fzero fzero = T₁
D fzero (fsuc fzero) = T₀
D fzero (fsuc (fsuc fzero)) = T₀
D (fsuc fzero) fzero = T₀
D (fsuc fzero) (fsuc fzero) = T₂
D (fsuc fzero) (fsuc (fsuc fzero)) = T₀
D (fsuc (fsuc fzero)) fzero = T₀
D (fsuc (fsuc fzero)) (fsuc fzero) = T₀
D (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₁

-- 行列式 = 1·2·1 = 2
chk-det-D : det₃ D ≡ T₂
chk-det-D = refl

-- 单位阵左上角的 2×2 子式 = 1
chk-minor-I : minor₂ I₃ i₀ i₁ i₀ i₁ ≡ T₁
chk-minor-I = refl

-- det₃-ext 的非空转: D 与「D ⊕ 0」点态相等, 行列式随之相等
D₀ : Mat₃
D₀ i j = D i j ⊕ T₀

chk-det-ext : det₃ D ≡ det₃ D₀
chk-det-ext = det₃-ext (λ i j → ⊕-identityʳ (D i j))

-- minor₂-ext 的非空转
chk-minor-ext : minor₂ I₃ i₀ i₁ i₀ i₁ ≡ minor₂ (λ p q → I₃ p q ⊕ T₀) i₀ i₁ i₀ i₁
chk-minor-ext = minor₂-ext i₀ i₁ i₀ i₁ (λ p q → ⊕-identityʳ (I₃ p q))

-- 三条恒等式在具体向量上的实例（两边都由内核归约）
chk-det-rank₁-concrete : det₃ (λ i j → e₀ i ⊗ e₁ j) ≡ T₀
chk-det-rank₁-concrete = det₃-rank₁ e₀ e₁

chk-minor-rank₁-concrete : minor₂ (λ p q → e₁ p ⊗ e₂ q) i₀ i₂ i₀ i₁ ≡ T₀
chk-minor-rank₁-concrete = minor₂-rank₁ e₁ e₂ i₀ i₂ i₀ i₁

chk-sum₂-concrete : det₃ (λ i j → (e₀ i ⊗ e₁ j) ⊕ (e₂ i ⊗ e₀ j)) ≡ T₀
chk-sum₂-concrete = det₃-sum₂ e₀ e₂ e₁ e₀

--------------------------------------------------------------------------------
-- ③ 负对照
--------------------------------------------------------------------------------

-- 「单位阵 = e₀⊗e₀ + e₁⊗e₁」: 右边其实是 diag(1,1,0), 这个假设是荒谬的
fake-I-sum₂ : (∀ i j → I₃ i j ≡ (e₀ i ⊗ e₀ j) ⊕ (e₁ i ⊗ e₁ j)) → ⊥
fake-I-sum₂ h = I₃-¬sum₂ e₀ e₁ e₀ e₁ h

-- 「单位阵是秩一矩阵」是荒谬的（子式 (行 0 1, 列 0 1) = 1）
fake-I-rank₁ : ∀ (u v : Fin 3 → Trit) → (∀ p q → I₃ p q ≡ u p ⊗ v q) → ⊥
fake-I-rank₁ u v h = minor₂≠0→¬rank₁ u v I₃ i₀ i₁ i₀ i₁ (λ ()) h

-- 行列式非零的具体矩阵 D: 对抽象的 u₀ u₁ v₀ v₁, 两片拼不出
D-¬sum₂ : ∀ (u₀ u₁ v₀ v₁ : Fin 3 → Trit) → ¬ (∀ i j → D i j ≡ (u₀ i ⊗ v₀ j) ⊕ (u₁ i ⊗ v₁ j))
D-¬sum₂ u₀ u₁ v₀ v₁ = det₃≠0→¬sum₂ u₀ u₁ v₀ v₁ D (λ ())

--------------------------------------------------------------------------------
-- ④ 锐性
--------------------------------------------------------------------------------

-- diag(1,1,0): 两片之和
two-pieces : Mat₃
two-pieces i j = (e₀ i ⊗ e₀ j) ⊕ (e₁ i ⊗ e₁ j)

-- det₃-sum₂ 在两片处取到: 行列式为 0（内核计算）
chk-two-det : det₃ two-pieces ≡ T₀
chk-two-det = refl

-- 单位阵: 三片之和
three-pieces : Mat₃
three-pieces i j = (e₀ i ⊗ e₀ j) ⊕ ((e₁ i ⊗ e₁ j) ⊕ (e₂ i ⊗ e₂ j))

chk-three-is-I : ∀ i j → three-pieces i j ≡ I₃ i j
chk-three-is-I fzero fzero = refl
chk-three-is-I fzero (fsuc fzero) = refl
chk-three-is-I fzero (fsuc (fsuc fzero)) = refl
chk-three-is-I (fsuc fzero) fzero = refl
chk-three-is-I (fsuc fzero) (fsuc fzero) = refl
chk-three-is-I (fsuc fzero) (fsuc (fsuc fzero)) = refl
chk-three-is-I (fsuc (fsuc fzero)) fzero = refl
chk-three-is-I (fsuc (fsuc fzero)) (fsuc fzero) = refl
chk-three-is-I (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- 行列式为 1（内核计算）
chk-three-det : det₃ three-pieces ≡ T₁
chk-three-det = refl

-- 所以单位阵不是两片之和: det₃-sum₂ 的「两片」不能改进成「三片」
chk-I-not-two : ∀ (u₀ u₁ v₀ v₁ : Fin 3 → Trit) → ¬ (∀ i j → three-pieces i j ≡ (u₀ i ⊗ v₀ j) ⊕ (u₁ i ⊗ v₁ j))
chk-I-not-two u₀ u₁ v₀ v₁ h = I₃-¬sum₂ u₀ u₁ v₀ v₁ (λ i j → trans (sym (chk-three-is-I i j)) (h i j))
