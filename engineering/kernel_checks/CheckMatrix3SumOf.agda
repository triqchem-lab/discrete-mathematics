{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckMatrix3SumOf —— M30（第一块）独立检查件（Matrix3SumOfGF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② 端到端哨兵: 零片 → 三次 sumOf-suc → sumOf-cong, 把单位阵拼成三片; sumOf-++ 把三片与三片拼成六片;
--      「一片 ⊕ 一片」经 sumOf-++ 得到 SumOf 2, det-sumOf≤2 正好用得上; 去掉第一片、补零片的读法;
--   ③ 负对照: 单位阵不是至多两片（行列式为 1）、不是至多一片（左上角子式为 1）。
module CheckMatrix3SumOf where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Data.Empty using (⊥)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; _⊕_; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3SumOfGF3
open SumOf using (ℓ; rv; isSum)

-- 指标（只当值用）与坐标向量
i₀ i₁ i₂ : Fin 3
i₀ = fzero
i₁ = fsuc fzero
i₂ = fsuc (fsuc fzero)

e₀ e₁ e₂ : Fin 3 → Trit
e₀ = I₃ i₀
e₁ = I₃ i₁
e₂ = I₃ i₂

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-sumOf-++ : ∀ {k} {m} {A B : Mat₃} → SumOf k A → SumOf m B → SumOf (k + m) (λ i j → (A i j) ⊕ (B i j))
chk-sumOf-++ = sumOf-++

chk-det-≤2 : ∀ {k} {A : Mat₃} → k ≤ 2 → SumOf k A → det₃ A ≡ T₀
chk-det-≤2 = det-sumOf≤2

chk-det-2 : ∀ {A : Mat₃} → SumOf 2 A → det₃ A ≡ T₀
chk-det-2 = det-sumOf2

chk-minor-≤1 : ∀ {k} {A : Mat₃} → k ≤ 1 → SumOf k A → ∀ i k' j l → minor₂ A i k' j l ≡ T₀
chk-minor-≤1 = minor-sumOf≤1

chk-pad : ∀ {k} {A : Mat₃} → SumOf k A → SumOf (suc k) A
chk-pad = sumOf-pad

chk-head-tail : ∀ {m} {B : Mat₃} (s : SumOf (suc m) B) → ∀ i j → B i j ≡ (((ℓ s fzero i) ⊗ (rv s fzero j)) ⊕ (tailM s i j))
chk-head-tail = sumOf-head-tail

--------------------------------------------------------------------------------
-- ② 端到端哨兵
--------------------------------------------------------------------------------

-- 零矩阵与它的零片分解
zeroM : Mat₃
zeroM _ _ = T₀

sum₀ : SumOf zero zeroM
sum₀ = sumOf-0 (λ i j → refl)

-- 逐层 sumOf-suc 得到的矩阵（形状由 sumOf-suc 的类型逐字决定）
three-pieces : Mat₃
three-pieces i j = (((zeroM i j) ⊕ ((e₀ i) ⊗ (e₀ j))) ⊕ ((e₁ i) ⊗ (e₁ j))) ⊕ ((e₂ i) ⊗ (e₂ j))

I-raw : SumOf 3 three-pieces
I-raw = sumOf-suc e₂ e₂ (sumOf-suc e₁ e₁ (sumOf-suc e₀ e₀ sum₀))

-- 它逐项等于单位阵（内核计算）
three-is-I : ∀ i j → three-pieces i j ≡ I₃ i j
three-is-I fzero fzero = refl
three-is-I fzero (fsuc fzero) = refl
three-is-I fzero (fsuc (fsuc fzero)) = refl
three-is-I (fsuc fzero) fzero = refl
three-is-I (fsuc fzero) (fsuc fzero) = refl
three-is-I (fsuc fzero) (fsuc (fsuc fzero)) = refl
three-is-I (fsuc (fsuc fzero)) fzero = refl
three-is-I (fsuc (fsuc fzero)) (fsuc fzero) = refl
three-is-I (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- 单位阵的三片分解
I-sum₃ : SumOf 3 I₃
I-sum₃ = sumOf-cong three-is-I I-raw

-- 拼接: 三片 ⊕ 三片 = 六片
I⊕I : Mat₃
I⊕I i j = (I₃ i j) ⊕ (I₃ i j)

I-sum₆ : SumOf 6 I⊕I
I-sum₆ = sumOf-++ I-sum₃ I-sum₃

-- 片数的算术: 2 + 1 在类型里就是 3
two-plus-one : SumOf 2 I₃ → SumOf 1 I₃ → SumOf 3 I⊕I
two-plus-one = sumOf-++

-- 「一片 ⊕ 一片」经 sumOf-++ 得到两片, 于是行列式为零
chk-++-det : ∀ {A B : Mat₃} (sa : SumOf 1 A) (sb : SumOf 1 B) → det₃ (λ i j → (A i j) ⊕ (B i j)) ≡ T₀
chk-++-det sa sb = det-sumOf≤2 (s≤s (s≤s z≤n)) (sumOf-++ sa sb)

-- 零片: 行列式为零、子式为零（isSum 给出矩阵恒零）
chk-det-zero : det₃ zeroM ≡ T₀
chk-det-zero = det-sumOf≤2 z≤n sum₀

chk-minor-zero : minor₂ zeroM i₀ i₁ i₀ i₁ ≡ T₀
chk-minor-zero = minor-sumOf≤1 z≤n sum₀ i₀ i₁ i₀ i₁

-- 补一片零之后, 去掉第一片, 剩下的矩阵逐项等于原矩阵（内核计算）
sum₁-zero : SumOf 1 zeroM
sum₁-zero = sumOf-suc (λ _ → T₀) (λ _ → T₀) sum₀

chk-tail : ∀ i j → tailM sum₁-zero i j ≡ zeroM i j
chk-tail i j = refl

--------------------------------------------------------------------------------
-- ③ 负对照
--------------------------------------------------------------------------------

T₁≢T₀ : T₁ ≡ T₀ → ⊥
T₁≢T₀ ()

-- 单位阵的行列式为 1, 所以它不是至多两片
fake-I-≤2 : ∀ k → k ≤ 2 → SumOf k I₃ → ⊥
fake-I-≤2 k le s = T₁≢T₀ (trans (sym det₃-I₃) (det-sumOf≤2 le s))

-- 单位阵左上角的子式为 1, 所以它不是至多一片
minor-I : minor₂ I₃ i₀ i₁ i₀ i₁ ≡ T₁
minor-I = refl

fake-I-≤1 : ∀ k → k ≤ 1 → SumOf k I₃ → ⊥
fake-I-≤1 k le s = T₁≢T₀ (trans (sym minor-I) (minor-sumOf≤1 le s i₀ i₁ i₀ i₁))
