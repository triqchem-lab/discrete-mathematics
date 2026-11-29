{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckMatrix3Cross —— M30（第二块）独立检查件（Matrix3CrossGF3）, exit=0 即通过。
--   ① 主签名逐字重述（九条恒等式里的两条 + cross-det-0）;
--   ② 具体矩阵上的读法: 奇异矩阵 R2 在全部九个位置上 cross-det-0 都给出 T₀; 可逆矩阵 A 在 (0,0) 位置给出 T₁;
--   ③ 符号的内核对照: 可逆矩阵 A（全非零）在奇合位置 (0,1) 上右边是 T₂（= −a·det A）; 声称它是 T₁ 会得到 ⊥。
module CheckMatrix3Cross where

open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Data.Empty using (⊥)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3CrossGF3

i₀ i₁ i₂ : Fin 3
i₀ = fzero
i₁ = fsuc fzero
i₂ = fsuc (fsuc fzero)

-- 以 (r, c) 为主元的 2×2 交叉子式块的行列式（读法用）
blk : Mat₃ → Fin 3 → Fin 3 → Trit
blk A r c = (xminor A r c (o₀ r) (o₀ c) ⊗ xminor A r c (o₁ r) (o₁ c)) ⊕
            negate (xminor A r c (o₀ r) (o₁ c) ⊗ xminor A r c (o₁ r) (o₀ c))

-- 可逆矩阵 A = [[1,1,1],[1,2,1],[1,1,2]]: det = 3 − 1 − 1 = 1
A : Mat₃
A fzero fzero = T₁
A fzero (fsuc fzero) = T₁
A fzero (fsuc (fsuc fzero)) = T₁
A (fsuc fzero) fzero = T₁
A (fsuc fzero) (fsuc fzero) = T₂
A (fsuc fzero) (fsuc (fsuc fzero)) = T₁
A (fsuc (fsuc fzero)) fzero = T₁
A (fsuc (fsuc fzero)) (fsuc fzero) = T₁
A (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₂

-- 奇异矩阵 R2 = [[1,0,0],[0,1,0],[1,1,0]]: 第三列全零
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

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-cross-det-0 : ∀ (A : Mat₃) (r c : Fin 3) → det₃ A ≡ T₀ → blk A r c ≡ T₀
chk-cross-det-0 = cross-det-0

chk-cross-det-00 : ∀ (A : Mat₃) →
  ((xminor A fzero fzero (fsuc fzero) (fsuc fzero) ⊗ xminor A fzero fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ⊕
   negate (xminor A fzero fzero (fsuc fzero) (fsuc (fsuc fzero)) ⊗ xminor A fzero fzero (fsuc (fsuc fzero)) (fsuc fzero))) ≡
  (A fzero fzero ⊗ det₃ A)
chk-cross-det-00 = cross-det-0-0

chk-cross-det-01 : ∀ (A : Mat₃) →
  ((xminor A fzero (fsuc fzero) (fsuc fzero) fzero ⊗ xminor A fzero (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ⊕
   negate (xminor A fzero (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) ⊗ xminor A fzero (fsuc fzero) (fsuc (fsuc fzero)) fzero)) ≡
  negate (A fzero (fsuc fzero) ⊗ det₃ A)
chk-cross-det-01 = cross-det-0-1

--------------------------------------------------------------------------------
-- ② 具体矩阵上的读法
--------------------------------------------------------------------------------

chk-det-A : det₃ A ≡ T₁
chk-det-A = refl

chk-det-R2 : det₃ R2 ≡ T₀
chk-det-R2 = refl

-- 奇异矩阵: 九个位置全为零
chk-R2 : ∀ r c → blk R2 r c ≡ T₀
chk-R2 r c = cross-det-0 R2 r c refl

-- 可逆矩阵在偶合位置 (0,0): 右边是 a ⊗ det₃ A = 1（内核计算）
chk-A-00 : blk A i₀ i₀ ≡ T₁
chk-A-00 = cross-det-0-0 A

--------------------------------------------------------------------------------
-- ③ 符号的内核对照
--------------------------------------------------------------------------------

T₁≢T₂ : T₁ ≡ T₂ → ⊥
T₁≢T₂ ()

-- 奇合位置 (0,1): 右边是 negate (a ⊗ det₃ A) = T₂
chk-sign-01 : blk A i₀ i₁ ≡ T₂
chk-sign-01 = cross-det-0-1 A

-- 声称奇合位置的右边不带负号（= T₁）会得到矛盾
fake-nosign-01 : blk A i₀ i₁ ≡ (A i₀ i₁ ⊗ det₃ A) → ⊥
fake-nosign-01 h = T₁≢T₂ (trans (sym h) (cross-det-0-1 A))
