{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckMatrix3Rank —— M33 独立检查件（Matrix3RankGF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② 四个具体矩阵的秩: 零矩阵 0、秩一 1、秩二 2、单位阵 3（内核计算）; 秩一矩阵那一片的左右向量恰是原向量;
--   ③ 负对照: lower 用起来——秩二矩阵不是一片、单位阵不是两片也不是零片、秩一矩阵不是零片;
--   ④ Laderman 的 23 个首因子: 秩为 3 的是第 4、14 项, 秩为 2 的是第 6、11、15、16 项, 秩的和 = 31（全部内核计算）。
module CheckMatrix3Rank where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_,_)
open import Data.Vec using (Vec) renaming (sum to Vec-sum; tabulate to Vec-tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Empty using (⊥)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3SumOfGF3
open SumOf using (ℓ; rv)
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (raL)

i₀ i₁ i₂ : Fin 3
i₀ = fzero
i₁ = fsuc fzero
i₂ = fsuc (fsuc fzero)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-RankF-rk : ∀ {A : Mat₃} → RankF A → ℕ
chk-RankF-rk = rk

chk-RankF-upper : ∀ {A : Mat₃} (ρ : RankF A) → SumOf (rk ρ) A
chk-RankF-upper = upper

chk-RankF-lower : ∀ {A : Mat₃} (ρ : RankF A) → ∀ k → SumOf k A → rk ρ ≤ k
chk-RankF-lower = lower

chk-rankF : ∀ (A : Mat₃) → RankF A
chk-rankF = rankF

--------------------------------------------------------------------------------
-- ② 四个具体矩阵
--------------------------------------------------------------------------------

-- 零矩阵
Z : Mat₃
Z _ _ = T₀

chk-rk-Z : rk (rankF Z) ≡ 0
chk-rk-Z = refl

-- 秩一矩阵 A1 = u ⊗ v, u = (1,1,1), v = (1,2,0)
u v : Fin 3 → Trit
u fzero = T₁
u (fsuc fzero) = T₁
u (fsuc (fsuc fzero)) = T₁
v fzero = T₁
v (fsuc fzero) = T₂
v (fsuc (fsuc fzero)) = T₀

A1 : Mat₃
A1 i j = (u i) ⊗ (v j)

chk-rk-A1 : rk (rankF A1) ≡ 1
chk-rk-A1 = refl

-- 那一片的左右向量（内核计算）: 左 = col₀(A1) = u ⊗ 1 = u, 右 = a⁻¹·row₀(A1) = v
chk-upper-ℓ : ∀ i → (ℓ (upper (rankF A1)) fzero i) ≡ (u i)
chk-upper-ℓ fzero = refl
chk-upper-ℓ (fsuc fzero) = refl
chk-upper-ℓ (fsuc (fsuc fzero)) = refl

chk-upper-rv : ∀ j → (rv (upper (rankF A1)) fzero j) ≡ (v j)
chk-upper-rv fzero = refl
chk-upper-rv (fsuc fzero) = refl
chk-upper-rv (fsuc (fsuc fzero)) = refl

-- 秩二矩阵 R2 = [[1,0,0],[0,1,0],[1,1,0]]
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

chk-rk-R2 : rk (rankF R2) ≡ 2
chk-rk-R2 = refl

-- 单位阵
chk-rk-I : rk (rankF I₃) ≡ 3
chk-rk-I = refl

--------------------------------------------------------------------------------
-- ③ 负对照
--------------------------------------------------------------------------------

2≤1→⊥ : 2 ≤ 1 → ⊥
2≤1→⊥ (s≤s ())

3≤2→⊥ : 3 ≤ 2 → ⊥
3≤2→⊥ (s≤s (s≤s ()))

1≤0→⊥ : 1 ≤ 0 → ⊥
1≤0→⊥ ()

3≤0→⊥ : 3 ≤ 0 → ⊥
3≤0→⊥ ()

-- 秩二矩阵不是一片
fake-R2-1 : SumOf 1 R2 → ⊥
fake-R2-1 s = 2≤1→⊥ (lower (rankF R2) 1 s)

-- 单位阵不是两片, 也不是零片
fake-I-2 : SumOf 2 I₃ → ⊥
fake-I-2 s = 3≤2→⊥ (lower (rankF I₃) 2 s)

fake-I-0 : SumOf 0 I₃ → ⊥
fake-I-0 s = 3≤0→⊥ (lower (rankF I₃) 0 s)

-- 秩一矩阵不是零片
fake-A1-0 : SumOf 0 A1 → ⊥
fake-A1-0 s = 1≤0→⊥ (lower (rankF A1) 0 s)

--------------------------------------------------------------------------------
-- ④ Laderman 的 23 个首因子
--------------------------------------------------------------------------------

-- 第 t 个首因子, 写成 Mat₃
lad : Fin 23 → Mat₃
lad t i j = raL t (i , j)

-- Fin 23 的指标不用数字字面量（库里数字字面量在这里被当成 ℕ）, 用 fsuc 链
t₄ t₆ t₁₁ t₁₄ t₁₅ t₁₆ : Fin 23
t₄ = (fsuc (fsuc (fsuc (fsuc fzero))))
t₆ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
t₁₁ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
t₁₄ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
t₁₅ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))
t₁₆ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))

-- 秩为 3 的两项
chk-rk-4 : rk (rankF (lad t₄)) ≡ 3
chk-rk-4 = refl

chk-rk-14 : rk (rankF (lad t₁₄)) ≡ 3
chk-rk-14 = refl

-- 秩为 2 的四项
chk-rk-6 : rk (rankF (lad t₆)) ≡ 2
chk-rk-6 = refl

chk-rk-11 : rk (rankF (lad t₁₁)) ≡ 2
chk-rk-11 = refl

chk-rk-15 : rk (rankF (lad t₁₅)) ≡ 2
chk-rk-15 = refl

chk-rk-16 : rk (rankF (lad t₁₆)) ≡ 2
chk-rk-16 = refl

-- 其余 17 项都是秩一（逐项内核计算）
t₀ t₁ t₂ t₃ t₅ t₇ t₈ t₉ t₁₀ t₁₂ t₁₃ t₁₇ t₁₈ t₁₉ t₂₀ t₂₁ t₂₂ : Fin 23
t₀ = fzero
t₁ = (fsuc fzero)
t₂ = (fsuc (fsuc fzero))
t₃ = (fsuc (fsuc (fsuc fzero)))
t₅ = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
t₇ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
t₈ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
t₉ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
t₁₀ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
t₁₂ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
t₁₃ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))
t₁₇ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))
t₁₈ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))
t₁₉ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))
t₂₀ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))
t₂₁ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))
t₂₂ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))

chk-rk-0 : rk (rankF (lad t₀)) ≡ 1
chk-rk-0 = refl
chk-rk-1 : rk (rankF (lad t₁)) ≡ 1
chk-rk-1 = refl
chk-rk-2 : rk (rankF (lad t₂)) ≡ 1
chk-rk-2 = refl
chk-rk-3 : rk (rankF (lad t₃)) ≡ 1
chk-rk-3 = refl
chk-rk-5 : rk (rankF (lad t₅)) ≡ 1
chk-rk-5 = refl
chk-rk-7 : rk (rankF (lad t₇)) ≡ 1
chk-rk-7 = refl
chk-rk-8 : rk (rankF (lad t₈)) ≡ 1
chk-rk-8 = refl
chk-rk-9 : rk (rankF (lad t₉)) ≡ 1
chk-rk-9 = refl
chk-rk-10 : rk (rankF (lad t₁₀)) ≡ 1
chk-rk-10 = refl
chk-rk-12 : rk (rankF (lad t₁₂)) ≡ 1
chk-rk-12 = refl
chk-rk-13 : rk (rankF (lad t₁₃)) ≡ 1
chk-rk-13 = refl
chk-rk-17 : rk (rankF (lad t₁₇)) ≡ 1
chk-rk-17 = refl
chk-rk-18 : rk (rankF (lad t₁₈)) ≡ 1
chk-rk-18 = refl
chk-rk-19 : rk (rankF (lad t₁₉)) ≡ 1
chk-rk-19 = refl
chk-rk-20 : rk (rankF (lad t₂₀)) ≡ 1
chk-rk-20 = refl
chk-rk-21 : rk (rankF (lad t₂₁)) ≡ 1
chk-rk-21 = refl
chk-rk-22 : rk (rankF (lad t₂₂)) ≡ 1
chk-rk-22 = refl

-- 23 个首因子的秩之和
total : ℕ
total = Vec-sum (Vec-tabulate {n = 23} (λ t → rk (rankF (lad t))))

-- 秩的和 = 31（内核计算）: 上面逐项算出的 17 个秩一、4 个秩二、2 个秩三
chk-total : total ≡ 31
chk-total = refl

