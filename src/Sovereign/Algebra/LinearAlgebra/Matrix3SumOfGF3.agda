{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3SumOfGF3
-- M30（第一块）: 「k 个秩一矩阵之和」的记录 SumOf —— 拼接引理与下界一侧的 SumOf 形状（2026-11-28 登记）。
--
-- 数学背景
--   Matrix3DetGF3（M29）证了「两个秩一矩阵之和的行列式为零」「秩一矩阵的每个二阶子式为零」。
--   要把 M27 的「片块数 N ≥ n³」换成「Σ 秩 ≥ n³」, 需要三样东西:
--     ① 一种说「A 是 k 个秩一矩阵之和」的记录: SumOf k A;
--     ② 拼接: SumOf k A、SumOf m B ⟹ SumOf (k + m) (A ⊕ B)。配上 5b 的 upper / lower 两个字段, 它就是「秩的次可加性」;
--     ③ M29 的推论换成 SumOf 的形状: 至多两片 ⟹ det₃ A ≡ T₀; 至多一片 ⟹ 每个二阶子式为零。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · SumOf（字段 ℓ / rv / isSum）;
--   · sumOf-0（零片）、sumOf-suc（多加一片）、sumOf-pad（补一片零）、sumOf-cong（点态相等可互换）;
--   · tailM / sumOf-tail / sumOf-head-tail（去掉第一片）;
--   · ★ sumOf-++ : SumOf k A → SumOf m B → SumOf (k + m) (λ i j → A i j ⊕ B i j);
--   · det-sumOf2、★ det-sumOf≤2（k ≤ 2 ⟹ det₃ A ≡ T₀）、≤1-cases、minor-sumOf≤1（k ≤ 1 ⟹ 全部二阶子式为零）。
--
-- 诚实边界
--   · 本件不改进任何下界, 没有定义「秩」, 也没有「Σ 秩 ≤ N」。它是 F-T5c（聚合）的机制核对:
--     立项书里 5c 的路线原先标着「先写 SumOf 的拼接引理, 写不出来这条机制就不成立」—— 现在写出来了。
--   · 只对 3×3, 且只对「片数至多 2 / 1」用了 M29; 片数更多时没有对应的「至多 k 片 ⟹ 某个 k + 1 阶子式为零」。
--
-- 复用（先查后写）
--   · Mat₃ / det₃ / det₃-ext / det₃-sum₂ / minor₂ / minor₂-ext / minor₂-rank₁（Matrix3DetGF3, M29）;
--   · ≤2-cases（TensorRankProfileGF3, M26）; sumFin（GF3LaplacianN）。
--
-- 工程注记
--   · 记录字段里的等式单独定型（isSum-suc / isSum-cong / isSum-tail）, 再装进 record { … }。
--   · 链式等式的方向: isSum s i j 读作「A ≡ Σ」; 接 cong (λ z → A ⊕ z) 的地方多数要 sym。
--   · ⊕ 与 ⊗ 混用时各自加括号（两者都没有 fixity 声明）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3SumOfGF3 where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (+-identityʳ; +-suc)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; ⊕-identityʳ; ⊕-assoc; ⊕-comm)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankProfileGF3 using (≤2-cases)

--------------------------------------------------------------------------------
-- §1 记录: A 是 k 个秩一矩阵之和
--------------------------------------------------------------------------------

record SumOf (k : ℕ) (A : Mat₃) : Set where
  field
    ℓ : Fin k → Fin 3 → Trit
    rv : Fin k → Fin 3 → Trit
    isSum : ∀ i j → A i j ≡ sumFin (λ u → (ℓ u i) ⊗ (rv u j))

open SumOf using (ℓ; rv; isSum)

--------------------------------------------------------------------------------
-- §2 基本构造
--------------------------------------------------------------------------------

-- 零片: 零矩阵
sumOf-0 : ∀ {A : Mat₃} → (∀ i j → A i j ≡ T₀) → SumOf zero A
sumOf-0 h = record { ℓ = λ () ; rv = λ () ; isSum = h }

-- 多加一片: 片的左右向量单独定义
ℓsuc rv-suc : ∀ {k} {A : Mat₃} → (Fin 3 → Trit) → (Fin 3 → Trit) → SumOf k A → Fin (suc k) → Fin 3 → Trit
ℓsuc u v s fzero = u
ℓsuc u v s (fsuc x) = ℓ s x
rv-suc u v s fzero = v
rv-suc u v s (fsuc x) = rv s x

isSum-suc : ∀ {k} {A : Mat₃} (u v : Fin 3 → Trit) (s : SumOf k A) →
            ∀ i j → (A i j) ⊕ ((u i) ⊗ (v j)) ≡ sumFin (λ w → (ℓsuc u v s w i) ⊗ (rv-suc u v s w j))
isSum-suc u v s i j =
  trans (cong (λ z → (z) ⊕ ((u i) ⊗ (v j))) (isSum s i j))
        (⊕-comm (sumFin (λ u₁ → (ℓ s u₁ i) ⊗ (rv s u₁ j))) ((u i) ⊗ (v j)))

sumOf-suc : ∀ {k} {A : Mat₃} (u v : Fin 3 → Trit) → SumOf k A → SumOf (suc k) (λ i j → (A i j) ⊕ ((u i) ⊗ (v j)))
sumOf-suc u v s = record { ℓ = ℓsuc u v s ; rv = rv-suc u v s ; isSum = isSum-suc u v s }

-- 点态相等的矩阵可以互换
isSum-cong : ∀ {k} {A B : Mat₃} (h : ∀ i j → A i j ≡ B i j) (s : SumOf k A) →
             ∀ i j → B i j ≡ sumFin (λ u → (ℓ s u i) ⊗ (rv s u j))
isSum-cong h s i j = trans (sym (h i j)) (isSum s i j)

sumOf-cong : ∀ {k} {A B : Mat₃} → (∀ i j → A i j ≡ B i j) → SumOf k A → SumOf k B
sumOf-cong h s = record { ℓ = ℓ s ; rv = rv s ; isSum = isSum-cong h s }

-- 补一片零: 片数加一, 矩阵不变
sumOf-pad : ∀ {k} {A : Mat₃} → SumOf k A → SumOf (suc k) A
sumOf-pad {k} {A} s = sumOf-cong (λ i j → ⊕-identityʳ (A i j)) (sumOf-suc (λ _ → T₀) (λ _ → T₀) s)

--------------------------------------------------------------------------------
-- §3 去掉第一片
--------------------------------------------------------------------------------

-- 去掉第一片之后剩下的矩阵
tailM : ∀ {m} {B : Mat₃} → SumOf (suc m) B → Mat₃
tailM s i j = sumFin (λ x → (ℓ s (fsuc x) i) ⊗ (rv s (fsuc x) j))

isSum-tail : ∀ {m} {B : Mat₃} (s : SumOf (suc m) B) →
             ∀ i j → tailM s i j ≡ sumFin (λ x → ((ℓ s (fsuc x) i)) ⊗ ((rv s (fsuc x) j)))
isSum-tail s i j = refl

sumOf-tail : ∀ {m} {B : Mat₃} (s : SumOf (suc m) B) → SumOf m (tailM s)
sumOf-tail s = record { ℓ = λ x → ℓ s (fsuc x) ; rv = λ x → rv s (fsuc x) ; isSum = isSum-tail s }

-- B = 第一片 ⊕ (去掉第一片后剩下的矩阵)
sumOf-head-tail : ∀ {m} {B : Mat₃} (s : SumOf (suc m) B) →
                  ∀ i j → B i j ≡ (((ℓ s fzero i) ⊗ (rv s fzero j)) ⊕ (tailM s i j))
sumOf-head-tail s i j = isSum s i j

--------------------------------------------------------------------------------
-- §4 ★ 拼接
--------------------------------------------------------------------------------

-- ★ SumOf k A 与 SumOf m B 拼成 SumOf (k + m) (A ⊕ B): 对 m 归纳, 每次把 B 的第一片接到 A ⊕ (B 去掉第一片) 上
sumOf-++ : ∀ {k} {m} {A B : Mat₃} → SumOf k A → SumOf m B → SumOf (k + m) (λ i j → (A i j) ⊕ (B i j))
sumOf-++ {k} {zero} {A} {B} sa sb =
  subst (λ n → SumOf n (λ i j → (A i j) ⊕ (B i j))) (sym (+-identityʳ k))
    (sumOf-cong (λ i j → sym (trans (cong (λ z → (A i j) ⊕ z) (isSum sb i j)) (⊕-identityʳ (A i j)))) sa)
sumOf-++ {k} {suc m} {A} {B} sa sb =
  subst (λ n → SumOf n (λ i j → (A i j) ⊕ (B i j))) (sym (+-suc k m))
    (sumOf-cong (λ i j → trans (⊕-assoc (A i j) (tailM sb i j) ((ℓ sb fzero i) ⊗ (rv sb fzero j)))
                        (trans (cong (λ z → (A i j) ⊕ z) (⊕-comm (tailM sb i j) ((ℓ sb fzero i) ⊗ (rv sb fzero j))))
                               (cong (λ z → (A i j) ⊕ z) (sym (isSum sb i j)))))
      (sumOf-suc (ℓ sb fzero) (rv sb fzero) (sumOf-++ {k} {m} {A} {tailM sb} sa (sumOf-tail sb))))

--------------------------------------------------------------------------------
-- §5 M29 的推论, 换成 SumOf 的形状
--------------------------------------------------------------------------------

-- 恰好两片: 行列式为零
det-sumOf2 : ∀ {A : Mat₃} (s : SumOf 2 A) → det₃ A ≡ T₀
det-sumOf2 {A} s =
  trans (det₃-ext (isSum s))
  (trans (det₃-ext (λ i j → cong (λ z → ((ℓ s fzero i) ⊗ (rv s fzero j)) ⊕ z)
                                  (⊕-identityʳ ((ℓ s (fsuc fzero) i) ⊗ (rv s (fsuc fzero) j)))))
         (det₃-sum₂ (ℓ s fzero) (ℓ s (fsuc fzero)) (rv s fzero) (rv s (fsuc fzero))))

-- 至多两片: 行列式为零（不足两片的补零片）
det-sumOf≤2 : ∀ {k} {A : Mat₃} → k ≤ 2 → SumOf k A → det₃ A ≡ T₀
det-sumOf≤2 {k} le s with ≤2-cases k le
... | inj₁ refl = det₃-ext (isSum s)
... | inj₂ (inj₁ refl) = det-sumOf2 (sumOf-pad s)
... | inj₂ (inj₂ refl) = det-sumOf2 s

-- k ≤ 1 ⟹ k ≡ 0 或 k ≡ 1
≤1-cases : ∀ k → k ≤ 1 → (k ≡ zero) ⊎ (k ≡ suc zero)
≤1-cases zero _ = inj₁ refl
≤1-cases (suc zero) _ = inj₂ refl
≤1-cases (suc (suc k)) (s≤s ())

-- 至多一片: 每个二阶子式为零
minor-sumOf≤1 : ∀ {k} {A : Mat₃} → k ≤ 1 → SumOf k A → ∀ i k' j l → minor₂ A i k' j l ≡ T₀
minor-sumOf≤1 {k} le s i k' j l with ≤1-cases k le
... | inj₁ refl = minor₂-ext i k' j l (isSum s)
... | inj₂ refl =
  trans (minor₂-ext i k' j l (isSum s))
  (trans (minor₂-ext i k' j l (λ p q → ⊕-identityʳ ((ℓ s fzero p) ⊗ (rv s fzero q))))
         (minor₂-rank₁ (ℓ s fzero) (rv s fzero) i k' j l))
