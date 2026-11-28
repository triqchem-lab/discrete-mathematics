{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3Factor2GF3
-- M31（5b ②）: 两个闭式分解 —— 2×2 奇异矩阵是秩一的; 主元非零且交叉子式全零的 3×3 矩阵是一片（2026-11-28 登记）。
--
-- 数学背景
--   ① factor₂: 设 [[x, y], [z, w]] 的行列式 x·w − y·z = 0。
--      x ≠ 0 时 [[x, y], [z, w]] = (x, z) ⊗ (1, y·x⁻¹);
--      x = 0 时 y·z = 0, 于是第一列全零或第一行全零, 对应 (y, w) ⊗ (0, 1) 或 (0, 1) ⊗ (z, w)。
--   ② factor₁: 设 a = A(r,c) ≠ 0 且全部交叉子式 a·A(p,q) − A(p,c)·A(r,q) = 0。两边乘 a⁻¹ 得
--      A(p,q) = A(p,c)·(a⁻¹·A(r,q)), 即 A = col_c(A) ⊗ (a⁻¹·row_r(A))。
--   两条都是 F-T5b（秩函数 + 上界一侧）要用的「能用多少片拼成」。公式先在全枚举上验证
--   （engineering/oracle_matrix_rank3_gf3.py 的 factor3 / factor2, 19683 个矩阵）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · 带逆元的两条小引理: ⊗-inv-cancel（a·(x·a⁻¹) = x）、⊗-invʳ（a·a⁻¹ = 1）;
--   · ⊖-zero→≡（X − Y = 0 ⟹ X = Y）、neg-zero→zero;
--   · ★ factor₂ : 2×2 奇异矩阵 ⟹ 四个数是 u ⊗ v 的四个项;
--   · ★ factor₁ : A(r,c) ≠ 0、交叉子式全零 ⟹ SumOf 1 A。
--
-- 诚实边界
--   · 本件不改进任何下界, 没有定义「秩」。「主元非零 + det A = 0 ⟹ 至多两片」（要用 2×2 的分解与
--     Matrix3CrossGF3 的 cross-det-0）与搜索、秩记录都不在本件。
--
-- 复用（先查后写）: inv3 / p-scale-cancel（GF3RowOps）; no-zero-divisor（Jacobian/LinearAlgebra）;
--   SumOf（Matrix3SumOfGF3）; xminor（Matrix3CrossGF3）; TritSolver（TritStdlibRing）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3Factor2GF3 where

open import Data.Nat using (zero; suc)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; Σ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate; ⊕-identityˡ; ⊕-identityʳ;
  ⊗-identityˡ; ⊗-identityʳ; ⊗-zeroˡ; ⊗-zeroʳ)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver; _≟ₜ_)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.Jacobian.LinearAlgebra using (no-zero-divisor)
open import Sovereign.Algebra.LinearAlgebra.GF3RowOps using (inv3; p-scale-cancel)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3CrossGF3 using (xminor)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SumOfGF3

open SumOf using (ℓ; rv; isSum)

--------------------------------------------------------------------------------
-- §1 小引理
--------------------------------------------------------------------------------

-- a·(x·a⁻¹) ≡ x
⊗-inv-cancel : ∀ (a x : Trit) → a ≢ T₀ → (a ⊗ (x ⊗ inv3 a)) ≡ x
⊗-inv-cancel a x a≢0 =
  trans (TritSolver.solve 3 (λ p q r → p :* (q :* r) := r :* (p :* q)) refl a x (inv3 a))
        (p-scale-cancel a x a≢0)

-- a·a⁻¹ ≡ 1
⊗-invʳ : ∀ (a : Trit) → a ≢ T₀ → (a ⊗ inv3 a) ≡ T₁
⊗-invʳ a a≢0 = trans (sym (cong (λ y → (a ⊗ y)) (⊗-identityˡ (inv3 a)))) (⊗-inv-cancel a T₁ a≢0)

-- X − Y ≡ 0 ⟹ X ≡ Y
⊖-zero→≡ : ∀ (X Y : Trit) → (X ⊕ negate Y) ≡ T₀ → X ≡ Y
⊖-zero→≡ X Y h =
  trans (sym (TritSolver.solve 2 (λ p q → (p :+ :- q) :+ q := p) refl X Y))
        (trans (cong (λ e → (e ⊕ Y)) h) (⊕-identityˡ Y))

-- negate y ≡ 0 ⟹ y ≡ 0
neg-zero→zero : ∀ (y : Trit) → negate y ≡ T₀ → y ≡ T₀
neg-zero→zero T₀ _ = refl
neg-zero→zero T₁ ()
neg-zero→zero T₂ ()

--------------------------------------------------------------------------------
-- §2 ★ 2×2 奇异矩阵是秩一的
--------------------------------------------------------------------------------

-- 辅助: x ≠ 0 且 x·w − y·z = 0 ⟹ w = x⁻¹·(y·z)
factor₂-w : ∀ (x y z w : Trit) → x ≢ T₀ → ((x ⊗ w) ⊕ negate (y ⊗ z)) ≡ T₀ → w ≡ ((inv3 x) ⊗ (y ⊗ z))
factor₂-w x y z w x≢0 h = ⊖-zero→≡ w ((inv3 x) ⊗ (y ⊗ z)) step
  where
  -- 两边乘 x⁻¹: (x⁻¹·(x·w)) − (x⁻¹·(y·z)) = 0
  step : (w ⊕ negate ((inv3 x) ⊗ (y ⊗ z))) ≡ T₀
  step =
    trans (sym (cong (λ e → (e ⊕ negate ((inv3 x) ⊗ (y ⊗ z)))) (p-scale-cancel x w x≢0)))
    (trans (sym (TritSolver.solve 4 (λ i p q r → i :* (p :+ :- (q :* r)) := (i :* p) :+ :- (i :* (q :* r)))
                                  refl (inv3 x) (x ⊗ w) y z))
           (trans (cong (λ e → ((inv3 x) ⊗ e)) h) (⊗-zeroʳ (inv3 x))))

-- ★ 2×2 奇异矩阵 [[x, y], [z, w]]: 存在 u₀ u₁ v₀ v₁ 使四个项恰是 u ⊗ v
factor₂ : ∀ (x y z w : Trit) → ((x ⊗ w) ⊕ negate (y ⊗ z)) ≡ T₀ →
          Σ (Trit × Trit × Trit × Trit)
            (λ (u₀ , u₁ , v₀ , v₁) →
              (x ≡ (u₀ ⊗ v₀)) × (y ≡ (u₀ ⊗ v₁)) × (z ≡ (u₁ ⊗ v₀)) × (w ≡ (u₁ ⊗ v₁)))
factor₂ x y z w h with x ≟ₜ T₀
-- x ≠ 0: (x, z) ⊗ (1, y·x⁻¹)
... | no x≢0 =
  (x , z , T₁ , (y ⊗ (inv3 x))) ,
  (sym (⊗-identityʳ x)) ,
  (sym (⊗-inv-cancel x y x≢0)) ,
  (sym (⊗-identityʳ z)) ,
  (trans (factor₂-w x y z w x≢0 h)
         (TritSolver.solve 3 (λ i p q → i :* (p :* q) := q :* (p :* i)) refl (inv3 x) y z))
-- x = 0: y·z = 0
... | yes refl with no-zero-divisor y z (neg-zero→zero (y ⊗ z) h)
-- z = 0（第一列全零）: (y, w) ⊗ (0, 1)
...   | inj₂ z≡0 =
  (y , w , T₀ , T₁) ,
  (sym (⊗-zeroʳ y)) ,
  (sym (⊗-identityʳ y)) ,
  (trans z≡0 (sym (⊗-zeroʳ w))) ,
  (sym (⊗-identityʳ w))
-- y = 0（第一行全零）: (0, 1) ⊗ (z, w)
...   | inj₁ y≡0 =
  (T₀ , T₁ , z , w) ,
  (sym (⊗-zeroˡ z)) ,
  (trans y≡0 (sym (⊗-zeroˡ w))) ,
  (sym (⊗-identityˡ z)) ,
  (sym (⊗-identityˡ w))

--------------------------------------------------------------------------------
-- §3 ★ 主元非零且交叉子式全零 ⟹ 一片
--------------------------------------------------------------------------------

-- A = col_c(A) ⊗ (a⁻¹·row_r(A)), a = A(r,c)
factor₁ : ∀ (A : Mat₃) (r c : Fin 3) → A r c ≢ T₀ → (∀ p q → xminor A r c p q ≡ T₀) → SumOf 1 A
factor₁ A r c a≢0 hz = record { ℓ = ℓ₁ ; rv = rv₁ ; isSum = isSum₁ }
  where
  ℓ₁ : Fin 1 → Fin 3 → Trit
  ℓ₁ _ i = A i c

  rv₁ : Fin 1 → Fin 3 → Trit
  rv₁ _ j = (inv3 (A r c)) ⊗ (A r j)

  -- 交叉子式两边乘 a⁻¹: a⁻¹·(a·A(i,j)) = a⁻¹·(A(i,c)·A(r,j))
  scaled : ∀ i j → ((inv3 (A r c)) ⊗ (A r c ⊗ A i j)) ≡ ((inv3 (A r c)) ⊗ (A i c ⊗ A r j))
  scaled i j =
    ⊖-zero→≡ _ _
      (trans (sym (TritSolver.solve 4 (λ i p q r → i :* (p :+ :- (q :* r)) := (i :* p) :+ :- (i :* (q :* r)))
                           refl (inv3 (A r c)) (A r c ⊗ A i j) (A i c) (A r j)))
             (trans (cong (λ e → ((inv3 (A r c)) ⊗ e)) (hz i j)) (⊗-zeroʳ (inv3 (A r c)))))

  isSum₁ : ∀ i j → A i j ≡ sumFin (λ u → ((ℓ₁ u i) ⊗ (rv₁ u j)))
  isSum₁ i j =
    trans (sym (p-scale-cancel (A r c) (A i j) a≢0))
    (trans (scaled i j)
           (trans (TritSolver.solve 4 (λ i a p q → i :* (p :* q) := p :* (i :* q))
                           refl (inv3 (A r c)) (A r c) (A i c) (A r j))
                  (sym (⊕-identityʳ _))))
