{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- 探针（预期通过，exit=0）：3×3 矩阵乘法 mm₃ 的左、右单位律（I₃ = δc，按行 / 列分三个情形 + sumFin-single）。
-- 对角线上定义等价于 T₁，对角线外定义等价于 T₀；T₀ ⊗ x、T₁ ⊗ x 对变元 x 不归约，用库里的引理。
-- 每条按 p（或 q）的三个取值分情形，再用 sumFin-single（GF3Barrier）取和号里唯一的一项。
-- 运行：agda --no-write-interfaces -i src -i engineering/kernel_checks/probe-27-bridge/kernel-eval engineering/kernel_checks/probe-27-bridge/kernel-eval/MmUnit.agda   # 2026-12-16：3 秒，自身警告 0
module MmUnit where

open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; _⊗_; ⊗-identityˡ; ⊗-identityʳ; ⊗-zeroˡ; ⊗-zeroʳ)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Algebra.LinearAlgebra.GF3Barrier using (sumFin-single)

-- 左单位：I₃ 的第 p 行只在 (p , p) 上是 T₁
mm₃-identityˡ : ∀ A p q → mm₃ I₃ A p q ≡ A p q
mm₃-identityˡ A fzero q =
  sumFin-single fzero (λ k → (I₃ fzero k) ⊗ (A k q)) (A fzero q) (⊗-identityˡ (A fzero q)) side
  where
  side : ∀ j → fzero ≢ j → (I₃ fzero j) ⊗ (A j q) ≡ T₀
  side fzero ne = ⊥-elim (ne refl)
  side (fsuc j) _ = ⊗-zeroˡ (A (fsuc j) q)

mm₃-identityˡ A (fsuc fzero) q =
  sumFin-single (fsuc fzero) (λ k → (I₃ (fsuc fzero) k) ⊗ (A k q)) (A (fsuc fzero) q)
    (⊗-identityˡ (A (fsuc fzero) q)) side
  where
  side : ∀ j → fsuc fzero ≢ j → (I₃ (fsuc fzero) j) ⊗ (A j q) ≡ T₀
  side fzero _ = ⊗-zeroˡ (A fzero q)
  side (fsuc fzero) ne = ⊥-elim (ne refl)
  side (fsuc (fsuc j)) _ = ⊗-zeroˡ (A (fsuc (fsuc j)) q)

mm₃-identityˡ A (fsuc (fsuc fzero)) q =
  sumFin-single (fsuc (fsuc fzero)) (λ k → (I₃ (fsuc (fsuc fzero)) k) ⊗ (A k q)) (A (fsuc (fsuc fzero)) q)
    (⊗-identityˡ (A (fsuc (fsuc fzero)) q)) side
  where
  side : ∀ j → fsuc (fsuc fzero) ≢ j → (I₃ (fsuc (fsuc fzero)) j) ⊗ (A j q) ≡ T₀
  side fzero _ = ⊗-zeroˡ (A fzero q)
  side (fsuc fzero) _ = ⊗-zeroˡ (A (fsuc fzero) q)
  side (fsuc (fsuc fzero)) ne = ⊥-elim (ne refl)

-- 右单位：I₃ 的第 q 列只在 (q , q) 上是 T₁
mm₃-identityʳ : ∀ A p q → mm₃ A I₃ p q ≡ A p q
mm₃-identityʳ A p fzero =
  sumFin-single fzero (λ k → (A p k) ⊗ (I₃ k fzero)) (A p fzero) (⊗-identityʳ (A p fzero)) side
  where
  side : ∀ j → fzero ≢ j → (A p j) ⊗ (I₃ j fzero) ≡ T₀
  side fzero ne = ⊥-elim (ne refl)
  side (fsuc j) _ = ⊗-zeroʳ (A p (fsuc j))

mm₃-identityʳ A p (fsuc fzero) =
  sumFin-single (fsuc fzero) (λ k → (A p k) ⊗ (I₃ k (fsuc fzero))) (A p (fsuc fzero))
    (⊗-identityʳ (A p (fsuc fzero))) side
  where
  side : ∀ j → fsuc fzero ≢ j → (A p j) ⊗ (I₃ j (fsuc fzero)) ≡ T₀
  side fzero _ = ⊗-zeroʳ (A p fzero)
  side (fsuc fzero) ne = ⊥-elim (ne refl)
  side (fsuc (fsuc j)) _ = ⊗-zeroʳ (A p (fsuc (fsuc j)))

mm₃-identityʳ A p (fsuc (fsuc fzero)) =
  sumFin-single (fsuc (fsuc fzero)) (λ k → (A p k) ⊗ (I₃ k (fsuc (fsuc fzero)))) (A p (fsuc (fsuc fzero)))
    (⊗-identityʳ (A p (fsuc (fsuc fzero)))) side
  where
  side : ∀ j → fsuc (fsuc fzero) ≢ j → (A p j) ⊗ (I₃ j (fsuc (fsuc fzero))) ≡ T₀
  side fzero _ = ⊗-zeroʳ (A p fzero)
  side (fsuc fzero) _ = ⊗-zeroʳ (A p (fsuc fzero))
  side (fsuc (fsuc fzero)) ne = ⊥-elim (ne refl)
