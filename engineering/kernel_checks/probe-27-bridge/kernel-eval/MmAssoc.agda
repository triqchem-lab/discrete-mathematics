{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- 探针（预期通过，exit=0）：3×3 矩阵乘法 mm₃ 的结合律，纯符号证明（四步命名等式）。
--   mm₃ X Y i j = sumFin (λ k → (X i k) ⊗ (Y k j))
--   左边 Σ_k (Σ_j A p j ⊗ B j k) ⊗ C k q
--     s1（和号内提右因子）= Σ_k Σ_j (A p j ⊗ B j k) ⊗ C k q
--     s2（换求和次序）  = Σ_j Σ_k (A p j ⊗ B j k) ⊗ C k q
--     s3（逐点 ⊗-assoc）= Σ_j Σ_k A p j ⊗ (B j k ⊗ C k q)
--     s4（和号内提左因子）= Σ_j A p j ⊗ Σ_k (B j k ⊗ C k q)   = 右边
-- 运行：agda --no-write-interfaces -i src -i engineering/kernel_checks/probe-27-bridge/kernel-eval engineering/kernel_checks/probe-27-bridge/kernel-eval/MmAssoc.agda   # 2026-12-16：3 秒（即依赖加载），自身警告 0
module MmAssoc where

open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym)
open import Sovereign.Base.Trit using (_⊗_; ⊗-assoc)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBudgetGF3 using (sumFin-scaleʳ; sumFin-swap-plain)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale)

mm₃-assoc : ∀ A B C p q → mm₃ (mm₃ A B) C p q ≡ mm₃ A (mm₃ B C) p q
mm₃-assoc A B C p q = trans s1 (trans s2 (trans s3 s4))
  where
  s1 : sumFin (λ k → sumFin (λ j → (A p j) ⊗ (B j k)) ⊗ (C k q)) ≡
       sumFin (λ k → sumFin (λ j → ((A p j) ⊗ (B j k)) ⊗ (C k q)))
  s1 = sumFin-cong (λ k → sym (sumFin-scaleʳ (λ j → (A p j) ⊗ (B j k)) (C k q)))

  s2 : sumFin (λ k → sumFin (λ j → ((A p j) ⊗ (B j k)) ⊗ (C k q))) ≡
       sumFin (λ j → sumFin (λ k → ((A p j) ⊗ (B j k)) ⊗ (C k q)))
  s2 = sumFin-swap-plain 3 3 (λ j k → ((A p j) ⊗ (B j k)) ⊗ (C k q))

  s3 : sumFin (λ j → sumFin (λ k → ((A p j) ⊗ (B j k)) ⊗ (C k q))) ≡
       sumFin (λ j → sumFin (λ k → (A p j) ⊗ ((B j k) ⊗ (C k q))))
  s3 = sumFin-cong (λ j → sumFin-cong (λ k → ⊗-assoc (A p j) (B j k) (C k q)))

  s4 : sumFin (λ j → sumFin (λ k → (A p j) ⊗ ((B j k) ⊗ (C k q)))) ≡
       sumFin (λ j → (A p j) ⊗ sumFin (λ k → (B j k) ⊗ (C k q)))
  -- sumFin-scale 自己的方向就是「展开形 → 提左因子的形状」，这里不套 sym
  s4 = sumFin-cong (λ j → sumFin-scale (A p j) (λ k → (B j k) ⊗ (C k q)))
